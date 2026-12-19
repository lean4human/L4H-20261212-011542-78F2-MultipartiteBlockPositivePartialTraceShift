import Target

open Matrix
open scoped BigOperators ComplexOrder

private abbrev Basis := Fin 3 → Fin 4

private def tuple (a b c : Fin 4) : Basis := ![a,b,c]

private theorem sum_basis {R : Type} [AddCommMonoid R] (f : Basis → R) :
    (∑ p, f p) = ∑ a, ∑ b, ∑ c, f (tuple a b c) := by
  let e : Basis ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun p => (p 0, p 1, p 2)
      invFun := fun t => tuple t.1 t.2.1 t.2.2
      left_inv := fun p => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  calc
    (∑ p, f p) = ∑ t, f (tuple t.1 t.2.1 t.2.2) :=
      Fintype.sum_equiv e _ _ (fun p => congrArg f (e.left_inv p).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]

private def firstBit (a : Fin 4) : Fin 4 := ![0,0,1,1] a
private def secondBit (a : Fin 4) : Fin 4 := ![0,1,0,1] a

private def witness : Matrix Basis Basis ℂ := fun p q =>
  if p 1 = firstBit (p 0) ∧ q 1 = firstBit (q 0) ∧
     q 2 = secondBit (p 0) ∧ p 2 = secondBit (q 0) then 1 else 0

private def productVector (x : Fin 3 → Fin 4 → ℂ) : Basis → ℂ :=
  fun p => x 0 (p 0) * x 1 (p 1) * x 2 (p 2)

private theorem productVector_eq (x : Fin 3 → Fin 4 → ℂ) :
    productVector x = fun p => ∏ i : Fin 3, x i (p i) := by
  funext p
  simp [productVector, Fin.prod_univ_three, mul_assoc]

private theorem witness_mulVec (f : Basis → ℂ) (a b c : Fin 4) :
    (witness *ᵥ f) (tuple a b c) =
      if b = firstBit a then
        ∑ a' : Fin 4, if c = secondBit a' then f (tuple a' (firstBit a') (secondBit a))
          else 0
      else 0 := by
  simp only [Matrix.mulVec, dotProduct, sum_basis, witness, tuple,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  split_ifs with hb
  · refine Finset.sum_congr rfl fun a' _ => ?_
    by_cases hc : c = secondBit a'
    · simp [hb, hc, ite_mul]
      have inner (b' : Fin 4) :
          (∑ c' : Fin 4, if b' = firstBit a' ∧ c' = secondBit a then
            f ![a', b', c'] else 0) =
          if b' = firstBit a' then f ![a', b', secondBit a] else 0 := by
        by_cases hb' : b' = firstBit a' <;> simp [hb', Finset.sum_ite_eq']
      calc
        _ = ∑ b' : Fin 4, if b' = firstBit a' then f ![a', b', secondBit a] else 0 :=
          Finset.sum_congr rfl (fun b' _ => inner b')
        _ = _ := by simp
    · simp [hb, hc]
  · simp [hb]

private theorem witness_blockPositive (x : Fin 3 → Fin 4 → ℂ) :
    0 ≤ star (productVector x) ⬝ᵥ (witness *ᵥ productVector x) := by
  let t := ∑ a : Fin 4, x 0 a * x 1 (firstBit a) * star (x 2 (secondBit a))
  convert star_mul_self_nonneg t using 1
  simp only [dotProduct, sum_basis, witness_mulVec, Pi.star_apply]
  simp only [productVector, tuple,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [t, Fin.sum_univ_four, firstBit, secondBit,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  ring

private def liftedMarginal : Matrix Basis Basis ℂ := fun p q =>
    (∏ i ∈ Finset.univ.erase (0 : Fin 3), if p i = q i then (1 : ℂ) else 0) *
      (∑ t : Basis, if t 0 = p 0 then witness t (Function.update t 0 (q 0)) else 0)

private theorem liftedMarginal_eq : liftedMarginal = 1 := by
  ext p q
  have hp : p = tuple (p 0) (p 1) (p 2) := by funext i; fin_cases i <;> rfl
  have hq : q = tuple (q 0) (q 1) (q 2) := by funext i; fin_cases i <;> rfl
  rw [hp, hq]
  generalize p 0 = a
  generalize p 1 = b
  generalize p 2 = c
  generalize q 0 = a'
  generalize q 1 = b'
  generalize q 2 = c'
  have hset : Finset.univ.erase (0 : Fin 3) = {1,2} := by decide
  have heq : tuple a b c = tuple a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨rfl,rfl,rfl⟩
      rfl
  simp only [liftedMarginal, Matrix.one_apply, heq, hset, sum_basis, witness]
  simp only [tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_four, firstBit, secondBit, Finset.filter_eq'] <;>
    split_ifs <;> simp_all <;> rfl

private def negativeVector (p : Basis) : ℂ :=
  if p = tuple 0 0 1 ∨ p = tuple 2 1 1 then 1
  else if p = tuple 1 0 0 ∨ p = tuple 3 1 0 then -1
  else 0

private theorem not_shift_positive : ¬ (witness + liftedMarginal).PosSemidef := by
  intro h
  have hneg := h.dotProduct_mulVec_nonneg negativeVector
  have negativeValue :
      star negativeVector ⬝ᵥ ((witness + liftedMarginal) *ᵥ negativeVector) = -4 := by
    rw [liftedMarginal_eq, Matrix.add_mulVec, Matrix.one_mulVec]
    simp only [dotProduct, sum_basis, witness_mulVec, Pi.star_apply, Pi.add_apply]
    norm_num [negativeVector, firstBit, secondBit,
      Fin.sum_univ_four, tuple, funext_iff, Fin.forall_fin_succ]
  rw [negativeValue] at hneg
  exact (not_le_of_gt (by norm_num : (-4 : ℂ) < 0)) hneg

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have block :
      ∀ x : Fin 3 → Fin 4 → ℂ,
        let v : Basis → ℂ := fun p => ∏ i : Fin 3, x i (p i)
        0 ≤ star v ⬝ᵥ (witness *ᵥ v) := by
    intro x
    rw [← productVector_eq x]
    exact witness_blockPositive x
  exact not_shift_positive (h 3 (fun _ => 4) (by decide) (fun _ => by decide) 0 witness block)
