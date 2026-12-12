import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℕ), 3 ≤ n → (∀ i, 0 < d i) →
    let Basis := (i : Fin n) → Fin (d i)
    ∀ (j : Fin n) (W : Matrix Basis Basis ℂ),
      (∀ x : (i : Fin n) → Fin (d i) → ℂ,
        let productVector : Basis → ℂ := fun p => ∏ i : Fin n, x i (p i)
        0 ≤ star productVector ⬝ᵥ (W *ᵥ productVector)) →
      let liftedMarginal : Matrix Basis Basis ℂ := fun p q =>
        (∏ i ∈ Finset.univ.erase j, if p i = q i then (1 : ℂ) else 0) *
          (∑ t : Basis, if t j = p j then W t (Function.update t j (q j)) else 0)
      (W + liftedMarginal).PosSemidef
