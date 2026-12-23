/-
A symmetric polynomial from its torsion coefficients.
-/
import Canon.Lemmas.FloerApplications.LensSpace.AffineShift.Torsion

/-!
# Recovering a polynomial from its torsion

A symmetric Laurent polynomial with value one at one is determined by its torsion coefficients,
and, when its degree `g` has `2 g ≤ p + 1`, by their folding modulo `p` on `2 i ≤ p`.

## Main results

* `FarFloer.LensSpace.eq_of_torsionCoeff_eq`.
* `FarFloer.LensSpace.eq_of_foldedTorsion_eq`.
-/

open scoped LaurentPolynomial

namespace FarFloer.LensSpace

variable {Δ Δ' : ℤ[T;T⁻¹]}

/-- The torsion coefficients determine a symmetric polynomial with value one at one. -/
theorem eq_of_torsionCoeff_eq (hsymm : ∀ j, Δ.coeff (-j) = Δ.coeff j)
    (hone : Δ.coeff.sum (fun _ a => a) = 1) (hsymm' : ∀ j, Δ'.coeff (-j) = Δ'.coeff j)
    (hone' : Δ'.coeff.sum (fun _ a => a) = 1)
    (h : ∀ s : ℕ, torsionCoeff Δ s = torsionCoeff Δ' s) : Δ = Δ' := by
  have hfun : torsionFun Δ = torsionFun Δ' := Finsupp.ext fun s => by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg s <;> simp [h n]
  have e := secondDifference_torsionFun hsymm hone
  rw [hfun, secondDifference_torsionFun hsymm' hone', sub_left_inj] at e
  exact AddMonoidAlgebra.coeff_injective e.symm

/-- The folded torsion on `2 i ≤ p` determines such a polynomial of degree `g` with
`2 g ≤ p + 1`. -/
theorem eq_of_foldedTorsion_eq (hsymm : ∀ j, Δ.coeff (-j) = Δ.coeff j)
    (hone : Δ.coeff.sum (fun _ a => a) = 1) (hsymm' : ∀ j, Δ'.coeff (-j) = Δ'.coeff j)
    (hone' : Δ'.coeff.sum (fun _ a => a) = 1) {p : ℕ} (hp : 0 < p) {g g' : ℕ}
    (hg : 2 * g ≤ p + 1) (hdeg : ∀ j, (g : ℤ) < j → Δ.coeff j = 0) (hg' : 2 * g' ≤ p + 1)
    (hdeg' : ∀ j, (g' : ℤ) < j → Δ'.coeff j = 0)
    (h : ∀ i : ℕ, 2 * i ≤ p → foldedTorsion Δ p i = foldedTorsion Δ' p i) : Δ = Δ' := by
  refine eq_of_torsionCoeff_eq hsymm hone hsymm' hone' fun s => ?_
  by_cases hs : 2 * s ≤ p
  · rw [← foldedTorsion_eq (p := p) (i := s) (by omega) (fun j hj => hdeg j (by omega)) (by omega),
      ← foldedTorsion_eq (p := p) (i := s) (by omega) (fun j hj => hdeg' j (by omega)) (by omega),
      h s hs]
  · rw [torsionCoeff_eq_zero fun j hj => hdeg j (by rw [Nat.abs_cast] at hj; omega),
      torsionCoeff_eq_zero fun j hj => hdeg' j (by rw [Nat.abs_cast] at hj; omega)]

end FarFloer.LensSpace
