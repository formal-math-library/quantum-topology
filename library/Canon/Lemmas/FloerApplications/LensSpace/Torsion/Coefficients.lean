/-
Torsion coefficients of a Laurent polynomial and their folding modulo the slope.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Torsion coefficients

For a symmetric Laurent polynomial `Δ = ∑ a_j T^j` the torsion coefficients are
`t_s = ∑_{j>0} j a_{|s|+j}`.  A surgery of slope `p` only sees their sums over the residue classes
modulo `p`.

## Main definitions

* `FarFloer.LensSpace.torsionCoeff Δ s`: the coefficient `t_s`.
* `FarFloer.LensSpace.foldedTorsion Δ p i`: the sum of the `t_s` over `s ≡ i` modulo `p`.
-/

open scoped LaurentPolynomial

noncomputable section

namespace FarFloer.LensSpace

/-- The torsion coefficient `t_s = ∑_{j>0} j a_{|s|+j}` of `∑ a_j T^j`. -/
def torsionCoeff (Δ : ℤ[T;T⁻¹]) (s : ℤ) : ℤ :=
  Δ.coeff.sum fun j a => max (j - |s|) 0 * a

/-- The sum of the torsion coefficients in the class of `i` modulo `p`. -/
def foldedTorsion (Δ : ℤ[T;T⁻¹]) (p i : ℤ) : ℤ :=
  ∑ᶠ m : ℤ, torsionCoeff Δ (i + p * m)

/-- The torsion coefficients are even in `s`. -/
@[simp]
theorem torsionCoeff_neg (Δ : ℤ[T;T⁻¹]) (s : ℤ) : torsionCoeff Δ (-s) = torsionCoeff Δ s := by
  simp only [torsionCoeff, abs_neg]

/-- The torsion coefficients vanish from the highest exponent on. -/
theorem torsionCoeff_eq_zero {Δ : ℤ[T;T⁻¹]} {s : ℤ} (h : ∀ j, |s| < j → Δ.coeff j = 0) :
    torsionCoeff Δ s = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rcases lt_or_ge |s| j with hj | hj
    · simp [h j hj]
    · simp [max_eq_right (sub_nonpos.2 hj)]

/-- The folded torsion is periodic. -/
theorem foldedTorsion_add_self (Δ : ℤ[T;T⁻¹]) (p i : ℤ) :
    foldedTorsion Δ p (i + p) = foldedTorsion Δ p i := by
  simp only [foldedTorsion]
  rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun m => torsionCoeff Δ (i + p * m))]
  exact finsum_congr fun m => congrArg _ (by simp only [Equiv.coe_addRight]; ring)

/-- The folded torsion is even. -/
@[simp]
theorem foldedTorsion_neg (Δ : ℤ[T;T⁻¹]) (p i : ℤ) :
    foldedTorsion Δ p (-i) = foldedTorsion Δ p i := by
  simp only [foldedTorsion]
  rw [← finsum_comp_equiv (Equiv.neg ℤ) (f := fun m => torsionCoeff Δ (i + p * m))]
  exact finsum_congr fun m => by
    rw [← torsionCoeff_neg, Equiv.neg_apply]
    congr 1
    ring

/-- For `i ≥ 0` the folded torsion is the torsion coefficient, if the highest exponent is at most
`p - i`. -/
theorem foldedTorsion_eq {Δ : ℤ[T;T⁻¹]} {p i : ℤ} (hi : 0 ≤ i)
    (h : ∀ j, p - i < j → Δ.coeff j = 0) (hp : 0 < p) :
    foldedTorsion Δ p i = torsionCoeff Δ i := by
  rw [foldedTorsion, finsum_eq_single _ 0 fun m hm => torsionCoeff_eq_zero fun j hj => h j ?_]
  · simp
  · have : p - i ≤ |i + p * m| := by
      rcases lt_or_gt_of_ne hm with hm | hm
      · have : p * m ≤ p * -1 := mul_le_mul_of_nonneg_left (by omega) hp.le
        have := neg_le_abs (i + p * m)
        linarith
      · have : p * 1 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) hp.le
        have := le_abs_self (i + p * m)
        linarith
    omega

end FarFloer.LensSpace
