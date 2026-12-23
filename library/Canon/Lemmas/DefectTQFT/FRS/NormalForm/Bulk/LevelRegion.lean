/-
The region of a double in level coordinates.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LevelCoord

/-!
# The region in level coordinates

Over the compact set of a level coordinate the region of a double is the product with `[-1, 1]`.

## Main results

* `DefectTQFT.FRS.IsLevelCoord.region`.
-/

open CategoryTheory
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {D : Double X} {K : Set X.carrier} {m : ℝ}
  {Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)}

/-- Over the compact set of a level coordinate the region is the levels up to `1`, the double the
levels `±1`. -/
theorem IsLevelCoord.region (hΦ : IsLevelCoord D.height K m Φ) {x : X.carrier} (hx : x ∈ K)
    (τ : ℝ) : ((Φ (x, τ)).2 ^ 2 ≤ D.height (Φ (x, τ)).1 ↔ |τ| ≤ 1) ∧
      ((Φ (x, τ)).2 ^ 2 = D.height (Φ (x, τ)).1 ↔ |τ| = 1) := by
  have hh := D.isBoundaryDefining.nonneg x
  have hR := Real.sqrt_nonneg (D.height x)
  have hsq := Real.sq_sqrt hh
  have m1 := hΦ.mono x
  rw [hΦ.fst]
  show ((Φ (x, τ)).2 ^ 2 ≤ D.height x ↔ _) ∧ ((Φ (x, τ)).2 ^ 2 = D.height x ↔ _)
  constructor
  · rw [abs_le, ← m1.le_iff_le (a := -1), ← m1.le_iff_le (b := 1), hΦ.one x hx, hΦ.neg_one x hx,
      Real.sq_le hh]
  · rw [abs_eq zero_le_one, ← m1.injective.eq_iff (b := 1), ← m1.injective.eq_iff (b := -1)]
    simp only [hΦ.one x hx, hΦ.neg_one x hx]
    conv_lhs => rw [← hsq, sq_eq_sq_iff_eq_or_eq_neg]

end DefectTQFT.FRS

end
