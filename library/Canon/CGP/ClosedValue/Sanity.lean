/-
Tests for the invariant `Z` of closed decorated manifolds.
-/
import Canon.CGP.ClosedValue
import Canon.Lemmas.CGP.DeltaTwo
import Canon.Lemmas.CGP.ModifiedDim
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SphereCobordism
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.FigureDiagram

/-!
# Tests for `CGP.DecoratedCobordism.IsClosedValue`

* The values of the notion are the values of `CGP.DecoratedCobordism.IsValue` on the same closed
  decorated manifold: formula (7) of the source, `Z(M, T, ∅, ω, n) = δ ^ n · Z(M, T, ∅, ω, 0)`.
* The empty closed decorated manifold of weight `n` has the one value `δ ^ n`, for `r ≥ 2` not
  divisible by `4`; at the level `2`, where `δ = i`, the values for the weights `1`, `2` and `-1`
  are `i`, `-1` and `-i`.
* The 3-sphere with the closure of a graph cut on an edge coloured `V_α`, the zero class and the
  weight `n` has the value `δ ^ n η d(α) ⟨T⟩`; for odd `r ≥ 3` the 3-sphere with the unknot
  coloured `V_0` has the value `δ ^ n η`.
* Changing the weight from `n` to `n'` multiplies the values by `δ ^ (n' - n)`; there is no
  value when `4 ∣ r` or `r = 1`.
-/

namespace CGP.ClosedValueSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory

variable {r : ℕ} [NeZero r]

/-! ### The values are those of `Z` on decorated cobordisms -/

/-- Link with the invariant of decorated cobordisms, formula (7) of the source: the values of
`Z` on a closed decorated manifold are the values of `CGP.DecoratedCobordism.IsValue` on it. -/
theorem isClosedValue_iff_isValue
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (z : ℂ) :
    X.IsClosedValue z ↔ X.IsValue z := by
  constructor
  · rintro ⟨z₀, ⟨hr, hr4, n, U, v, h1, h2, h3, h4, rfl⟩, rfl⟩
    refine ⟨hr, hr4, n, U, v, h1, h2, h3, h4, ?_⟩
    rw [zpow_zero, one_mul]
  · rintro ⟨hr, hr4, n, U, v, h1, h2, h3, h4, rfl⟩
    exact ⟨_, ⟨hr, hr4, n, U, v, h1, h2, h3, h4, by rw [zpow_zero, one_mul]⟩, rfl⟩

/-- At the weight `0` no power of `δ` occurs: the values are those of the underlying triple. -/
theorem isClosedValue_iff_of_weight_eq_zero
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r))
    (hX : X.weight = 0) (z : ℂ) :
    X.IsClosedValue z ↔
      ({ X with weight := 0 } :
        DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)).IsValue z := by
  constructor
  · rintro ⟨z₀, h, rfl⟩
    rwa [hX, zpow_zero, one_mul]
  · intro h
    exact ⟨z, h, by rw [hX, zpow_zero, one_mul]⟩

/-! ### The empty closed decorated manifold -/

/-- Value. For `r ≥ 2` not divisible by `4`, the empty closed decorated manifold of weight `n`
has the value `δ ^ n` and no other. -/
theorem isClosedValue_empty_iff (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (n : ℤ) (z : ℂ) :
    (DecoratedCobordism.empty (r := r) n).IsClosedValue z ↔ z = (lambda r * deltaPlus r) ^ n := by
  constructor
  · rintro ⟨z₀, h, rfl⟩
    have h0 : z₀ = (lambda r * deltaPlus r) ^ (0 : ℤ) :=
      (DecoratedCobordism.isValue_empty_iff hr h4 0 z₀).1 h
    rw [h0, zpow_zero, mul_one, DecoratedCobordism.weight_empty]
  · rintro rfl
    exact ⟨1, (DecoratedCobordism.isValue_empty_iff hr h4 0 1).2 (zpow_zero _).symm,
      by rw [mul_one, DecoratedCobordism.weight_empty]⟩

/-- Example. `Z(∅) = 1`: the empty closed decorated manifold of weight `0` has the value `1`. -/
theorem isClosedValue_empty_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    (DecoratedCobordism.empty (r := r) 0).IsClosedValue 1 :=
  (isClosedValue_empty_iff hr h4 0 1).2 (zpow_zero _).symm

/-- Values at the level `2`, where `δ = i`: the empty closed decorated manifold of weight `n`
has the one value `i ^ n`. -/
theorem isClosedValue_empty_two_iff (n : ℤ) (z : ℂ) :
    (DecoratedCobordism.empty (r := 2) n).IsClosedValue z ↔ z = Complex.I ^ n := by
  rw [isClosedValue_empty_iff le_rfl (by decide), lambda_mul_deltaPlus_two_eq_I]

/-- Values at the level `2`: with the weight `1` the empty closed decorated manifold has the
value `i`, with the weight `2` the value `-1` and with the weight `-1` the value `-i`. -/
theorem isClosedValue_empty_two :
    (DecoratedCobordism.empty (r := 2) 1).IsClosedValue Complex.I ∧
      (DecoratedCobordism.empty (r := 2) 2).IsClosedValue (-1) ∧
      (DecoratedCobordism.empty (r := 2) (-1)).IsClosedValue (-Complex.I) := by
  refine ⟨(isClosedValue_empty_two_iff 1 _).2 (zpow_one _).symm,
    (isClosedValue_empty_two_iff 2 _).2 ?_, (isClosedValue_empty_two_iff (-1) _).2 ?_⟩
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]
  · rw [zpow_neg_one, Complex.inv_I]

/-- Non-example at the level `2`: `1` is not a value of `Z` on the empty closed decorated
manifold of weight `1`. -/
theorem not_isClosedValue_empty_two_one :
    ¬ (DecoratedCobordism.empty (r := 2) 1).IsClosedValue 1 := by
  rw [isClosedValue_empty_two_iff, zpow_one]
  intro h
  have h1 := congrArg Complex.re h
  simp at h1

/-! ### The 3-sphere with a graph -/

/-- Value, the 3-sphere with a graph: for `r` not divisible by `4`, let `Λ` be a closed ribbon
diagram of the cube with colours homogeneous of degree `0`, one of them projective, and `x` a
value of the renormalised invariant `F'` on it.  The 3-sphere with the graph drawn by `Λ`, the
zero class and the weight `n` has the value `δ ^ n · η · x`: it is connected, `b₁ = 0` and
`N = x`. -/
theorem isClosedValue_sphere (h4 : ¬ 4 ∣ r)
    (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) (n : ℤ) {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) :
    (DecoratedCobordism.sphere Λ hdeg hΛ n).IsClosedValue
      ((lambda r * deltaPlus r) ^ n * (eta r * x)) := by
  refine ⟨eta r * x, ?_, rfl⟩
  have h := DecoratedCobordism.isValue_sphere h4 Λ hdeg hΛ 0 hx
  rwa [zpow_zero, one_mul] at h

/-- Real example.  For odd `r ≥ 3` the module `V_0` is projective and homogeneous of degree
`0`.  The 3-sphere with the unknot of framing `0` coloured by `V_0`, the zero class and the
weight `n` is a closed decorated manifold, and `δ ^ n · η` is a value of `Z` on it: the 3-sphere
is connected, `b₁ = 0` and `N = d(0) = 1`. -/
theorem isClosedValue_sphere_unknot_zero (hr2 : 2 ≤ r) (hr : Odd r) (n : ℤ) :
    ∃ (Λ : Diagram (Boundary.empty : Boundary (WeightModuleB r)) Boundary.empty)
      (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ))
      (hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ)),
      Λ.figure = (RibbonDiagramB.id
        (FreeMonoidalCategory.of (typicalModule r 0, true))).closure.figure ∧
        (DecoratedCobordism.sphere Λ hdeg hproj n).IsClosedValue
          ((lambda r * deltaPlus r) ^ n * eta r) := by
  have hα : ∃ k : ℤ, (0 : ℂ) = k * r := ⟨0, by simp⟩
  have h4 : ¬ 4 ∣ r := fun h => hr.not_two_dvd_nat (dvd_trans (by norm_num) h)
  have hd : WeightModuleB.hasDegree r 0 (typicalModule r 0) := hasDegree_zero_typicalModule_zero hr
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.isDrawn_id
    (FreeMonoidalCategory.of (typicalModule r 0, true))).closure
  have hcol : ∀ ρ, Λ.colouring.ribbon ρ = typicalModule r 0 :=
    Λ.colouring_ribbon_eq_of_figure_eq_paint (hΛ.trans (RibbonDiagramB.paint_figure_closure _ _
      (RibbonDiagramB.paint_figure_id (typicalModule r 0) (typicalModule r 0) true)))
  obtain ⟨ρ₀⟩ := RibbonDiagramB.nonempty_ribbons_of_figure_eq_closure _ Λ hΛ
  have hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (Λ.colouring.ribbon ρ) :=
    fun ρ => (hcol ρ).symm ▸ hd
  have hproj : ∃ ρ, Projective (Λ.colouring.ribbon ρ) :=
    ⟨ρ₀, hcol ρ₀ ▸ WeightModuleB.projective_typicalModule (Or.inr hα)⟩
  refine ⟨Λ, hdeg, hproj, hΛ, ?_⟩
  have hx := isRenormalizedValue_of_figure_eq_closure_typical hr2 (Or.inr hα)
    (T := RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r 0, true))) (a := 1) hΛ
    (by rw [one_smul]; rfl)
  have h1 : modifiedDim r 0 = 1 := by
    have h : modifiedDim r 0 = (-1) ^ (r - 1) := ModifiedDim.zero r
    obtain ⟨k, hk⟩ := hr
    rw [h, hk, Nat.add_sub_cancel, pow_mul]
    norm_num
  have h := isClosedValue_sphere h4 Λ hdeg hproj n hx
  rwa [h1, mul_one, mul_one] at h

/-! ### The weight and the level -/

/-- Changing the weight of a closed decorated manifold from `n` to `n'` multiplies the values of
`Z` by `δ ^ (n' - n)`. -/
theorem IsClosedValue.weight
    {X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)} {z : ℂ}
    (h : X.IsClosedValue z) (n' : ℤ) :
    ({ X with weight := n' } :
      DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)).IsClosedValue
      ((lambda r * deltaPlus r) ^ (n' - X.weight) * z) := by
  obtain ⟨z₀, h0, rfl⟩ := h
  refine ⟨z₀, h0, ?_⟩
  rw [← mul_assoc, ← zpow_add₀ (lambda_mul_deltaPlus_ne_zero h0.not_four_dvd), sub_add_cancel]

/-- Outside the range of the source: for `4 ∣ r`, where `Δ₊ = 0`, a closed decorated manifold
has no value of `Z`. -/
theorem not_isClosedValue_of_four_dvd (h4 : 4 ∣ r)
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (z : ℂ) :
    ¬ X.IsClosedValue z := by
  rintro ⟨z₀, h, -⟩
  exact h.not_four_dvd h4

/-- Outside the range of the source: for `r = 1`, below the range `r ≥ 2`, a closed decorated
manifold has no value of `Z`, not even the empty one. -/
theorem not_isClosedValue_of_lt_two (hr : r < 2)
    (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) (z : ℂ) :
    ¬ X.IsClosedValue z := by
  rintro ⟨z₀, h, -⟩
  exact absurd h.two_le (not_le.2 hr)

end CGP.ClosedValueSanity
