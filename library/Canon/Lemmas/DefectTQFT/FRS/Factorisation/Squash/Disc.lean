/-
Equations of the boundary read on the flat disc through a local diffeomorphism.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Interval
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio

/-!
# Equations of the boundary on the flat disc

Read on the flat disc through a local diffeomorphism, a regular equation of the boundary is
`1 - x² - z²` times a positive smooth function.  This gives the factors by which the lenses over
the strip of a collar and over the half-discs of a cut become parts of the unit ball.

## Main results

* `DefectTQFT.FlatDisc.exists_flatFactor`: the factor.
* `DefectTQFT.FRS.IsIntervalCollar.exists_stripFactor`,
  `DefectTQFT.FRS.IntervalCut.exists_capFactor`: the factors of a strip and of a half-disc.
-/

open CategoryTheory
open scoped Manifold ContDiff
open DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.FlatDisc

/-- **The factor of an equation of the boundary read on the flat disc.** -/
theorem exists_flatFactor {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {h : S → ℝ}
    (hh : IsBoundaryDefining h) {g : Carrier → S} {V : Set Carrier} (hV : IsOpen V)
    (hg : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x) :
    ∃ κ : Carrier → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ V ∧
      ∀ x ∈ V, 0 < κ x ∧ h (g x) = κ x * flatHeight x := by
  have hF := isBoundaryDefining_flatHeight
  refine Manifold.HalfSpace.exists_contMDiffOn_pos_eq_mul hV hF.contMDiff.contMDiffOn
    (fun x _ => hF.nonneg x) (fun x _ => hF.eq_zero_iff x) (fun x _ => hF.mfderiv_ne_zero x)
    (h' := h ∘ g) (fun x hx => (hh.contMDiff.contMDiffAt.comp x
      (hg x hx).contMDiffAt).contMDiffWithinAt) (fun x _ => hh.nonneg _) (fun x hx => ?_)
    fun x hx hb h0 => ?_
  · exact (hh.eq_zero_iff _).trans
      (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hg x hx)).symm
  · refine hh.mfderiv_ne_zero (g x)
      ((IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hg x hx)).1 hb) ?_
    ext v
    obtain ⟨u, rfl⟩ := ((hg x hx).bijective_mfderiv (by simp)).2 v
    rw [← mfderiv_comp_apply x (hh.contMDiff.mdifferentiableAt (by simp))
      ((hg x hx).mdifferentiableAt (by simp)), h0]
    rfl

end DefectTQFT.FlatDisc

namespace DefectTQFT.FRS

open DefectTQFT.FlatDisc

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}

/-- **The factor of a strip.** -/
theorem IsIntervalCollar.exists_stripFactor (hf : IsIntervalCollar X f r M N) {h : X.carrier → ℝ}
    (hh : IsBoundaryDefining h) :
    ∃ κ : Carrier → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ {x | |(flatCoord x).2| < r} ∧
      ∀ x : Carrier, |(flatCoord x).2| < r →
        0 < κ x ∧ h (f (flatCoord x)) = κ x * flatHeight x :=
  exists_flatFactor hh (isOpen_lt (continuous_abs.comp
    (continuous_snd.comp contMDiff_flatCoord.continuous)) continuous_const)
    fun _ hx => (hf.spec hx).1

/-- **The factor of a half-disc.** -/
theorem IntervalCut.exists_capFactor {U U' : C} {ψ : boundaryFields k M N U}
    {ψ' : boundaryFields k N M U'} (Y : IntervalCut X f r M N U U' ψ ψ') {h : Y.sheet.carrier → ℝ}
    (hh : IsBoundaryDefining h) (b : Bool) :
    ∃ κ : Carrier → ℝ, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ κ {x | -r < side b * (flatCoord x).2} ∧
      ∀ x : Carrier, -r < side b * (flatCoord x).2 →
        0 < κ x ∧ h (Y.cap b (flatCoord x)) = κ x * flatHeight x :=
  exists_flatFactor hh (isOpen_lt continuous_const (continuous_const.mul
    (continuous_snd.comp contMDiff_flatCoord.continuous))) fun x hx =>
      flatPt_flatCoord x ▸ Y.isLocalDiffeomorphAt_cap b ⟨flatCoord_mem x, hx⟩

end DefectTQFT.FRS

end
