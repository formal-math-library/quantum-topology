/-
Fillings of a knot whose tube has another radius.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Filling
import Canon.Lemmas.Manifold3.SurgeryMapScale

/-!
# Fillings and the radius of the tube

A filling of a knot with a tube is also one for the tube with another radius, with the same
embedding of the complement.

## Main results

* `FloerAnalysis.Surgery.Filling.scale`: the filling.
-/

open scoped Manifold ContDiff
open Set Knot.Tube

noncomputable section

namespace FloerAnalysis.Surgery.Filling

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p q r s : ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}

/-- **A filling serves every radius of the tube.** -/
def scale (F : Filling oY T p q r s M oM) {c : ℝ} (hc : 0 < c) :
    Filling oY (T.scale c hc.ne') p q r s M oM where
  e := F.e
  h := F.h ∘ discScale c hc.ne'
  isOpenEmbedding := F.isOpenEmbedding
  contMDiff_e := F.contMDiff_e
  orientation := F.orientation
  contMDiff_h := F.contMDiff_h.comp (discScale c hc.ne').toContinuousLinearMap.contMDiff
  preserves_h z := (F.preserves_h _).comp (Manifold3.preservesAt_discScale hc z)
    (F.contMDiff_h.mdifferentiableAt (by simp))
    ((discScale c hc.ne').toContinuousLinearMap.contMDiff (n := ∞).mdifferentiableAt (by simp))
  cover := by rw [(discScale c hc.ne').surjective.range_comp, F.cover]
  det := F.det
  glue y t u θ hy := by
    have key (a : ℝ) : (c : ℂ) * Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I) =
        Complex.exp (((u + Real.log c : ℝ) : ℂ) + (a : ℂ) * Complex.I) := by
      rw [Complex.exp_add, Complex.exp_add, ← mul_assoc, Complex.ofReal_add, Complex.exp_add,
        ← Complex.ofReal_exp (Real.log c), Real.exp_log hc]
      ring
    rw [Function.comp_apply, discScale_apply, key]
    exact F.glue y t (u + Real.log c) θ (hy.trans (by rw [scale_apply, key]))

/-- The embedding of the complement is the same. -/
theorem extend_scale (F : Filling oY T p q r s M oM) {c : ℝ} (hc : 0 < c) :
    (F.scale hc).extend = F.extend :=
  congrArg (fun x => Function.extend Subtype.val F.e fun _ => F.h x) (by simp [discScale_apply])

end FloerAnalysis.Surgery.Filling
