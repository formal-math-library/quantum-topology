/-
A chart of the 3-sphere over the half-space that is of class C¹ and not smooth.
-/
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.RoughCylinder

/-!
# A rough chart of the 3-sphere

The chart `CGP.SphereUnknot.chart` after the map `(x, y, z) ↦ (x + x |x|, y, z)` of space.

## Main definitions and results

* `CGP.SphereUnknot.roughChart`: the chart.
* `CGP.SphereUnknot.contMDiff_one_roughChart`, `CGP.SphereUnknot.injective_roughChart`,
  `CGP.SphereUnknot.preserves_roughChart`: it is of class `C¹`, injective and preserves orientation.
* `CGP.SphereUnknot.not_contMDiff_roughChart`: it is not smooth.
-/

open scoped Manifold ContDiff
open RibbonGraphB

noncomputable section

namespace CGP.SphereUnknot

/-- The map `(x, y, z) ↦ (x + x |x|, y, z)` of space. -/
def roughSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + p.1 * |p.1|, p.2)

theorem contDiff_one_roughSpace : ContDiff ℝ 1 roughSpace :=
  (contDiff_fst.add (Real.contDiff_one_mul_abs.comp contDiff_fst)).prodMk contDiff_snd

theorem injective_roughSpace : Function.Injective roughSpace := fun _ _ h =>
  Prod.ext (Skein.strictMono_add_mul_abs.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)

theorem hasFDerivAt_roughSpace (p : ℝ × ℝ × ℝ) :
    HasFDerivAt roughSpace (((1 + 2 * |p.1|) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  HasFDerivAt.prodMk ((Skein.hasDerivAt_add_mul_abs p.1).comp_hasFDerivAt
    (h₂ := fun x : ℝ => x + x * |x|) p hasFDerivAt_fst) (hasFDerivAt_snd (p := p))

theorem preserves_roughSpace :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) roughSpace := fun p => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [(hasFDerivAt_roughSpace p).fderiv]
  refine lt_of_lt_of_eq (show 0 < 1 + 2 * |p.1| by positivity) (Eq.symm ?_)
  have h := LinearMap.det_prodMap (R := ℝ) ((1 + 2 * |p.1|) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
    (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
  exact h.trans (by simp)

/-- The chart of the 3-sphere after the rough map of space. -/
def roughChart (p : ℝ × ℝ × ℝ) : Carrier :=
  chart (roughSpace p)

theorem contMDiff_one_roughChart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 roughChart :=
  (contMDiff_chart.of_le (by exact_mod_cast le_top)).comp contDiff_one_roughSpace.contMDiff

theorem injective_roughChart : Function.Injective roughChart :=
  injective_chart.comp injective_roughSpace

theorem preserves_roughChart :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.OverHalfSpace.orientation (2 + 1) (Manifold.sphereOrientation (2 + 1)))
      roughChart := fun p =>
  (preserves_chart _).comp (preserves_roughSpace p) (contMDiff_chart.mdifferentiableAt (by simp))
    (contDiff_one_roughSpace.contMDiff.mdifferentiableAt one_ne_zero)

/-- The rough chart is not smooth: the stereographic coordinates would be smooth. -/
theorem not_contMDiff_roughChart :
    ¬ ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ roughChart := fun h => by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p => roundChart (roughSpace p) :=
    (Manifold.OverHalfSpace.diffeomorph (2 + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞).symm.contMDiff.comp h
  have h2 : ContDiff ℝ ∞ fun x : ℝ =>
      (roundChart (roughSpace (x, 0)) : EuclideanSpace ℝ (Fin 4)) :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      Manifold.fact_finrank_euclideanSpace_succ 3
    (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp h1)).comp
      (contDiff_id.prodMk contDiff_const)
  have h3 := contDiff_euclidean.1 h2
  have h4 : ∀ x : ℝ, 1 - (roundChart (roughSpace (x, 0)) : EuclideanSpace ℝ (Fin 4)) 3 =
      2 / (‖roundScale (roughSpace (x, 0))‖ ^ 2 + 1) := fun x => by
    rw [roundChart, Knot.stereoInv_apply]
    have : ‖roundScale (roughSpace (x, 0))‖ ^ 2 + 1 ≠ 0 := by positivity
    simp only [Matrix.cons_val]
    field_simp
    ring
  have h5 := (h3 0).div (contDiff_const.sub (h3 3)) fun x => (h4 x).trans_ne (by positivity)
  have h6 : (fun x : ℝ => x * |x|) = fun x =>
      (roundChart (roughSpace (x, 0)) : EuclideanSpace ℝ (Fin 4)) 0 /
        (1 - (roundChart (roughSpace (x, 0)) : EuclideanSpace ℝ (Fin 4)) 3) / 4 + 1 / 2 - x := by
    funext x
    have : ‖roundScale (roughSpace (x, 0))‖ ^ 2 + 1 ≠ 0 := by positivity
    have h : roundScale (roughSpace (x, 0)) 0 = 4 * (x + x * |x| - 1 / 2) := by
      simp [roundScale, roughSpace, Skein.ofCoords3_apply]
    rw [h4, roundChart, Knot.stereoInv_apply]
    simp only [Matrix.cons_val, h]
    field_simp
    ring
  refine Real.not_contDiff_two_mul_abs (h6 ▸ ?_)
  exact (((h5.div_const 4).add contDiff_const).sub contDiff_id).of_le
    (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))

end CGP.SphereUnknot
