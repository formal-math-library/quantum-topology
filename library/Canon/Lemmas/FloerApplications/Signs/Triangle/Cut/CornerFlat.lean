/-
Flatness where a constant map is read in the turned coordinates.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerWindow
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.FlatChange

/-!
# Constant maps in the turned coordinates

Where the zero section of a chart family is one point its fibre derivative is differentiable along
it.  A frame along a constant map on the turned strip, with the potential that is its derivative
in the equation, read at the coordinates of the triangle and with the potential rewritten there,
is flat on the triangle: that change of coordinates is holomorphic.

## Main results

* `FarFloer.Signs.differentiableWithinAt_fibreDeriv_of_const`: the frame is differentiable.
* `FarFloer.Signs.isFlatAt_of_stripPointAtCorner`: flatness after the change of coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FloerAnalysis
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (cornerCoordinate cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Where the zero section is one point the fibre derivative is differentiable along the strip. -/
theorem differentiableWithinAt_fibreDeriv_of_const [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {z : X} {p : ℝ × ℝ}
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hp : p ∈ strip) (hpV : (p, (0 : Fin d → ℂ)) ∈ V)
    (hz : ∀ᶠ a in 𝓝[strip] p, Φ (a, 0) = z) :
    DifferentiableWithinAt ℝ (fun a => GLUB.fibreDeriv Φ (a, (0 : Fin d → ℂ))) strip p := by
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  have hUo : IsOpen U :=
    hΦ.continuousOn.isOpen_inter_preimage hV (chartAt (Fin d → ℂ) z).open_source
  have hpU : (p, (0 : Fin d → ℂ)) ∈ U :=
    ⟨hpV, mem_preimage.2 (by rw [hz.self_of_nhdsWithin hp]; exact mem_chart_source _ z)⟩
  have hgs : ContDiffOn ℝ ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun _ hq => hq.2)
  have hD : DifferentiableAt ℝ (fun a : ℝ × ℝ =>
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (a, (0 : Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) p :=
    ((((hgs.contDiffAt (hUo.mem_nhds hpU)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).comp p
        (differentiableAt_id.prodMk (differentiableAt_const (0 : Fin d → ℂ)))).clm_comp
      (differentiableAt_const _)
  have hnear : ∀ᶠ a in 𝓝[strip] p, (a, (0 : Fin d → ℂ)) ∈ U :=
    Eventually.filter_mono nhdsWithin_le_nhds (show ∀ᶠ a in 𝓝 p, (a, (0 : Fin d → ℂ)) ∈ U from
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hUo.mem_nhds hpU))
  have heq : (fun a => GLUB.fibreDeriv Φ (a, (0 : Fin d → ℂ))) =ᶠ[𝓝[strip] p] fun a =>
      (fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (a, (0 : Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
    filter_upwards [hz, hnear] with a ha haU
    refine ContinuousLinearMap.ext fun w => ?_
    subst ha
    refine Eq.symm ((GLUB.fderiv_extChartAt_comp
      ((hΦ.contMDiffAt (hV.mem_nhds haU.1)).mdifferentiableAt (by simp)) haU.2 _).trans ?_)
    rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin d → ℂ)) (x := Φ (a, 0))]
    rfl
  exact hD.differentiableWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hp)

variable {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {z : X} {p : ℝ × ℝ}
  {T : ℝ} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {A J B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Flatness after the change of coordinates.** -/
theorem isFlatAt_of_stripPointAtCorner (hp : p ∈ FloerAnalysis.triangleStrip)
    (hdeep : (cornerCoord p).2 < -1) (hz : r.map p = z)
    (hev : r.frame =ᶠ[𝓝[strip] p] F ∘ stripPointAtCorner T)
    (hF : DifferentiableWithinAt ℝ F strip (stripPointAtCorner T p))
    (hpot : r.potential p =
      (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹ A).comp B)
    (hA : ∀ v, F (stripPointAtCorner T p) (A v) = J (F (stripPointAtCorner T p) v))
    (hB : ∀ w, F (stripPointAtCorner T p) (B w) =
      fderivWithin ℝ F strip (stripPointAtCorner T p) (1, 0) w +
        J (fderivWithin ℝ F strip (stripPointAtCorner T p) (0, 1) w))
    (hJ : ∀ v, J (J v) = -v)
    (hK : (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from K (stripPoint p) z) = J) :
    IsFlatAt r K z p := by
  obtain ⟨hd, h₁, h₂⟩ := fderivWithin_comp_stripPointAtCorner hp hdeep hev hF
  refine ⟨hz, hd, fun w => ?_⟩
  rw [hK, show r.frame p = F (stripPointAtCorner T p) from hev.self_of_nhdsWithin hp.1, hpot,
    h₁, h₂, ← map_inv₀, scaleBy_conj, ContinuousLinearMap.comp_apply,
    Punctured.cornerFactor_apply]
  simp only [map_sub, map_smul, hA, hB, map_add, hJ, add_apply, smul_apply]
  module

end FarFloer.Signs

end
