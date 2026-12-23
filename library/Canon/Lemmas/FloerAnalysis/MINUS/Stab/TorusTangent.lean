/-
The flat tangent bundle of the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The tangent bundle of the torus

The charts of the torus of two angles differ by translations, so a tangent vector has the same
coordinate in all of them, and the tangent bundle is the product of the torus with the plane.

## Main results

* `FloerAnalysis.Stab.contMDiff_torusFibre`, `FloerAnalysis.Stab.contMDiff_torusVector`: the
  coordinate of a tangent vector, and the vector with a given coordinate, are smooth.
-/

open scoped Manifold ContDiff Topology
open Set Bundle HeegaardFloer

noncomputable section

namespace FloerAnalysis.Stab

/-- The coordinate of a tangent vector of the torus is the same in every chart. -/
theorem trivializationAt_torus_apply {p : AngleTorus} (z : TangentBundle 𝓘(ℝ, ℂ) AngleTorus)
    (hz : z.1 ∈ (chartAt ℂ p).source) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : AngleTorus → Type _) p z).2 = z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  obtain ⟨q, v⟩ := z
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    range_id, fderivWithin_univ]
  have hs : (AngleTorus.chart q).symm (AngleTorus.chart q q) = q :=
    (AngleTorus.chart q).left_inv (mem_chart_source ℂ q)
  rw [AngleTorus.chart_symm_eq_proj] at hs
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj p _ (hs.symm ▸ hz)
  set a : ℂ := (((q.1 : ℂ).arg : ℂ) + ((q.2 : ℂ).arg : ℂ) * Complex.I)
  have hev : (fun w => chartAt ℂ p ((chartAt ℂ q).symm w)) =ᶠ[𝓝 (chartAt ℂ q q)]
      fun w => w + a + c := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hc] with w hw
    show chartAt ℂ p ((AngleTorus.chart q).symm w) = _
    rw [AngleTorus.chart_symm_eq_proj]
    exact hw
  show fderiv ℝ (fun w => chartAt ℂ p ((chartAt ℂ q).symm w)) (chartAt ℂ q q) v = v
  rw [hev.fderiv_eq, fderiv_add_const, fderiv_add_const, fderiv_fun_id]
  rfl

/-- The coordinate of a tangent vector of the torus is smooth. -/
theorem contMDiff_torusFibre :
    ContMDiff 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ) ∞
      (fun z : TangentBundle 𝓘(ℝ, ℂ) AngleTorus => (z.2 : ℂ)) := fun z => by
  have h := (Bundle.contMDiffAt_totalSpace.1
    (contMDiffAt_id : ContMDiffAt 𝓘(ℝ, ℂ).tangent 𝓘(ℝ, ℂ).tangent ∞
      (id : TangentBundle 𝓘(ℝ, ℂ) AngleTorus → _) z)).2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((chartAt ℂ z.1).open_source.preimage
    (FiberBundle.continuous_proj _ _)).mem_nhds (mem_chart_source ℂ z.1)] with w hw
  exact (trivializationAt_torus_apply w hw).symm

/-- The tangent vector of the torus with a given foot and coordinate is smooth in both. -/
theorem contMDiff_torusVector :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ).tangent ∞
      (fun a : AngleTorus × ℂ => (⟨a.1, a.2⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus)) := fun a => by
  refine Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_fst, ?_⟩
  refine contMDiffAt_snd.congr_of_eventuallyEq ?_
  filter_upwards [((chartAt ℂ a.1).open_source.preimage continuous_fst).mem_nhds
    (mem_chart_source ℂ a.1)] with w hw
  exact trivializationAt_torus_apply (⟨w.1, w.2⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus) hw

end FloerAnalysis.Stab
