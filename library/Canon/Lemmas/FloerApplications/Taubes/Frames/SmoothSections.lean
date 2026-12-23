/-
Smooth sections along a curve in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines
import Canon.Lemmas.Manifold.FormAlongMap

/-!
# Smooth sections along a curve

Sums, complex multiples and scalar products of smooth sections along a curve in a symplectisation
are smooth, and so are the quotients of sections of a field of complex lines.

## Main results

* `FarFloer.Taubes.isSmoothAlong_curveDeriv`
* `FarFloer.Taubes.IsSmoothAlong.add`, `IsSmoothAlong.complexLine`
* `FarFloer.Taubes.IsSmoothAlong.contMDiffOn_metricForm`, `contMDiffOn_quotientMap`
-/

universe u

open Complex EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {η ζ : v.Domain → ℝ × Space}
  {U : Set v.Domain}

/-- The derivative of a smooth map along a smooth vector field on the surface is smooth. -/
theorem isSmoothAlong_curveDeriv [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map U) {X : v.Domain → ℂ}
    (hX : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun z => (⟨z, X z⟩ : TangentBundle 𝓘(ℝ, ℂ) v.Domain)) U) :
    IsSmoothAlong v (fun z => curveDeriv v z (X z)) U :=
  ⟨Manifold.contMDiffOn_mfderiv_apply hU (contMDiff_fst.comp_contMDiffOn hv) hX,
    Manifold.contMDiffOn_mfderiv_along hU (contMDiff_snd.comp_contMDiffOn hv) hX⟩

/-- Smoothness is local. -/
theorem isSmoothAlong_of_forall_exists
    (h : ∀ z ∈ U, ∃ W, IsOpen W ∧ z ∈ W ∧ IsSmoothAlong v η W) : IsSmoothAlong v η U :=
  ⟨fun z hz => have ⟨_, hW, hzW, h1⟩ := h z hz
    (h1.1.contMDiffAt (hW.mem_nhds hzW)).contMDiffWithinAt,
  fun z hz => have ⟨_, hW, hzW, h1⟩ := h z hz
    (h1.2.contMDiffAt (hW.mem_nhds hzW)).contMDiffWithinAt⟩

namespace IsSmoothAlong

theorem mono {W : Set v.Domain} (h : IsSmoothAlong v η U) (hW : W ⊆ U) : IsSmoothAlong v η W :=
  ⟨h.1.mono hW, h.2.mono hW⟩

theorem congr (h : IsSmoothAlong v η U) (h' : ∀ z ∈ U, ζ z = η z) : IsSmoothAlong v ζ U :=
  ⟨h.1.congr fun z hz => congrArg Prod.fst (h' z hz), h.2.congr fun z hz =>
    congrArg (fun w : ℝ × Space => (⟨(v.map z).2, w.2⟩ : TangentBundle (𝓡 3) M)) (h' z hz)⟩

theorem add (hU : IsOpen U) (hη : IsSmoothAlong v η U) (hζ : IsSmoothAlong v ζ U) :
    IsSmoothAlong v (fun z => η z + ζ z) U :=
  ⟨hη.1.add hζ.1, fun _ hz => (Manifold.contMDiffAt_add_along (hη.2.contMDiffAt (hU.mem_nhds hz))
    (hζ.2.contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt⟩

theorem smul (hU : IsOpen U) {a : v.Domain → ℝ} (ha : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ a U)
    (hη : IsSmoothAlong v η U) : IsSmoothAlong v (fun z => a z • η z) U :=
  ⟨ha.smul hη.1, fun _ hz => (Manifold.contMDiffAt_smul_along (ha.contMDiffAt (hU.mem_nhds hz))
    (hη.2.contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt⟩

theorem sum {ι : Type*} (s : Finset ι) {η : ι → v.Domain → ℝ × Space} (hU : IsOpen U)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (v.map z).2) U)
    (hη : ∀ i ∈ s, IsSmoothAlong v (η i) U) : IsSmoothAlong v (fun z => ∑ i ∈ s, η i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨contMDiffOn_const, fun z hz => (Manifold.contMDiffAt_zero_along
      (hv.contMDiffAt (hU.mem_nhds hz))).contMDiffWithinAt⟩
  | insert i s hi ih =>
    exact ((hη i (Finset.mem_insert_self i s)).add hU (ih fun j hj =>
      hη j (Finset.mem_insert_of_mem hj))).congr fun z _ => Finset.sum_insert hi

theorem contMDiffOn_contactCovector (hα : Manifold.IsSmoothForm (𝓡 3) α) (hU : IsOpen U)
    (hη : IsSmoothAlong v η U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => contactCovector α (v.map z).2 (η z).2) U := by
  intro z hz
  have h := hη.2.contMDiffAt (hU.mem_nhds hz)
  exact ((hα.contMDiffAt_along (Bundle.contMDiffAt_totalSpace.1 h).1 fun _ =>
    h).congr_of_eventuallyEq (.of_forall fun z => contactCovector_apply _ _)).contMDiffWithinAt

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hU : IsOpen U)
include hα hJ hU

theorem complexStructure (hη : IsSmoothAlong v η U) :
    IsSmoothAlong v (fun z => complexStructure α J (v.map z).2 (η z)) U := by
  refine ⟨(hη.contMDiffOn_contactCovector hα.1 hU).neg, fun z hz => ?_⟩
  have h := hη.2.contMDiffAt (hU.mem_nhds hz)
  have hS := isStableStructure_of_isContactForm hα hJ
  exact (Manifold.contMDiffAt_add_along (Manifold.contMDiffAt_smul_along
    (hη.1.contMDiffAt (hU.mem_nhds hz)) (hS.contMDiff.contMDiffAt.comp z
      (Bundle.contMDiffAt_totalSpace.1 h).1))
        (IsSmoothEndomorphism.contMDiffAt_along hJ.1 h)).contMDiffWithinAt

theorem contMDiffOn_metricForm (hη : IsSmoothAlong v η U) (hζ : IsSmoothAlong v ζ U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => metricForm α J (v.map z).2 (η z) (ζ z)) U := by
  refine ((hη.1.smul hζ.1).add (((hη.contMDiffOn_contactCovector hα.1 hU).smul
    (hζ.contMDiffOn_contactCovector hα.1 hU)).add fun z hz => ?_)).congr
      fun z _ => metricForm_apply _ _ _
  have h1 := hη.2.contMDiffAt (hU.mem_nhds hz)
  have h2 := IsSmoothEndomorphism.contMDiffAt_along hJ.1 (hζ.2.contMDiffAt (hU.mem_nhds hz))
  exact (hα.1.extDeriv.contMDiffAt_along (Bundle.contMDiffAt_totalSpace.1 h1).1 fun i => by
    fin_cases i
    exacts [h1, h2]).contMDiffWithinAt

/-- A smooth section without a zero at a point has none near it. -/
theorem eventually_ne_zero (hη : IsSmoothAlong v η U) {z : v.Domain} (hz : z ∈ U) (h0 : η z ≠ 0) :
    ∀ᶠ w in 𝓝 z, η w ≠ 0 := by
  filter_upwards [((hη.contMDiffOn_metricForm hα hJ hU hη).continuousOn.continuousAt
    (hU.mem_nhds hz)).eventually_ne (metricForm_self_pos hα hJ _ h0).ne'] with w hw h
  rw [h] at hw
  exact hw (map_zero _)

/-- Complex multiples of smooth sections are smooth. -/
theorem complexLine {c : v.Domain → ℂ} (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c U)
    (hη : IsSmoothAlong v η U) :
    IsSmoothAlong v (fun z => complexLine α J (v.map z).2 (η z) (c z)) U :=
  (hη.smul hU (reCLM.contMDiff.comp_contMDiffOn hc)).add hU
    ((hη.complexStructure hα hJ hU).smul hU (imCLM.contMDiff.comp_contMDiffOn hc))

/-- Quotients of smooth sections are smooth. -/
theorem contMDiffOn_quotientMap (hη : IsSmoothAlong v η U) (h0 : ∀ z ∈ U, η z ≠ 0)
    (hζ : IsSmoothAlong v ζ U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => quotientMap α J (v.map z).2 (η z) (ζ z)) U := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun z => (metricForm α J (v.map z).2 (η z) (η z))⁻¹) U := fun z hz =>
    (hη.contMDiffOn_metricForm hα hJ hU hη z hz).inv₀ (metricForm_self_pos hα hJ _ (h0 z hz)).ne'
  exact ((h1.smul (hη.contMDiffOn_metricForm hα hJ hU hζ)).smul contMDiffOn_const).add
    ((h1.smul ((hη.complexStructure hα hJ hU).contMDiffOn_metricForm hα hJ hU hζ)).smul
      contMDiffOn_const)

end IsSmoothAlong

end FarFloer.Taubes
