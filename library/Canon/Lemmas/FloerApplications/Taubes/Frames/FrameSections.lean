/-
Functions as normal sections and as forms along an immersed curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameLengths
import Canon.Lemmas.FloerApplications.Taubes.Frames.Framings
import Canon.Lemmas.FloerApplications.Taubes.Frames.Growth

/-!
# Normal sections and forms as functions

In a frame of the normal planes of an immersed curve and a vector field without zeros on the surface
the normal sections and the forms of type `(0,1)` with normal values are functions.  The frame and
the image of the vector field have bounded lengths at the ends, so the conditions on the growth are
the same.

## Main results

* `FarFloer.Taubes.mem_normalTargets_iff`: forms by their values on a vector field.
* `FarFloer.Taubes.bijOn_frameSection`: the admitted sections and forms are the functions.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {k l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}

section Smooth

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {F : v.Domain → ℂ →L[ℝ] ℝ × Space}

omit [T1Space v.Domain] in
/-- A form is smooth in a chart when its values on the first coordinate vector are. -/
theorem contMDiffOn_chartValue_iff {z₀ : v.Domain} {Y : v.Domain → ℂ}
    (hY : ∀ z ∈ (chartAt ℂ z₀).source, ∃ d : ℂ, d * Y z = 1 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z (d • ContinuousLinearMap.id ℝ ℂ)) :
    let S := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior
    let f : ℂ → ℝ × Space := chartValue (fun _ : Unit => v) (k := ()) F z₀
    (ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w => (f w).1) S ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun w => (⟨(v.map ((chartAt ℂ z₀).symm w)).2, (f w).2⟩ : TangentBundle (𝓡 3) M)) S) ↔
        IsSmoothAlong v (fun z => F z (Y z)) ((chartAt ℂ z₀).source ∩ v.interior) := by
  intro S f
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have h1 (w : ℂ) (hw : w ∈ (chartAt ℂ z₀).target) :
      f w = F ((chartAt ℂ z₀).symm w) (Y ((chartAt ℂ z₀).symm w)) := by
    obtain ⟨d, hdY, hd⟩ := hY _ ((chartAt ℂ z₀).map_target hw)
    have h2 := hasMFDerivAt_chart_symm hw (left_ne_zero_of_mul_eq_one hdY) hd
    refine congrArg (F ((chartAt ℂ z₀).symm w)) ((congrArg (fun L : ℂ →L[ℝ] ℂ => L 1)
      h2.mfderiv).trans ((mul_one d⁻¹).trans (eq_inv_of_mul_eq_one_right hdY).symm))
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀).symm S :=
    contMDiffOn_chart_symm.mono inter_subset_left
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀) ((chartAt ℂ z₀).source ∩ v.interior) :=
    contMDiffOn_chart.mono inter_subset_left
  have h4 : MapsTo (chartAt ℂ z₀) ((chartAt ℂ z₀).source ∩ v.interior) S := fun z hz =>
    ⟨(chartAt ℂ z₀).map_source hz.1, by rw [mem_preimage, (chartAt ℂ z₀).left_inv hz.1]; exact hz.2⟩
  have h5 : MapsTo (chartAt ℂ z₀).symm S ((chartAt ℂ z₀).source ∩ v.interior) := fun w hw =>
    ⟨(chartAt ℂ z₀).map_target hw.1, hw.2⟩
  have h6 (z : v.Domain) (hz : z ∈ (chartAt ℂ z₀).source) : f (chartAt ℂ z₀ z) = F z (Y z) := by
    rw [h1 _ ((chartAt ℂ z₀).map_source hz), (chartAt ℂ z₀).left_inv hz]
  constructor
  · rintro ⟨h7, h8⟩
    refine ⟨(h7.comp h3 h4).congr fun z hz => congrArg Prod.fst (h6 z hz.1).symm,
      (h8.comp h3 h4).congr fun z hz => ?_⟩
    have h9 := congrArg (fun y => (⟨(v.map y).2, (F y (Y y)).2⟩ : TangentBundle (𝓡 3) M))
      ((chartAt ℂ z₀).left_inv hz.1)
    exact h9.symm.trans (congrArg (fun y : ℝ × Space => (⟨_, y.2⟩ : TangentBundle (𝓡 3) M))
      (h1 _ ((chartAt ℂ z₀).map_source hz.1)).symm)
  · rintro ⟨h7, h8⟩
    refine ⟨(h7.comp h2 h5).congr fun w hw => congrArg Prod.fst (h1 w hw.1),
      (h8.comp h2 h5).congr fun w hw => ?_⟩
    exact congrArg (fun y : ℝ × Space => (⟨_, y.2⟩ : TangentBundle (𝓡 3) M)) (h1 w hw.1)

omit [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Forms of type `(0,1)` are complex antilinear. -/
theorem apply_mul_eq_complexLine {x : M} {L : ℂ →L[ℝ] ℝ × Space}
    (hL : ∀ h, L (I * h) = -complexStructure α J x (L h)) (c h : ℂ) :
    L (c * h) = complexLine α J x (L h) (conj c) := by
  have h1 : c * h = c.re • h + c.im • (I * h) := by
    rw [real_smul, real_smul, ← mul_assoc, ← add_mul, re_add_im]
  rw [h1, map_add, map_smul, map_smul, hL, smul_neg, complexLine_apply, conj_re, conj_im, neg_smul]

/-- A form of type `(0,1)` is smooth when its values on a vector field without zeros are. -/
theorem forall_contMDiffOn_chartValue_iff (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hX : IsSurfaceField v σ l X)
    (hF : ∀ z ∈ v.interior, ∀ h, F z (I * h) = -complexStructure α J (v.map z).2 (F z h)) :
    (∀ z₀ ∈ v.interior,
      let S := (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior
      let f : ℂ → ℝ × Space := chartValue (fun _ : Unit => v) (k := ()) F z₀
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w => (f w).1) S ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun w => (⟨(v.map ((chartAt ℂ z₀).symm w)).2, (f w).2⟩ : TangentBundle (𝓡 3) M)) S) ↔
      IsSmoothAlong v (fun z => F z (X z)) v.interior := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have key (z₀ : v.Domain) : ∃ (Y : v.Domain → ℂ) (a : v.Domain → ℂ),
      (∀ z ∈ (chartAt ℂ z₀).source, ∃ d : ℂ, d * Y z = 1 ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z (d • ContinuousLinearMap.id ℝ ℂ)) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => conj (a z)) ((chartAt ℂ z₀).source ∩ v.interior) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => conj (a z)⁻¹) ((chartAt ℂ z₀).source ∩ v.interior) ∧
      ∀ z ∈ (chartAt ℂ z₀).source ∩ v.interior, a z ≠ 0 ∧ X z = a z * Y z := by
    obtain ⟨Y, -, hY⟩ := exists_coordinateField z₀
    have h1 (z : v.Domain) (hz : z ∈ (chartAt ℂ z₀).source ∩ v.interior) :
        fieldInChart v X z₀ (chartAt ℂ z₀ z) ≠ 0 ∧
          X z = fieldInChart v X z₀ (chartAt ℂ z₀ z) * Y z := by
      obtain ⟨d, hdY, hd⟩ := hY z hz.1
      have h2 : fieldInChart v X z₀ (chartAt ℂ z₀ z) = d * X z := by
        unfold fieldInChart
        rw [(chartAt ℂ z₀).left_inv hz.1, hd.mfderiv]
        rfl
      rw [h2, mul_right_comm, hdY, one_mul]
      exact ⟨mul_ne_zero (left_ne_zero_of_mul_eq_one hdY) (hX.ne_zero z hz.2), rfl⟩
    have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ z₀) ((chartAt ℂ z₀).source ∩ v.interior) :=
      contMDiffOn_chart.mono inter_subset_left
    have h4 : MapsTo (chartAt ℂ z₀) ((chartAt ℂ z₀).source ∩ v.interior)
        ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior) := fun z hz =>
      ⟨(chartAt ℂ z₀).map_source hz.1, by
        rw [mem_preimage, (chartAt ℂ z₀).left_inv hz.1]; exact hz.2⟩
    have h5 := hX.contDiffOn z₀
    refine ⟨Y, fun z => fieldInChart v X z₀ (chartAt ℂ z₀ z), hY,
      (conjCLE.contDiff.comp_contDiffOn h5).contMDiffOn.comp h3 h4,
      (conjCLE.contDiff.comp_contDiffOn (h5.inv fun w hw => ?_)).contMDiffOn.comp h3 h4, h1⟩
    have h6 := (h1 _ ⟨(chartAt ℂ z₀).map_target hw.1, hw.2⟩).1
    rwa [(chartAt ℂ z₀).right_inv hw.1] at h6
  refine ⟨fun h => isSmoothAlong_of_forall_exists fun z₀ hz₀ => ?_, fun h z₀ hz₀ => ?_⟩
  · obtain ⟨Y, a, hY, ha, -, hX⟩ := key z₀
    have hU : IsOpen ((chartAt ℂ z₀).source ∩ v.interior) :=
      (chartAt ℂ z₀).open_source.inter isOpen_punctured
    refine ⟨_, hU, ⟨mem_chart_source ℂ z₀, hz₀⟩, ((((contMDiffOn_chartValue_iff hY).1
      (h z₀ hz₀)).complexLine hα hJ hU ha).congr fun z hz => ?_)⟩
    rw [(hX z hz).2, apply_mul_eq_complexLine (hF z hz.2)]
  · obtain ⟨Y, a, hY, -, ha, hX⟩ := key z₀
    have hU : IsOpen ((chartAt ℂ z₀).source ∩ v.interior) :=
      (chartAt ℂ z₀).open_source.inter isOpen_punctured
    refine (contMDiffOn_chartValue_iff hY).2 (((h.mono inter_subset_right).complexLine hα hJ hU
      ha).congr fun z hz => ?_)
    rw [← apply_mul_eq_complexLine (hF z hz.2), (hX z hz).2, inv_mul_cancel_left₀ (hX z hz).1]

end Smooth

section Curve

/-- The admitted normal sections of one curve. -/
theorem mem_normalSections_iff {η : SectionAlong fun _ : Unit => v} :
    η ∈ normalSections α J (fun _ : Unit => v) ↔ (∀ z ∈ v.punctures, η () z = 0) ∧
      IsSmoothAlong v (η ()) v.interior ∧ (∀ z ∈ v.interior, normalPart α J v z (η () z) = η () z) ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ v.interior, 0 ≤ (v.map z).1 →
        metricLength α J (v.map z).2 (η () z) ≤ C * Real.exp (-δ * (v.map z).1)) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ v.interior, (v.map z).1 ≤ 0 →
        metricLength α J (v.map z).2 (η () z) ≤ C * Real.exp (-ε * (v.map z).1) :=
  ⟨fun h => have ⟨h1, h2, h3, h4⟩ := h (); ⟨h1, ⟨h2, h3⟩, h4⟩,
    fun ⟨h1, ⟨h2, h3⟩, h4⟩ _ => ⟨h1, h2, h3, h4⟩⟩

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

theorem IsSmoothAlong.continuousOn_metricLength [T1Space v.Domain] {η : v.Domain → ℝ × Space}
    (hη : IsSmoothAlong v η v.interior) :
    ContinuousOn (fun z => metricLength α J (v.map z).2 (η z)) v.interior :=
  (hη.contMDiffOn_metricForm hα hJ isOpen_punctured hη).continuousOn.sqrt

/-- Functions are the coordinates of sections of a field of lines in a frame. -/
theorem bijOn_frameSection_of_iff [T1Space v.Domain] (hQ : IsLineField α J v (normalPart α J v))
    (he : IsSmoothAlong v e v.interior) (hn : ∀ z ∈ v.interior, normalPart α J v z (e z) = e z)
    (he0 : ∀ z ∈ v.interior, e z ≠ 0)
    (H : ∀ f : v.Domain → ℂ, f ∈ surfaceFields v σ ↔ (∀ p ∈ v.punctures, f p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ v.interior, 0 ≤ (v.map z).1 →
        ‖f z‖ * metricLength α J (v.map z).2 (e z) ≤ C * Real.exp (-δ * (v.map z).1)) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ v.interior, (v.map z).1 ≤ 0 →
        ‖f z‖ * metricLength α J (v.map z).2 (e z) ≤ C * Real.exp (-ε * (v.map z).1)) :
    BijOn (frameSection α J v e) (surfaceFields v σ) (normalSections α J fun _ : Unit => v) := by
  have h1 (z : v.Domain) (hz : z ∈ v.interior) (c : ℂ) :
      quotientMap α J (v.map z).2 (e z) (complexLine α J (v.map z).2 (e z) c) = c := by
    rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (he0 z hz), mul_one]
  have h2 (f : v.Domain → ℂ) (z : v.Domain) : frameSection α J v e f () z =
      complexLine α J (v.map z).2 (e z) (f z) := rfl
  refine ⟨fun f hf => mem_normalSections_iff.2 ?_, fun f hf g hg hfg => funext fun z => ?_,
    fun η hη => ?_⟩
  · obtain ⟨hf0, hf, h3, h4⟩ := (H f).1 hf
    refine ⟨fun z hz => ?_, he.complexLine hα hJ isOpen_punctured hf, fun z hz => ?_, ?_, ?_⟩
    · rw [h2, hf0 z hz, map_zero]
    · rw [h2, hQ.apply_complexLine hz, hn z hz]
    · simpa only [h2, metricLength_complexLine hα hJ] using h3
    · simpa only [h2, metricLength_complexLine hα hJ] using h4
  · by_cases hz : z ∈ v.punctures
    · rw [hf.1 z hz, hg.1 z hz]
    · rw [← h1 z hz (f z), ← h1 z hz (g z), ← h2, ← h2, hfg]
  · obtain ⟨h3, h4, h5, h6, h7⟩ := mem_normalSections_iff.1 hη
    let f (z : v.Domain) : ℂ := quotientMap α J (v.map z).2 (e z) (η () z)
    have hf (z : v.Domain) : complexLine α J (v.map z).2 (e z) (f z) = η () z := by
      by_cases hz : z ∈ v.punctures
      · simp only [f]
        rw [h3 z hz, map_zero, map_zero]
      · exact hQ.complexLine_quotientMap hα hJ hz (hn z hz) (he0 z hz) (h5 z hz)
    refine ⟨f, (H f).2 ⟨fun p hp => ?_, he.contMDiffOn_quotientMap hα hJ isOpen_punctured he0 h4,
      ?_, ?_⟩, funext fun _ => funext hf⟩
    · simp only [f]
      rw [h3 p hp, map_zero]
    · simpa only [← metricLength_complexLine hα hJ, hf] using h6
    · simpa only [← metricLength_complexLine hα hJ, hf] using h7

/-- The admitted right-hand sides for one curve, by their values on a vector field. -/
theorem mem_normalTargets_iff [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ∀ z ∈ v.interior, v.IsHolomorphicAt α J z) (hX : IsSurfaceField v σ l X)
    {F : FormAlong fun _ : Unit => v} :
    F ∈ normalTargets α J (fun _ : Unit => v) ↔ (∀ z ∈ v.punctures, F () z = 0) ∧
      (∀ z ∈ v.interior, normalPart α J v z (F () z (X z)) = F () z (X z) ∧
        ∀ h, F () z (I * h) = -complexStructure α J (v.map z).2 (F () z h)) ∧
      IsSmoothAlong v (fun z => F () z (X z)) v.interior ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ v.interior, 0 ≤ (v.map z).1 →
        metricLength α J (v.map z).2 (F () z (X z)) ≤ C * Real.exp (-δ * (v.map z).1) *
          metricLength α J (v.map z).2 (curveDeriv v z (X z))) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ v.interior, (v.map z).1 ≤ 0 →
        metricLength α J (v.map z).2 (F () z (X z)) ≤ C * Real.exp (-ε * (v.map z).1) *
          metricLength α J (v.map z).2 (curveDeriv v z (X z)) := by
  have key {z : v.Domain} (hz : z ∈ v.interior)
      (hF : ∀ h, F () z (I * h) = -complexStructure α J (v.map z).2 (F () z h)) {C : ℝ}
      (h1 : metricLength α J (v.map z).2 (F () z (X z)) ≤ C *
        metricLength α J (v.map z).2 (curveDeriv v z (X z))) (h : ℂ) :
      metricLength α J (v.map z).2 (F () z h) ≤ C *
        metricLength α J (v.map z).2 (curveDeriv v z h) := by
    have h2 : h = h / X z * X z := (div_mul_cancel₀ _ (hX.ne_zero z hz)).symm
    rw [h2, apply_mul_eq_complexLine hF, ← complexLine_curveDeriv hα hJ (hv z hz),
      metricLength_complexLine hα hJ, metricLength_complexLine hα hJ, norm_conj, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  constructor
  · intro h
    obtain ⟨h1, h2, h3, ⟨δ, hδ, C, h4⟩, h5⟩ := h ()
    refine ⟨h1, fun z hz => ⟨(h3 z hz _).1, fun h => (h3 z hz h).2⟩,
      (forall_contMDiffOn_chartValue_iff hα hJ hX fun z hz h => (h3 z hz h).2).1 h2,
      ⟨δ, hδ, C, fun z hz => h4 z hz (X z)⟩, fun ε hε => ?_⟩
    obtain ⟨C, h5⟩ := h5 ε hε
    exact ⟨C, fun z hz => h5 z hz (X z)⟩
  · rintro ⟨h1, h2, h3, ⟨δ, hδ, C, h4⟩, h5⟩ _
    refine ⟨h1, (forall_contMDiffOn_chartValue_iff hα hJ hX fun z hz => (h2 z hz).2).2 h3,
      fun z hz h => ⟨?_, (h2 z hz).2 h⟩, ⟨δ, hδ, C, fun z hz h h0 =>
        key hz (h2 z hz).2 (h4 z hz h0) h⟩, fun ε hε => ?_⟩
    · rw [← div_mul_cancel₀ h (hX.ne_zero z hz), apply_mul_eq_complexLine (h2 z hz).2,
        normalPart_complexLine hα hJ (hv z hz), (h2 z hz).1]
    · obtain ⟨C, h5⟩ := h5 ε hε
      exact ⟨C, fun z hz h h0 => key hz (h2 z hz).2 (h5 z hz h0) h⟩

/-- Functions are the coordinates of forms of type `(0,1)` in a frame. -/
theorem bijOn_frameForm_of_iff [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hv : ∀ z ∈ v.interior, v.IsHolomorphicAt α J z)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) (hX : IsSurfaceField v σ l X)
    (hQ : IsLineField α J v (normalPart α J v)) (he : IsSmoothAlong v e v.interior)
    (hn : ∀ z ∈ v.interior, normalPart α J v z (e z) = e z) (he0 : ∀ z ∈ v.interior, e z ≠ 0)
    (H : ∀ f : v.Domain → ℂ, f ∈ surfaceFields v σ ↔ (∀ p ∈ v.punctures, f p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧
      (∃ δ > 0, ∃ C : ℝ, ∀ z ∈ v.interior, 0 ≤ (v.map z).1 →
        ‖f z‖ * (metricLength α J (v.map z).2 (e z) / metricLength α J (v.map z).2
          (curveDeriv v z (X z))) ≤ C * Real.exp (-δ * (v.map z).1)) ∧
      ∀ ε > 0, ∃ C : ℝ, ∀ z ∈ v.interior, (v.map z).1 ≤ 0 →
        ‖f z‖ * (metricLength α J (v.map z).2 (e z) / metricLength α J (v.map z).2
          (curveDeriv v z (X z))) ≤ C * Real.exp (-ε * (v.map z).1)) :
    BijOn (frameForm α J v e X) (surfaceFields v σ) (normalTargets α J fun _ : Unit => v) := by
  have h1 (f : v.Domain → ℂ) (z : v.Domain) (h : ℂ) : frameForm α J v e X f () z h =
      complexLine α J (v.map z).2 (e z) (f z * conj ((X z)⁻¹ * h)) := rfl
  have h0 (f : v.Domain → ℂ) (z : v.Domain) (hz : f z = 0) : frameForm α J v e X f () z = 0 :=
    ContinuousLinearMap.ext fun h => by
      rw [h1, hz, zero_mul, map_zero, zero_apply]
  have h2 (f : v.Domain → ℂ) {z : v.Domain} (hz : z ∈ v.interior) :
      frameForm α J v e X f () z (X z) = complexLine α J (v.map z).2 (e z) (f z) :=
    frameForm_apply (hX.ne_zero z hz) f
  have h3 (z : v.Domain) (hz : z ∈ v.interior) (x C E : ℝ) :
      x * (metricLength α J (v.map z).2 (e z) / metricLength α J (v.map z).2
        (curveDeriv v z (X z))) ≤ C * E ↔ x * metricLength α J (v.map z).2 (e z) ≤
          C * E * metricLength α J (v.map z).2 (curveDeriv v z (X z)) := by
    have h3 : 0 < metricLength α J (v.map z).2 (curveDeriv v z (X z)) :=
      Real.sqrt_pos.2 (metricForm_self_pos hα hJ _ fun h =>
        hX.ne_zero z hz (hi z hz (h.trans (map_zero _).symm)))
    rw [← mul_div_assoc, div_le_iff₀ h3]
  refine ⟨fun f hf => (mem_normalTargets_iff hα hJ hv hX).2 ?_, fun f hf g hg => eq_of_frameForm_eq
    hα hJ he0 hX.ne_zero fun p hp => (hf.1 p hp).trans (hg.1 p hp).symm, fun F hF => ?_⟩
  · obtain ⟨hf0, hf, ⟨δ, hδ, C, h4⟩, h5⟩ := (H f).1 hf
    refine ⟨fun z hz => h0 f z (hf0 z hz), fun z hz => ⟨?_, fun h => ?_⟩,
      (he.complexLine hα hJ isOpen_punctured hf).congr fun z hz => h2 f hz,
      ⟨δ, hδ, C, fun z hz h => ?_⟩, fun ε hε => ?_⟩
    · rw [h2 f hz, hQ.apply_complexLine hz, hn z hz]
    · rw [h1, h1, complexStructure_complexLine hα hJ, ← map_neg]
      congr 1
      simp
      ring
    · rw [h2 f hz, metricLength_complexLine hα hJ, ← h3 z hz]
      exact h4 z hz h
    · obtain ⟨C, h5⟩ := h5 ε hε
      refine ⟨C, fun z hz h => ?_⟩
      rw [h2 f hz, metricLength_complexLine hα hJ, ← h3 z hz]
      exact h5 z hz h
  · obtain ⟨h4, h5, h6, ⟨δ, hδ, C, h7⟩, h8⟩ := (mem_normalTargets_iff hα hJ hv hX).1 hF
    let f (z : v.Domain) : ℂ := quotientMap α J (v.map z).2 (e z) (F () z (X z))
    have hf0 (z : v.Domain) (hz : z ∈ v.punctures) : f z = 0 := by
      simp only [f]
      rw [h4 z hz, zero_apply, map_zero]
    have hf {z : v.Domain} (hz : z ∈ v.interior) :
        complexLine α J (v.map z).2 (e z) (f z) = F () z (X z) :=
      hQ.complexLine_quotientMap hα hJ hz (hn z hz) (he0 z hz) (h5 z hz).1
    refine ⟨f, (H f).2 ⟨hf0, he.contMDiffOn_quotientMap hα hJ isOpen_punctured he0 h6,
      ⟨δ, hδ, C, fun z hz h => ?_⟩, fun ε hε => ?_⟩, funext fun _ => funext fun z => ?_⟩
    · rw [h3 z hz, ← metricLength_complexLine hα hJ, hf hz]
      exact h7 z hz h
    · obtain ⟨C, h8⟩ := h8 ε hε
      refine ⟨C, fun z hz h => ?_⟩
      rw [h3 z hz, ← metricLength_complexLine hα hJ, hf hz]
      exact h8 z hz h
    · by_cases hz : z ∈ v.punctures
      · exact (h0 f z (hf0 z hz)).trans (h4 z hz).symm
      · ext1 h
        have h9 := apply_mul_eq_complexLine (h5 z hz).2 (h / X z) (X z)
        rw [div_mul_cancel₀ _ (hX.ne_zero z hz), ← hf hz, complexLine_complexLine hα hJ] at h9
        rw [h1, h9, div_eq_inv_mul, mul_comm]

/-- The linear forms of the value of a normal section are those of the value of its function. -/
theorem image_normalForms (he0 : ∀ z ∈ v.interior, e z ≠ 0) :
    ((fun q f => q (frameSection α J v e f)) '' normalForms fun _ : Unit => v) =
      surfaceForms v := by
  ext q
  constructor
  · rintro ⟨_, ⟨_, z, hz, w, rfl⟩, rfl⟩
    exact ⟨z, hz, w.comp (complexLine α J (v.map z).2 (e z)), rfl⟩
  · rintro ⟨z, hz, w, rfl⟩
    refine ⟨_, ⟨(), z, hz, w.comp (quotientMap α J (v.map z).2 (e z)), rfl⟩, funext fun f => ?_⟩
    refine congrArg w ((quotientMap_complexLine hα hJ _ _ _ _).trans ?_)
    rw [quotientMap_self hα hJ _ (he0 z hz), mul_one]

end Curve

/-- **Normal sections and forms as functions.**  In a frame of the normal planes and a vector field
without zeros the admitted sections, right-hand sides and linear forms are those on functions. -/
theorem bijOn_frameSection [CompactSpace M] [T2Space M] {C : v.Domain → Set M} {m : v.Domain → ℕ}
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z))
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧ IsFrameOn α ψ (C p))
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (he : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (hX : IsSurfaceField v σ l X) :
    BijOn (frameSection α J v e) (surfaceFields v σ) (normalSections α J fun _ : Unit => v) ∧
      BijOn (frameForm α J v e X) (surfaceFields v σ) (normalTargets α J fun _ : Unit => v) ∧
      ((fun q f => q (frameSection α J v e f)) '' normalForms fun _ : Unit => v) =
        surfaceForms v := by
  have : CompactSpace v.Domain := hv.1
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have hQ := isLineField_normalPart hα hJ hv hi
  have h1 (p : v.Domain) (hp : p ∈ v.punctures) :=
    exists_frame_bounds hα hn hJ hv hψ hψα he hX hp (hC p hp).1 (hC p hp).2
  have hT (p : v.Domain) (hp : p ∈ v.punctures) : ∃ T > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p,
      |(v.map z).1 - T * (endCoordinate v p (σ p) z).re| ≤ B := by
    obtain ⟨T, hT, c, hc, B, h⟩ := h1 p hp
    exact ⟨T, hT, B, h.mono fun z h => h.1⟩
  have hh := hv.2.2.2.2.1.continuousOn.fst
  have ha := he.isSmoothAlong.continuousOn_metricLength hα hJ
  have hb := (isSmoothAlong_curveDeriv isOpen_punctured hv.2.2.2.2.1
    hX.contMDiffOn).continuousOn_metricLength hα hJ
  refine ⟨bijOn_frameSection_of_iff hα hJ hQ he.isSmoothAlong he.apply_eq he.ne_zero fun f =>
    mem_surfaceFields_iff hh ha hT fun p hp => ?_,
      bijOn_frameForm_of_iff hα hJ hv.2.2.2.2.2.1 hi hX hQ he.isSmoothAlong he.apply_eq he.ne_zero
        fun f => mem_surfaceFields_iff hh (ha.div hb fun z hz => ?_) hT fun p hp => ?_,
          image_normalForms hα hJ he.ne_zero⟩
  · obtain ⟨T, hT, c, hc, B, h⟩ := h1 p hp
    exact ⟨c, hc, B, h.mono fun z h => h.2.1⟩
  · exact (Real.sqrt_pos.2 (metricForm_self_pos hα hJ _ fun h =>
      hX.ne_zero z hz (hi z hz (h.trans (map_zero _).symm)))).ne'
  · obtain ⟨T, hT, c, hc, B, h⟩ := h1 p hp
    refine ⟨c / max B c, div_pos hc (hc.trans_le (le_max_right B c)), B / c, h.mono fun z h => ?_⟩
    have h2 := hc.trans_le h.2.2.1
    exact ⟨div_le_div₀ (hc.le.trans h.2.1.1) h.2.1.1 h2 (h.2.2.2.trans (le_max_left B c)),
      div_le_div₀ (hc.le.trans (h.2.1.1.trans h.2.1.2)) h.2.1.2 hc h.2.2.1⟩

end FarFloer.Taubes
