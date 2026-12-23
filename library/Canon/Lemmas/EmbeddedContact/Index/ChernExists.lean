/-
Punctured surfaces have relative Chern numbers.
-/
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Index.GenericZeros
import Canon.Lemmas.EmbeddedContact.Index.LocalFrame
import Canon.Lemmas.GaugeAnalysis.CompatibleStructure

/-!
# Existence of relative Chern numbers

A section of the contact planes without zeros on the orbits at the ends of a surface has, along the
surface, its zeros in a compact set.  A small change in a compact set makes them transverse.

## Main results

* `EmbeddedContact.exists_hasRelativeChernNumber`
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

section Surface

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ω D] [T2Space D]
  {f : D → M} {U : Set D}

/-- A section of the contact planes along a surface with compact support and without a zero at a
given point. -/
theorem exists_localSection (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) {x : D} (hx : x ∈ U) :
    ∃ b : D → EuclideanSpace ℝ (Fin 3), ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
        (fun z => (⟨f z, b z⟩ : TangentBundle (𝓡 3) M)) U ∧ (∀ z, α (f z) (fun _ => b z) = 0) ∧
      b x ≠ 0 ∧ ∃ L : Set D, IsCompact L ∧ L ⊆ U ∧ ∀ z ∉ L, b z = 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D := HeegaardFloer.SmoothEmbedding.isManifold_real D
  obtain ⟨φ, hφk, hφ0, hφ⟩ := exists_localFrame hα hJ (f x)
  have hopen := (chartAt (EuclideanSpace ℝ (Fin 3)) (f x)).open_source
  have hN : U ∩ f ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f x)).source ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx) ((hf.continuousOn.continuousAt (hU.mem_nhds hx))
      (hopen.mem_nhds (mem_chart_source _ _)))
  obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1 hN
  refine ⟨fun z => β z • φ (f z), fun z hz => ?_, fun z => ?_, ?_, tsupport β, β.hasCompactSupport,
    hβ.trans inter_subset_left, fun z hz => ?_⟩
  · have hfz := hf.contMDiffAt (hU.mem_nhds hz)
    by_cases h : z ∈ tsupport β
    · exact (Manifold.contMDiffAt_smul_along β.contMDiff.contMDiffAt ((hφ.contMDiffAt
        (hopen.mem_nhds (hβ h).2)).comp z hfz)).contMDiffWithinAt
    · refine ((Manifold.contMDiffAt_zero_along hfz).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with z' hz'
      exact congrArg (Bundle.TotalSpace.mk (f z')) ((congrArg (· • _) hz').trans (zero_smul ℝ _))
  · let A := (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm (α (f z))
    exact (map_smul A (β z) _).trans ((congrArg (β z • ·) (hφk (f z))).trans (smul_zero _))
  · exact ((congrArg (· • φ (f x)) β.eq_one).trans (one_smul ℝ _)).trans_ne hφ0
  · exact (congrArg (· • φ (f z)) (image_eq_zero_of_notMem_tsupport hz)).trans (zero_smul ℝ _)

/-- **Transverse zeros.**  A section of the contact planes along a surface with its zeros in a
compact set has only transverse zeros after a change in a compact set. -/
theorem exists_zeroSign_ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f U) {s : D → EuclideanSpace ℝ (Fin 3)}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞ (fun z => (⟨f z, s z⟩ : TangentBundle (𝓡 3) M)) U)
    (hsk : ∀ z ∈ U, α (f z) (fun _ => s z) = 0) {K : Set D} (hK : IsCompact K) (hKU : K ⊆ U)
    (h0 : ∀ z ∈ U \ interior K, s z ≠ 0) :
    ∃ (s' : D → EuclideanSpace ℝ (Fin 3)) (L : Set D), IsCompact L ∧ L ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞ (fun z => (⟨f z, s' z⟩ : TangentBundle (𝓡 3) M)) U ∧
      (∀ z ∈ U, α (f z) (fun _ => s' z) = 0) ∧ (∀ z ∈ U \ L, s' z = s z) ∧
      {z ∈ U | s' z = 0}.Finite ∧ ∀ z ∈ U, s' z = 0 → zeroSign α f s' z ≠ 0 := by
  classical
  choose! b hb hbk hb0 L hL hLU hbL using fun x hx => exists_localSection hα hJ hU hf (x := x) hx
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover (fun x => {z | b x z ≠ 0}) fun x hx =>
    eventually_ne_zero ((hb x (hKU hx)).contMDiffAt (hU.mem_nhds (hKU hx))).continuousAt
      (hb0 x (hKU hx))
  let B (i : ↥t) := b i
  have hBU (i : ↥t) := hb i (hKU (ht i i.2))
  have hBk (i : ↥t) := hbk i (hKU (ht i i.2))
  let L₀ := K ∪ ⋃ i ∈ t, L i
  have hL₀ : IsCompact L₀ := hK.union (t.isCompact_biUnion fun i hi => hL i (hKU (ht i hi)))
  have hL₀U : L₀ ⊆ U := union_subset hKU (iUnion₂_subset fun i hi => hLU i (hKU (ht i hi)))
  have hout (c : ↥t → ℂ) (z) (hz : z ∉ L₀) : addCombination J f s B c z = s z := by
    refine (congrArg (s z + ·) (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero _)
    have h1 : B i z = 0 := hbL i (hKU (ht i i.2)) z fun h =>
      hz (.inr (mem_iUnion₂.2 ⟨i, i.2, h⟩))
    have h2 : (show EuclideanSpace ℝ (Fin 3) from J (f z) 0) = 0 := map_zero (J (f z))
    rw [h1, smul_zero, zero_add]
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (c i).im • v) h2).trans (smul_zero _)
  have hev : ∀ᶠ c in 𝓝 (0 : ↥t → ℂ), ∀ z ∈ L₀ \ interior K, addCombination J f s B c z ≠ 0 := by
    refine (hL₀.diff isOpen_interior).eventually_forall_of_forall_eventually fun z hz => ?_
    have hzU := hL₀U hz.1
    have hsz := h0 z ⟨hzU, hz.2⟩
    have hsc := (hs.contMDiffAt (hU.mem_nhds hzU)).continuousAt
    have h1 : ContinuousAt (fun q : (↥t → ℂ) × D =>
        1 + ∑ i, q.1 i * sectionRatio α J f s (B i) q.2) (0, z) :=
      continuousAt_const.add (tendsto_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).continuousAt.mul ((continuousAt_sectionRatio hα
          hJ hsc ((hBU i).contMDiffAt (hU.mem_nhds hzU)).continuousAt (hsk z hzU)
            hsz).comp_of_eq continuousAt_snd rfl))
    filter_upwards [h1.eventually_ne (y := 0) (by simp), continuousAt_snd.eventually
      ((hU.eventually_mem hzU).and (eventually_ne_zero hsc hsz))] with q h2 h3 h4
    have h5 := sectionRatio_addCombination (s := s) hα hJ (hsk _ h3.1) h3.2
      (fun i => hBk i q.2) q.1
    rw [sectionRatio_self hα hJ (hsk _ h3.1) h3.2, sectionRatio, h4] at h5
    exact h2 (h5.symm.trans (map_zero _))
  obtain ⟨c, hc, hc'⟩ := (MeasureTheory.Measure.dense_of_ae (ae_forall_zeroSign_ne_zero hα hJ hU hs
    hBU (fun i z _ => hBk i z) hK hKU fun z hz => by
      obtain ⟨i, hi, hiz⟩ := mem_iUnion₂.1 (hKt hz)
      exact ⟨⟨i, hi⟩, hiz⟩)).inter_nhds_nonempty hev
  have hzK (z) (hz : z ∈ U) (h : addCombination J f s B c z = 0) : z ∈ K := by
    by_contra hzK
    have hzi : z ∉ interior K := fun h => hzK (interior_subset h)
    by_cases hzL : z ∈ L₀
    · exact hc' z ⟨hzL, hzi⟩ h
    · exact h0 z ⟨hz, hzi⟩ ((hout c z hzL).symm.trans h)
  have hsm (z) (hz : z ∈ U) := contMDiffAt_addCombination hJ (hs.contMDiffAt (hU.mem_nhds hz))
    (fun i => (hBU i).contMDiffAt (hU.mem_nhds hz)) c
  refine ⟨addCombination J f s B c, L₀, hL₀, hL₀U, fun z hz => (hsm z hz).contMDiffWithinAt,
    fun z hz => form_addCombination hJ (hsk z hz) (fun i => hBk i z) c, fun z hz => hout c z hz.2,
    ?_, fun z hz h => hc z (hzK z hz h) h⟩
  by_contra hinf
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK fun z hz =>
    hzK z hz.1 hz.2
  refine accPt_iff_frequently_nhdsNE.1 hacc ?_
  by_cases h : addCombination J f s B c z = 0
  · exact (eventually_ne_zero_of_zeroSign_ne_zero hα hJ ((hU.eventually_mem (hKU hz)).mono hsm) h
      (hc z hz h)).mono fun z' h1 h2 => h1 h2.2
  · exact nhdsWithin_le_nhds ((eventually_ne_zero (hsm z (hKU hz)).continuousAt h).mono
      fun z' h1 h2 => h1 h2.2)

end Surface

/-- The zeros of a section of the contact planes along a surface form a compact set. -/
theorem IsFramedSurface.isCompact_zeros [T2Space M] {u : Parametrisation M}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α) (hu : IsFramedSurface α ψ u)
    (hψ : Continuous fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) :
    IsCompact {z ∈ u.interior | ψ (u.map z).2 = 0} := by
  obtain ⟨-, _, _, hs, hends⟩ := hu
  have hU := u.isOpen_interior
  refine (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)).isCompact
  by_cases hzu : z ∈ u.interior
  · have h1 : ContinuousAt (fun z => (u.map z).2) z :=
      continuous_snd.continuousAt.comp (hs.continuousOn.continuousAt (hU.mem_nhds hzu))
    filter_upwards [eventually_ne_zero (f := fun z => (u.map z).2) (w := fun z => ψ (u.map z).2)
      (hψ.continuousAt.comp h1) fun h => hz ⟨hzu, h⟩] with z' h1 h2 using h1 h2.2
  · have hzp : z ∈ u.punctures := not_not.1 hzu
    obtain ⟨σ, C, m, he, hfr, -⟩ := hends z hzp
    have h1 := (he.tendsToEnd hα).near (mem_nhdsSet_iff_forall.2 fun y hy => eventually_ne_zero
      (f := id) hψ.continuousAt (hfr y hy).2)
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with z' h1 h2
    exact h1 (fun h => h2.1 (h ▸ hzp)) 0 ⟨le_rfl, zero_le_one⟩ h2.2

/-- **Relative Chern numbers exist.** -/
theorem exists_hasRelativeChernNumber [CompactSpace M] [T2Space M] {u : Parametrisation M}
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hker : ∀ x, α x (fun _ => ψ x) = 0) (hu : IsFramedSurface α ψ u) :
    ∃ c, HasRelativeChernNumber α ψ u c := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨hm, hC, hT, hsm, hends⟩ := id hu
  set f : u.Domain → M := fun z => (u.map z).2
  have hU := u.isOpen_interior
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f u.interior := contMDiff_snd.comp_contMDiffOn hsm
  have hs := hψ.comp_contMDiffOn hf
  obtain ⟨K, hK, hZK, hKU⟩ := exists_compact_between
    (hu.isCompact_zeros hα hψ.continuous) hU (sep_subset _ _)
  obtain ⟨s, L, hL, hLU, hs', hsk, hsL, hfin, hsign⟩ := exists_zeroSign_ne_zero hα hJ hU hf hs
    (fun z _ => hker (f z)) hK hKU fun z hz h => hz.2 (hZK ⟨hz.1, h⟩)
  exact ⟨_, hu, s, L, hL, hLU, hs', hsk, hsL, hfin.toFinset, hfin.coe_toFinset,
    fun z hz => hsign z (hfin.mem_toFinset.1 hz).1 (hfin.mem_toFinset.1 hz).2, rfl⟩

end EmbeddedContact
