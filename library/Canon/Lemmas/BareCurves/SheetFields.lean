/-
Fields of endomorphisms on one sheet of a surface.
-/
import Canon.Lemmas.BareCurves.Linear.TubeField

/-!
# Fields of endomorphisms on sheets

A surface that is not embedded passes several times through an open set of the ambient manifold.
Forms along an immersed part of the surface are given by fields of endomorphisms that act on one of
these sheets.

## Main results

* `BareCurves.exists_sheetField`: a field with given values on the tangent vectors of one sheet.
* `BareCurves.exists_sheetFields`: forms along a surface as combinations of such fields.
-/

open Bundle Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}

omit [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- On its sheet a point has a neighbourhood to which the sheet returns only there. -/
theorem exists_isOpen_sheet [CompactSpace S] (hu : Continuous u) {W : Set X} (hW : IsOpen W) {q : S}
    (hq : u q ∈ W) (hinj : InjOn u (connectedComponentIn (u ⁻¹' W) q)) {D : Set S} (hD : IsOpen D)
    (hqD : q ∈ D) :
    ∃ G, IsOpen G ∧ u q ∈ G ∧ ∀ p ∈ connectedComponentIn (u ⁻¹' W) q, u p ∈ G → p ∈ D := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  set C := connectedComponentIn (u ⁻¹' W) q with hC
  have hCo : IsOpen C := (hW.preimage hu).connectedComponentIn
  have hqC : q ∈ C := mem_connectedComponentIn hq
  have hK : IsCompact (closure C \ (C ∩ D)) := isClosed_closure.sdiff (hCo.inter hD) |>.isCompact
  refine ⟨(u '' (closure C \ (C ∩ D)))ᶜ, (hK.image hu).isClosed.isOpen_compl, ?_,
    fun p hp hpG => ?_⟩
  · rintro ⟨p, ⟨hp, hpD⟩, hpq⟩
    have hpW : p ∈ u ⁻¹' W := show u p ∈ W from hpq ▸ hq
    have hpC : p ∈ C := by
      obtain ⟨r, hrp, hrC⟩ := mem_closure_iff.1 hp _
        ((hW.preimage hu).connectedComponentIn (x := p)) (mem_connectedComponentIn hpW)
      rw [hC, connectedComponentIn_eq hrC, ← connectedComponentIn_eq hrp]
      exact mem_connectedComponentIn hpW
    exact hpD ⟨hpC, hinj hpC hqC hpq ▸ hqD⟩
  · by_contra h
    exact hpG ⟨p, ⟨subset_closure hp, fun h' => h h'.2⟩, rfl⟩

/-- **A field of endomorphisms** with given values on the tangent vectors of one sheet. -/
theorem exists_sheetField [CompactSpace S] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {q : S}
    (hq : q ∈ (𝓡∂ 2).interior S) (hi : Injective (curveDeriv (E := E) u q)) {W L : Set X}
    (hW : IsOpen W) (hqW : u q ∈ W) (hL : IsClosed L) (hqL : u q ∉ L)
    (hinj : InjOn u (connectedComponentIn (u ⁻¹' W) q)) :
    ∃ D, IsOpen D ∧ q ∈ D ∧ D ⊆ connectedComponentIn (u ⁻¹' W) q ∧
      ∀ h : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
        (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun b : TangentBundle (𝓡∂ 2) S =>
          (⟨u b.1, h b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) → tsupport h ⊆ D →
        ∃ R : EndoField E X, (∀ x, IsSmoothEndoAt R x) ∧
          (∃ C, IsCompact C ∧ C ⊆ W \ L ∧ ∀ x ∉ C, R x = 0) ∧
          ∀ p ∈ connectedComponentIn (u ⁻¹' W) q, ∀ b,
            structureAt R (u p) (curveDeriv u p b) = h p b := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨V, ρ, hV, hqV, hρ, hρu⟩ := exists_retraction_of_immersion hu hq hi
  set x₀ := u q with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) x₀
  obtain ⟨G, hG, hqG, hGD⟩ := exists_isOpen_sheet hu.continuous hW hqW hinj
    (isOpen_setOfPred_eventually_nhds (p := fun r => ρ (u r) = r)) hρu
  have hU₁ : IsOpen (V ∩ φ.source ∩ (fun x => u (ρ x)) ⁻¹' φ.source) :=
    (hu.continuous.comp_continuousOn (hρ.continuousOn.mono inter_subset_left)).isOpen_inter_preimage
      (hV.inter (isOpen_extChartAt_source x₀)) (isOpen_extChartAt_source x₀)
  have hqU₁ : x₀ ∈ V ∩ φ.source ∩ (fun x => u (ρ x)) ⁻¹' φ.source := by
    refine ⟨⟨hqV, hx⟩, ?_⟩
    show u (ρ (u q)) ∈ φ.source
    rwa [hρu.self_of_nhds]
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.1
    (((hG.inter (hW.sdiff hL)).inter hU₁).mem_nhds ⟨⟨hqG, hqW, hqL⟩, hqU₁⟩)
  refine ⟨connectedComponentIn (u ⁻¹' W) q ∩ {p | ∀ᶠ r in 𝓝 p, ρ (u r) = r} ∩
    u ⁻¹' interior {x | f x = 1}, ?_, ?_, fun p hp => hp.1.1, fun h hh hD => ?_⟩
  · exact ((hW.preimage hu.continuous).connectedComponentIn.inter
      isOpen_setOfPred_eventually_nhds).inter (isOpen_interior.preimage hu.continuous)
  · exact ⟨⟨mem_connectedComponentIn hqW, hρu⟩, mem_interior_iff_mem_nhds.2 f.eventuallyEq_one⟩
  let T (x : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x x₀ x
  let T' (x : X) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) x₀ x x
  let D (x : X) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, E) (𝓡∂ 2) ρ x
  let R₀ : EndoField E X := fun x => (T' x).comp ((T (u (ρ x))).comp ((h (ρ x)).comp (D x)))
  refine ⟨fun x => f x • R₀ x, fun x => ?_, ⟨tsupport f, f.hasCompactSupport, fun x hx =>
    (hf hx).1.2, fun x hx => ?_⟩, fun p hp b => ?_⟩
  · by_cases hx : x ∈ tsupport f
    · obtain ⟨-, ⟨hxV, hxφ⟩, hxρ⟩ := hf hx
      refine IsSmoothEndoAt.smul (isSmoothEndoAt_of_apply fun w hw => ?_) f.contMDiffAt
      exact contMDiffAt_tangentCoordChange_of_function contMDiffAt_id
        (contMDiffAt_tangentCoordChange_apply (ContMDiffAt.comp x (hh _)
          (contMDiffAt_mfderiv_field hV hρ hxV hw)) hxρ) hxφ
    · refine (isSmoothEndoAt_zero (X := X) (E := E)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  · show f (u p) • T' (u p) (T (u (ρ (u p))) (h (ρ (u p)) (D (u p) (curveDeriv u p b)))) = h p b
    have hp1 (hph : h p ≠ 0) : f (u p) = 1 :=
      interior_subset (s := {x | f x = 1}) (hD (subset_closure (mem_support.2 hph))).2
    by_cases hpf : u p ∈ tsupport f
    · obtain ⟨⟨hpG, -⟩, ⟨hpV, hpφ⟩, -⟩ := hf hpf
      have hpρ : ∀ᶠ r in 𝓝 p, ρ (u r) = r := hGD p hp hpG
      have hDb : D (u p) (curveDeriv u p b) = b :=
        congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L b)
          (hasMFDerivAt_unique (((hρ.contMDiffAt (hV.mem_nhds hpV)).mdifferentiableAt
            (by simp)).hasMFDerivAt.comp p ((hu p).mdifferentiableAt (by simp)).hasMFDerivAt)
            ((hasMFDerivAt_id p).congr_of_eventuallyEq hpρ))
      have hT (v : E) : T' (u p) (T (u p) v) = v :=
        (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hpφ⟩, mem_extChartAt_source _⟩).trans
          (tangentCoordChange_self (mem_extChartAt_source _))
      rw [hpρ.self_of_nhds, hDb, hT]
      by_cases hph : h p = 0
      · rw [hph, zero_apply, smul_zero]
      · rw [hp1 hph, one_smul]
    · have hph : h p = 0 := by_contra fun hph => hpf (subset_closure (by
        rw [mem_support, hp1 hph]
        exact one_ne_zero))
      rw [image_eq_zero_of_notMem_tsupport hpf, zero_smul, hph, zero_apply]

/-- **Forms along a surface** as combinations of fields of endomorphisms, each on one sheet. -/
theorem exists_sheetFields [CompactSpace S] [T2Space S] (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {L : Set X} (hL : IsClosed L) {O : Set S} (hO : ∀ q ∈ O, q ∈ (𝓡∂ 2).interior S ∧
      Injective (curveDeriv (E := E) u q) ∧ u q ∉ L) {W : S → Set X}
    (hW : ∀ q ∈ O, IsOpen (W q) ∧ u q ∈ W q ∧ InjOn u (connectedComponentIn (u ⁻¹' W q) q)) {n : ℕ}
    {h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hh : ∀ j, (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun b : TangentBundle (𝓡∂ 2) S =>
      (⟨u b.1, h j b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧ tsupport (h j) ⊆ O) :
    ∃ (N : ℕ) (q : Fin N → S) (R : Fin N → EndoField E X),
      (∀ k, q k ∈ O ∧ (∀ x, IsSmoothEndoAt (R k) x) ∧
        ∃ C, IsCompact C ∧ C ⊆ W (q k) \ L ∧ ∀ x ∉ C, R k x = 0) ∧
      ∀ c : Fin n → ℝ, ∃ c' : Fin N → ℝ, ∀ l : Fin N → S → ℝ, (∀ k p, u p ∈ W (q k) →
        l k p = (connectedComponentIn (u ⁻¹' W (q k)) (q k)).indicator 1 p) → ∀ p b,
          (∑ k, (c' k * l k p) • structureAt (R k) (u p)) (curveDeriv u p b) =
            ∑ j, c j • h j p b := by
  classical
  choose! D hDo hqD hDC hDR using fun q (hq : q ∈ O) => exists_sheetField (L := L) hu (hO q hq).1
    (hO q hq).2.1 (hW q hq).1 (hW q hq).2.1 hL (hO q hq).2.2 (hW q hq).2.2
  have hZ : IsCompact (⋃ j, tsupport (h j)) := isCompact_iUnion fun j =>
    (isClosed_tsupport (h j)).isCompact
  have hZO : ⋃ j, tsupport (h j) ⊆ O := iUnion_subset fun j => (hh j).2
  obtain ⟨t, ht⟩ := hZ.elim_nhds_subcover' (fun q _ => D q) fun q hq =>
    (hDo q (hZO hq)).mem_nhds (hqD q (hZO hq))
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) hZ.isClosed
    (fun r : t => D r.1) (fun r => hDo _ (hZO r.1.2)) fun p hp =>
      let ⟨r, hr, hpr⟩ := mem_iUnion₂.1 (ht hp)
      mem_iUnion.2 ⟨⟨r, hr⟩, hpr⟩
  have hs (r : t) (j : Fin n) : tsupport (fun p => χ r p • h j p) ⊆ D r.1 :=
    (closure_mono (support_smul_subset_left _ _)).trans (hχ r)
  choose R hRs hRC hRh using fun x : Fin n × t =>
    hDR x.2.1 (hZO x.2.1.2) (fun p => χ x.2 p • h x.1 p)
      (contMDiff_field_iff.2 fun v => ⟨(hu _).comp v (Bundle.contMDiff_proj _ v),
        (((χ x.2).contMDiff.contMDiffAt.comp v (Bundle.contMDiff_proj _ v)).smul
          (contMDiff_field_iff.1 (hh x.1).1 v).2).congr_of_eventuallyEq
            (.of_forall fun _ => map_smul _ _ _)⟩) (hs x.2 x.1)
  let ε := Fintype.equivFin (Fin n × t)
  refine ⟨_, fun k => (ε.symm k).2.1, fun k => R (ε.symm k), fun k =>
    ⟨hZO (ε.symm k).2.1.2, hRs _, hRC _⟩, fun c => ⟨fun k => c (ε.symm k).1, fun l hl p b => ?_⟩⟩
  have key (k) : l k p • structureAt (R (ε.symm k)) (u p) (curveDeriv u p b) =
      χ (ε.symm k).2 p • h (ε.symm k).1 p b := by
    obtain ⟨C, -, hC, hRC⟩ := hRC (ε.symm k)
    by_cases hp : p ∈ connectedComponentIn (u ⁻¹' W (ε.symm k).2.1) (ε.symm k).2.1
    · rw [hl k p (show p ∈ u ⁻¹' _ from connectedComponentIn_subset _ _ hp), indicator_of_mem hp,
        Pi.one_apply, one_smul]
      exact hRh (ε.symm k) p hp b
    · have h0 : χ (ε.symm k).2 p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp (hDC _ (hZO (ε.symm k).2.1.2) (hχ _ h))
      rw [h0, zero_smul]
      by_cases hpW : u p ∈ W (ε.symm k).2.1
      · rw [hl k p hpW, indicator_of_notMem hp, zero_smul]
      · have h1 : structureAt (R (ε.symm k)) (u p) = 0 := hRC _ fun h => hpW (hC h).1
        rw [h1, zero_apply, smul_zero]
  simp only [sum_apply, smul_apply, mul_smul, key]
  rw [ε.symm.sum_comp fun x => c x.1 • χ x.2 p • h x.1 p b, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ∑ r, c j • χ r p • h j p b = c j • h j p b
  rw [← Finset.smul_sum, ← Finset.sum_smul]
  by_cases hj : h j p = 0
  · simp [hj]
  · have h1 := χ.sum_eq_one (mem_iUnion.2 ⟨j, subset_closure hj⟩)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1, one_smul]

end BareCurves
