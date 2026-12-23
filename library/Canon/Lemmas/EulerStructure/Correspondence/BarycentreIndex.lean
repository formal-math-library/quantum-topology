/-
The singular field of a triangulation near the barycentres, read in a chart.
-/
import Canon.Lemmas.EulerStructure.Correspondence.BarycentreField
import Canon.Lemmas.EulerStructure.Correspondence.Index

/-!
# The singular field near the barycentres

In a chart at the barycentre of a simplex of a `C¹` triangulation the singular field is nowhere
opposite to a linear field which is minus the identity in the directions of the simplex, and the
identity modulo these directions.

## Main results

* `TriangulationB.IsOfClass.exists_submodule_barycentre`: the comparison with linear fields.
-/

open Set Filter Asymptotics AbstractSimplicialComplex Bundle
open scoped Manifold Topology

noncomputable section

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

omit [IsManifold I 1 M] in
/-- At an inner point of a closed simplex, a linear function which has a minimum there on the model
vanishes in the directions of the simplex. -/
theorem apply_eq_zero_of_mem_faceDirection {n : ℕ} {s : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ closedFace s) (hpos : ∀ i ∈ s, 0 < y i) {g : (Fin n → ℝ) → M}
    {D : (Fin n → ℝ) →L[ℝ] E}
    (hD : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) I g (closedFace s) y D) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ∀ z ∈ range I, ℓ (extChartAt I (g y) (g y)) ≤ ℓ z) {w : Fin n → ℝ}
    (hw : w ∈ faceDirection s) : ℓ (D w) = 0 := by
  have hseg : ∀ᶠ ε : ℝ in 𝓝 0, y + ε • w ∈ closedFace s := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i ∈ s, 0 < (y + ε • w) i := by
      refine (Filter.eventually_all_finset s).2 fun i hi => ?_
      exact continuousAt_const.eventually_lt (by fun_prop) (by simpa using hpos i hi)
    filter_upwards [h1] with ε hε
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => by simp [hy.2 i hi, hw.1 i hi]⟩
    · by_cases hi : i ∈ s
      · exact (hε i hi).le
      · simp [hy.2 i hi, hw.1 i hi]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.2, hy.1.2]
  have h2 : HasFDerivWithinAt (fun z => extChartAt I (g y) (g z)) D (closedFace s) y := by
    have h := hD.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
      Function.comp_id, id_eq] at h
    exact h
  have h3 : HasDerivAt (fun ε : ℝ => y + ε • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h4 : HasDerivAt (fun ε : ℝ => ℓ (extChartAt I (g y) (g (y + ε • w)))) (ℓ (D w)) 0 :=
    ℓ.hasFDerivAt.comp_hasDerivAt 0 (HasFDerivWithinAt.comp_hasDerivAt
      (l := fun z => extChartAt I (g y) (g z)) (t := closedFace s) 0 (by simpa using h2) h3 hseg)
  refine IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun ε => ?_) h4
  simpa using hℓ (extChartAt I (g y) (g (y + ε • w))) ⟨_, rfl⟩

/-- The singular field on a closed simplex, to the first order at a barycentre. -/
theorem IsOfClass.exists_isLittleO (hT : T.IsOfClass I 1) {v : ∀ x : M, TangentSpace I x}
    (hv : T.IsCanonicalFieldOn I v univ) {s t : Finset (Fin T.numVertices)}
    (ht : t ∈ T.complex.faces) {y : Fin T.numVertices → ℝ}
    (hy : ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0) (hyt : y ∈ closedFace t)
    {A : (Fin T.numVertices → ℝ) →L[ℝ] Fin T.numVertices → ℝ}
    (hA : HasFDerivAt barycentreField A y) :
    ∃ (g : (Fin T.numVertices → ℝ) → M) (D : (Fin T.numVertices → ℝ) →L[ℝ] E),
      (∀ z : T.complex.stdRealization,
        (z : Fin T.numVertices → ℝ) ∈ closedFace t → g z = T.toHomeomorph z) ∧
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace t) y D ∧
      (∀ w ∈ faceDirection t, D w = 0 → w = 0) ∧
      ((fun z => extChartAt I (g y) (g z) - extChartAt I (g y) (g y) - D (z - y))
        =o[𝓝[closedFace t] y] fun z => z - y) ∧
      (fun z => tangentCoordChange I (g z) (g y) (g z) (v (g z)) - D (A (z - y)))
        =o[𝓝[closedFace t] y] fun z => z - y := by
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 t ht
  set e := extChartAt I (g y)
  let K := faceCone t
  let ψ : (Fin T.numVertices → ℝ) → M := g ∘ faceProj t
  have hψ : ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I 1 ψ K :=
    hgc.comp contDiffOn_faceProj.contMDiffOn fun w hw => faceProj_mem hw
  have hψg : ∀ z ∈ closedFace t, ψ z = g z := fun z hz => by
    simp only [ψ, Function.comp_apply, faceProj_of_mem hz]
  have hyK : y ∈ K := closedFace_subset_faceCone hyt
  obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hψ.continuousOn e.source (isOpen_extChartAt_source _)
  have hyO : y ∈ O := ((Set.ext_iff.1 hOe _).1 ⟨by
    show ψ y ∈ e.source
    rw [hψg _ hyt]
    exact mem_extChartAt_source _, hyK⟩).1
  have hmaps : MapsTo ψ (K ∩ O) e.source := fun z hz => ((Set.ext_iff.1 hOe z).2 ⟨hz.2, hz.1⟩).1
  have hφ : ContDiffOn ℝ 1 (e ∘ ψ) (K ∩ O) :=
    (ContMDiffOn.comp (t := (chartAt H (g y)).source) contMDiffOn_extChartAt
      (hψ.mono inter_subset_left) fun z hz => by
        rw [← extChartAt_source I]
        exact hmaps hz).contDiffOn
  have hud : UniqueDiffOn ℝ (K ∩ O) := (uniqueDiffOn_faceCone (T.nonempty_of_mem t ht)).inter hO
  let L : (Fin T.numVertices → ℝ) → (Fin T.numVertices → ℝ) →L[ℝ] E := fun z =>
    mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I ψ K z
  have hL : ∀ z ∈ K, HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ψ K z (L z) := fun z hz =>
    ((hψ z hz).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hLg : ∀ z ∈ closedFace t,
      HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace t) z (L z) := fun z hz =>
    (hL z (closedFace_subset_faceCone hz)).congr_mono (fun w hw => (hψg w hw).symm)
      (hψg z hz).symm closedFace_subset_faceCone
  let G := fderivWithin ℝ (e ∘ ψ) (K ∩ O)
  have hG : ∀ z ∈ K ∩ O, G z = (tangentCoordChange I (ψ z) (g y) (ψ z)).comp (L z) := fun z hz => by
    have h2 : ψ z ∈ (chartAt H (g y)).source := by
      rw [← extChartAt_source I]
      exact hmaps hz
    have h1 := hasMFDerivAt_extChartAt (I := I) h2
    rw [mfderiv_chartAt_eq_tangentCoordChange h2] at h1
    have h3 : HasFDerivWithinAt (e ∘ ψ) ((tangentCoordChange I (ψ z) (g y) (ψ z)).comp (L z))
        (K ∩ O) z := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (h1.comp_hasMFDerivWithinAt z ((hL z hz.1).mono inter_subset_left))
    exact h3.fderivWithin (hud z hz)
  have hyKO : y ∈ K ∩ O := ⟨hyK, hyO⟩
  have hGy : G y = L y := by
    rw [hG _ hyKO, hψg _ hyt]
    exact ContinuousLinearMap.ext fun w => tangentCoordChange_self (mem_extChartAt_source _)
  have hnhds : 𝓝[closedFace t] y ≤ 𝓝[K ∩ O] y := by
    rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hO.mem_nhds hyO))]
    exact nhdsWithin_mono _ closedFace_subset_faceCone
  refine ⟨g, L y, hg, hLg _ hyt, fun w hw => hinj y hyt (L y) (hLg _ hyt) w hw.1 hw.2, ?_, ?_⟩
  · have h1 := (hφ.differentiableOn one_ne_zero _ hyKO).hasFDerivWithinAt.isLittleO
    refine (h1.mono hnhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [← hGy, Function.comp_apply, Function.comp_apply, hψg z hz, hψg _ hyt]
  · have hF : (fun z => barycentreField z - A (z - y)) =o[𝓝 y]
        fun z => z - y := by
      simpa [barycentreField_eq_zero hy] using hA.isLittleO
    have h1 : (fun z => (G z - G y) (barycentreField z)) =o[𝓝[K ∩ O] y]
        fun z => z - y := by
      have hlim : (fun z => ‖G z - G y‖) =o[𝓝[K ∩ O] y]
          fun _ => (1 : ℝ) := by
        refine (isLittleO_one_iff ℝ).2 ?_
        have h0 : Tendsto (fun z => ‖G z - G y‖) (𝓝[K ∩ O] y) (𝓝 ‖G y - G y‖) :=
          (((hφ.continuousOn_fderivWithin hud le_rfl) _ hyKO).sub
            (continuousWithinAt_const (b := G y))).norm.tendsto
        rwa [sub_self, norm_zero] at h0
      have hO : barycentreField =O[𝓝[K ∩ O] y] fun z => z - y := by
        simpa [barycentreField_eq_zero hy] using hA.isBigO_sub.mono nhdsWithin_le_nhds
      refine (IsBigO.of_norm_le fun z => ?_).trans_isLittleO
        ((hlim.mul_isBigO hO.norm_norm).congr_right (g₂ := fun z => ‖z - y‖) (by simp)
          |>.of_norm_right)
      exact (G z - G y).le_opNorm _
    have h2 : (fun z => G y (barycentreField z - A (z - y)))
        =o[𝓝[K ∩ O] y] fun z => z - y :=
      ((G y).isBigO_comp _ _).trans_isLittleO (hF.mono nhdsWithin_le_nhds)
    refine ((h1.add h2).mono hnhds).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hnhds self_mem_nhdsWithin] with z hz hz'
    have h3 : v (g z) = L z (barycentreField z) := by
      have h4 := hv t ht g hg ⟨z, closedFace_subset_realization _ ht hz⟩ hz (mem_univ _) (L z)
        (hLg z hz)
      rwa [← hg ⟨z, closedFace_subset_realization _ ht hz⟩ hz] at h4
    rw [h3, ← hGy]
    have h5 : G z (barycentreField z) = tangentCoordChange I (g z) (g y) (g z)
        (L z (barycentreField z)) := by
      rw [hG z hz', hψg z hz]
      rfl
    rw [← h5]
    simp only [sub_apply, map_sub]
    abel

/-- A continuous family of injective linear maps is bounded below. -/
theorem exists_forall_mul_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (P : Submodule ℝ V) {B B' : V →L[ℝ] E}
    (h : ∀ w ∈ P, ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • B w + a • B' w = 0 → w = 0) :
    ∃ c > 0, ∀ w ∈ P, ∀ a ∈ Icc (0 : ℝ) 1, c * ‖w‖ ≤ ‖(1 - a) • B w + a • B' w‖ := by
  have hK : IsCompact ((Metric.sphere (0 : V) 1 ∩ P) ×ˢ Icc (0 : ℝ) 1) :=
    ((isCompact_sphere _ _).inter_right P.closed_of_finiteDimensional).prod isCompact_Icc
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ z ∈ (Metric.sphere (0 : V) 1 ∩ P) ×ˢ Icc (0 : ℝ) 1,
      c ≤ ‖(1 - z.2) • B z.1 + z.2 • B' z.1‖ := by
    rcases eq_empty_or_nonempty ((Metric.sphere (0 : V) 1 ∩ P) ×ˢ Icc (0 : ℝ) 1) with h0 | h0
    · exact ⟨1, one_pos, fun z hz => (h0.le hz).elim⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h0
        (f := fun z : V × ℝ => ‖(1 - z.2) • B z.1 + z.2 • B' z.1‖) (by fun_prop)
      refine ⟨_, norm_pos_iff.2 fun h1 => ?_, fun w hw => hmin hw⟩
      have h2 := h z.1 hz.1.2 z.2 hz.2 h1
      have h3 := mem_sphere_zero_iff_norm.1 hz.1.1
      rw [h2, norm_zero] at h3
      exact zero_ne_one h3
  refine ⟨c, hc, fun w hw a ha => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hn := norm_pos_iff.2 hw0
  have h1 := hcK (‖w‖⁻¹ • w, a) ⟨⟨by simp [norm_smul, hn.ne'], P.smul_mem _ hw⟩, ha⟩
  have h2 : (1 - a) • B (‖w‖⁻¹ • w) + a • B' (‖w‖⁻¹ • w) = ‖w‖⁻¹ • ((1 - a) • B w + a • B' w) := by
    rw [map_smul, map_smul]
    module
  rw [h2, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at h1
  exact h1

/-- **The singular field near a barycentre.** -/
theorem IsOfClass.exists_submodule_barycentre (hT : T.IsOfClass I 1)
    {v : ∀ x : M, TangentSpace I x} (hv : T.IsCanonicalFieldOn I v univ)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {b : M} (hb : T.IsBarycentre s b) :
    ∃ S : Submodule ℝ E, Module.finrank ℝ S + 1 = s.card ∧
      (∀ ℓ : E →L[ℝ] ℝ, (∀ z ∈ range I, ℓ (extChartAt I b b) ≤ ℓ z) → ∀ h ∈ S, ℓ h = 0) ∧
      ∀ J : E →L[ℝ] E, (∀ h ∈ S, J h = -h) → (∀ h, J h - h ∈ S) →
        ∀ᶠ x in 𝓝 b, x ≠ b → ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • tangentCoordChange I x b x (v x) +
          a • J (extChartAt I b x - extChartAt I b b) ≠ 0 := by
  obtain ⟨⟨y, hyr⟩, hy, rfl⟩ := hb
  have hsn := T.nonempty_of_mem s hs
  replace hy : ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := hy
  have hys : y ∈ closedFace s := by
    obtain ⟨t, -, hyt⟩ := mem_iUnion₂.1 hyr
    exact ⟨hyt.1, fun i hi => by rw [hy i, if_neg hi]⟩
  obtain ⟨A, hA, hA'⟩ := hasFDerivAt_barycentreField y
  obtain ⟨g, D, hg, hD, hDinj, -, -⟩ := hT.exists_isLittleO hv hs hy hys hA
  have hgy : g y = T.toHomeomorph ⟨y, hyr⟩ := hg ⟨y, hyr⟩ hys
  rw [← hgy]
  refine ⟨(faceDirection s).map D.toLinearMap, ?_, ?_, fun J hJ hJ' => ?_⟩
  · rw [← finrank_faceDirection_add_one hsn, ← LinearMap.range_domRestrict,
      LinearMap.finrank_range_of_inj]
    exact (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext (hDinj w w.2 hw)
  · rintro ℓ hℓ _ ⟨w, hw, rfl⟩
    refine apply_eq_zero_of_mem_faceDirection hys (fun i hi => ?_) hD hℓ hw
    have : (0 : ℝ) < s.card := by exact_mod_cast hsn.card_pos
    simpa [hy i, hi] using this
  -- the closed simplices through the barycentre
  have hcov : (⋃ t : T.complex.faces, T.simplex t) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
    exact ⟨⟨t, ht⟩, _, hx, T.toHomeomorph.apply_symm_apply x⟩
  rw [← nhdsWithin_univ, ← hcov, nhdsWithin_iUnion]
  refine eventually_iSup.2 ?_
  rintro ⟨t, ht⟩
  by_cases hyt : y ∈ closedFace t
  swap
  · have h1 : g y ∉ T.simplex t := by
      rintro ⟨z, hz, hzy⟩
      rw [hgy] at hzy
      obtain rfl := T.toHomeomorph.injective hzy
      exact hyt hz
    have h2 : IsClosed (T.simplex t) :=
      T.toHomeomorph.isClosedMap _ ((isClosed_closedFace _).preimage continuous_subtype_val)
    rw [(notMem_closure_iff_nhdsWithin_eq_bot).1 (by rwa [h2.closure_eq])]
    exact eventually_bot
  have hst : s ⊆ t := fun i hi => mem_of_mem_closedFace_of_ne_zero hyt (by
    have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hsn.card_pos.ne'
    simpa [hy i, hi] using this)
  obtain ⟨g', D', hg', hD', hDinj', hDo', hvo'⟩ := hT.exists_isLittleO hv ht hy hyt hA
  have hgg' : g' y = g y := (hg' ⟨y, hyr⟩ hyt).trans hgy.symm
  rw [hgg'] at hDo' hvo'
  have hDD' : ∀ w ∈ faceDirection s, D' w = D w := fun w hw => by
    have h1 : ∀ z ∈ closedFace s, g z = g' z := fun z hz =>
      (hg ⟨z, closedFace_subset_realization _ hs hz⟩ hz).trans
        (hg' ⟨z, closedFace_subset_realization _ hs hz⟩ (closedFace_mono hst hz)).symm
    exact mfderivWithin_eq_on_directions hys hw.1 hw.2
      (hD'.congr_mono h1 (h1 y hys) (closedFace_mono hst)) hD
  obtain ⟨c, hc, hcb⟩ := exists_forall_mul_norm_le (faceDirection t) (B := D'.comp A)
    (B' := J.comp D') fun w hw a ha h0 => eq_zero_of_segment_eq_zero hst hsn hy hA' hDinj'
      (fun h hh => by rw [hDD' h hh]; exact hJ _ ⟨h, hh, rfl⟩)
      (fun h => by
        obtain ⟨h', hh', h1⟩ := hJ' (D' h)
        exact ⟨h', hh', h1.symm.trans (hDD' h' hh').symm⟩) hw ha h0
  -- the remainders
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ε * (1 + ‖J‖) < c :=
    ⟨c / (2 * (1 + ‖J‖)), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg J]⟩
  have hface : ∀ᶠ z in 𝓝[closedFace t] y, z ≠ y → ∀ a ∈ Icc (0 : ℝ) 1,
      (1 - a) • tangentCoordChange I (g' z) (g y) (g' z) (v (g' z)) +
        a • J (extChartAt I (g y) (g' z) - extChartAt I (g y) (g y)) ≠ 0 := by
    filter_upwards [hDo'.bound hε, hvo'.bound hε, self_mem_nhdsWithin] with z h1 h2 hz hzy a ha h0
    have hw : z - y ∈ faceDirection t := ⟨fun i hi => by simp [hz.2 i hi, hyt.2 i hi], by
      simp [Finset.sum_sub_distrib, hz.1.2, hyt.1.2]⟩
    have h3 := hcb _ hw a ha
    have h4 : (1 - a) • D' (A (z - y)) + a • J (D' (z - y)) =
        a • J (D' (z - y) - (extChartAt I (g y) (g' z) - extChartAt I (g y) (g y))) -
          (1 - a) • (tangentCoordChange I (g' z) (g y) (g' z) (v (g' z)) - D' (A (z - y))) := by
      rw [← sub_eq_zero, ← h0, map_sub J (D' (z - y))]
      module
    have h5 := norm_sub_le
      (a • J (D' (z - y) - (extChartAt I (g y) (g' z) - extChartAt I (g y) (g y))))
      ((1 - a) • (tangentCoordChange I (g' z) (g y) (g' z) (v (g' z)) - D' (A (z - y))))
    have h6 := J.le_opNorm (D' (z - y) - (extChartAt I (g y) (g' z) - extChartAt I (g y) (g y)))
    rw [norm_sub_rev] at h1
    have h7 := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    rw [← h4, norm_smul, norm_smul, Real.norm_of_nonneg ha.1,
      Real.norm_of_nonneg (sub_nonneg.2 ha.2)] at h5
    have h8 := (h3.trans h5)
    have h9 := mul_le_mul_of_nonneg_left h1 (norm_nonneg J)
    have h10 := mul_le_mul_of_nonneg_left (h6.trans h9) ha.1
    have h11 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 ha.2)
    have h12 : 0 ≤ ε * ‖z - y‖ := by positivity
    have h13 : 0 ≤ ‖J‖ * (ε * ‖z - y‖) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hεc h7, mul_le_mul_of_nonneg_right ha.2 h13,
      mul_nonneg ha.1 h12]
  have htend : Tendsto (fun x => (T.toHomeomorph.symm x : Fin T.numVertices → ℝ))
      (𝓝[T.simplex t] g y) (𝓝[closedFace t] y) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_subtype_val.comp T.toHomeomorph.symm.continuous).tendsto (g y)
      simp only [Function.comp_apply, hgy, T.toHomeomorph.symm_apply_apply] at h
      rw [hgy]
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨z, hz, rfl⟩ := hx
      rwa [T.toHomeomorph.symm_apply_apply]
  filter_upwards [htend.eventually hface, self_mem_nhdsWithin] with x hx hxt hxy
  obtain ⟨z, hz, rfl⟩ := hxt
  rw [T.toHomeomorph.symm_apply_apply, hg' z hz] at hx
  exact hx fun h => hxy (by rw [hgy]; exact congrArg _ (Subtype.ext h))

end TriangulationB
