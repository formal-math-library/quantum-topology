/-
Perturbing a vector field which is tangent to the boundary to a field which points outwards.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Smoothing

/-!
# Perturbations of a field tangent to the boundary

A continuous vector field on a compact manifold with boundary has finitely many zeros, near which it
is nowhere opposite to a linear field, and adding outward vectors makes it outward along the
boundary.  The field is replaced by the linear fields near the zeros, and a small multiple of an
outward field is added.  The resulting field points outwards and has one nondegenerate zero near
every zero of the given field.

## Main definitions

* `VectorFieldTrace.chartField`: a vector function of a chart as a field on the manifold.

## Main results

* `VectorFieldTrace.exists_isTraceable_perturbation`: the perturbed fields.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- The vector function `f` of the preferred chart at `c`, as a vector field on the chart. -/
def chartField (c : M) (f : E → E) (x : M) : TangentSpace I x :=
  constField I c (f (extChartAt I c x)) x

theorem tangentCoordChange_chartField {c x : M} {f : E → E} (hx : x ∈ (extChartAt I c).source) :
    tangentCoordChange I x c x (chartField I c f x) = f (extChartAt I c x) :=
  (fieldIn_extChartAt (w := constField I c (f (extChartAt I c x))) hx).symm.trans
    (fieldIn_constField hx)

/-- A point of a chart which is sent to the interior of the model is an interior point. -/
theorem isInteriorPoint_of_mem_interior_range {c x : M} (hx : x ∈ (extChartAt I c).source)
    (h : extChartAt I c x ∈ interior (range I)) : I.IsInteriorPoint x := by
  rw [isInteriorPoint_iff_extChartAt I hx, mem_interior_iff_mem_nhds]
  have h1 := extChartAt_target_mem_nhdsWithin' (I := I) hx
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 h)] at h1

omit [IsManifold I 1 M] [ChartedSpace H M] [TopologicalSpace M] in
/-- The interior of a half-space. -/
theorem mem_interior_range {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y}) {y : E} (hy : 0 < ℓ y) :
    y ∈ interior (range I) :=
  interior_maximal (s := range I) (t := {y | 0 < ℓ y}) (fun z hz => by
    rw [hI]
    exact (show 0 < ℓ z from hz).le) (isOpen_lt continuous_const ℓ.continuous) hy

/-- For a model which is a half-space, the charts send the boundary to the hyperplane. -/
theorem apply_extChartAt_eq_zero {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y}) {c x : M}
    (hx : x ∈ (extChartAt I c).source) (hb : x ∈ I.boundary M) : ℓ (extChartAt I c x) = 0 := by
  have h1 : 0 ≤ ℓ (extChartAt I c x) := hI.le ⟨_, rfl⟩
  exact h1.antisymm' (not_lt.1 fun h2 => (I.isBoundaryPoint_iff_not_isInteriorPoint x).1 hb
    (isInteriorPoint_of_mem_interior_range hx (mem_interior_range hI h2)))

/-- The index of a vector function of a chart at a zero. -/
theorem index_chartField {c x : M} {f : E → E} {f' : E →L[ℝ] E} (hx : x ∈ (extChartAt I c).source)
    (hi : I.IsInteriorPoint x) (h0 : f (extChartAt I c x) = 0)
    (hf : HasFDerivAt f f' (extChartAt I c x)) :
    index I (chartField I c f) x = SignType.sign f'.det := by
  have h1 : fieldIn I c (chartField I c f) =ᶠ[𝓝 (extChartAt I c x)] f := by
    filter_upwards [mem_interior_iff_mem_nhds.1 ((isInteriorPoint_iff_extChartAt I hx).1 hi)]
      with y hy
    rw [fieldIn, tangentCoordChange_chartField ((extChartAt I c).map_target hy),
      (extChartAt I c).right_inv hy]
  have h2 := hf.congr_of_eventuallyEq h1
  rw [index_eq_sign hx hi ((fieldIn_eq_zero_iff hx).1 (h1.self_of_nhds.trans h0))
    h2.differentiableAt, h2.fderiv]

variable [IsManifold I ∞ M]

/-- A smooth vector function of a chart is a smooth field there. -/
theorem contMDiffOn_chartField {c : M} {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContMDiffOn I I.tangent ∞ (fun x => (⟨x, chartField I c f x⟩ : TangentBundle I M))
      (extChartAt I c).source := by
  have hs : (extChartAt I c).source = (trivializationAt E (TangentSpace I) c).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source I]
  rw [hs]
  refine (trivializationAt E (TangentSpace I) c).contMDiffOn_section_baseSet_iff.2 ?_
  have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x => f (extChartAt I c x))
      (trivializationAt E (TangentSpace I) c).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hf.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  exact h1.congr fun x hx => tangentCoordChange_chartField (hs ▸ hx)

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **Perturbations of a field tangent to the boundary.** -/
theorem exists_isTraceable_perturbation {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y})
    {v w₀ : ∀ x : M, TangentSpace I x}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M))
    (hw₀ : Continuous fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hout : ∀ η : ℝ, 0 < η → ∀ x ∈ I.boundary M, IsOutward I x (v x + η • w₀ x))
    {Z : Finset M} (hZ : ∀ x, v x = 0 → x ∈ Z) {J : M → E →L[ℝ] E}
    (hJ : ∀ b ∈ Z, ∀ᶠ x in 𝓝 b, x ≠ b → ∀ a ∈ Icc (0 : ℝ) 1,
      (1 - a) • tangentCoordChange I x b x (v x) +
        a • J b (extChartAt I b x - extChartAt I b b) ≠ 0)
    (hJdet : ∀ b ∈ Z, (J b).det ≠ 0)
    (hJb : ∀ b ∈ Z, b ∈ I.boundary M → ∀ h, ℓ (J b h) = ℓ h)
    {O : M → Set M} (hO : ∀ b ∈ Z, O b ∈ 𝓝 b) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (w : ∀ x : M, TangentSpace I x) (p : M → M), IsTraceable I w ∧
      (∀ x, (∀ b ∈ Z, x ∉ O b) → w x = v x + η • w₀ x) ∧
      (∀ b ∈ Z, p b ∈ O b ∧ index I w (p b) = SignType.sign (J b).det) ∧
      (∀ x, w x = 0 → ∃ b ∈ Z, x = p b) ∧
      ∃ q ∈ carriedChains (⋃ b ∈ Z, O b) 1, ((intChains M).d 1 0).hom q =
        zeroChain I w - ∑ b ∈ Z, (SignType.sign (J b).det : ℤ) • pointChain b := by
  classical
  have hint : ∀ y, 0 < ℓ y → y ∈ interior (range I) := fun y => mem_interior_range hI
  have hbd : ∀ {c x : M}, x ∈ (extChartAt I c).source → x ∈ I.boundary M →
      ℓ (extChartAt I c x) = 0 := apply_extChartAt_eq_zero hI
  obtain ⟨ν, hν⟩ : ∃ ν : E, ℓ = 0 ∨ ℓ ν < 0 := by
    by_cases h : ℓ = 0
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨x, hx⟩ := not_forall.1 fun h1 => h (ContinuousLinearMap.ext h1)
      refine ⟨-ℓ x • x, Or.inr ?_⟩
      have : 0 < ℓ x * ℓ x := mul_self_pos.2 hx
      simpa using this
  -- disjoint neighbourhoods of the zeros
  obtain ⟨U, hU, hUd⟩ := Z.finite_toSet.t2_separation
  have hV : ∀ b, ∃ V : Set M, b ∈ Z → IsOpen V ∧ b ∈ V ∧ V ⊆ U b ∧ V ⊆ O b ∧
      V ⊆ (extChartAt I b).source ∧ (b ∉ I.boundary M → V ⊆ (I.boundary M)ᶜ) ∧
      ∀ x ∈ V, x ≠ b → ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • tangentCoordChange I x b x (v x) +
        a • J b (extChartAt I b x - extChartAt I b b) ≠ 0 := fun b => by
    by_cases hb : b ∈ Z
    swap
    · exact ⟨∅, fun h => (hb h).elim⟩
    have h1 : {x | b ∉ I.boundary M → x ∉ I.boundary M} ∈ 𝓝 b := by
      by_cases hbb : b ∈ I.boundary M
      · exact univ_mem' fun x h => (h hbb).elim
      · filter_upwards [(I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl.mem_nhds hbb]
          with x hx _ using hx
    obtain ⟨V, hV1, hV2, hV3⟩ := mem_nhds_iff.1 (inter_mem (inter_mem ((hU b).2.mem_nhds (hU b).1)
      (hO b hb)) (inter_mem (inter_mem (extChartAt_source_mem_nhds (I := I) b) h1)
        (hJ b hb)))
    exact ⟨V, fun _ => ⟨hV2, hV3, fun x hx => (hV1 hx).1.1, fun x hx => (hV1 hx).1.2,
      fun x hx => (hV1 hx).2.1.1, fun hbb x hx => (hV1 hx).2.1.2 hbb, fun x hx => (hV1 hx).2.2⟩⟩
  choose V hV using hV
  have hχ : ∀ b, ∃ χ : M → ℝ, b ∈ Z → Continuous χ ∧ (∀ᶠ x in 𝓝 b, χ x = 1) ∧
      tsupport χ ⊆ V b ∧ ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun b => by
    by_cases hb : b ∈ Z
    swap
    · exact ⟨0, fun h => (hb h).elim⟩
    obtain ⟨hVo, hbV, -⟩ := hV b hb
    obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
      hVo.isClosed_compl (isClosed_singleton (x := b))
      (disjoint_left.2 fun y hy hy' => hy (hy' ▸ hbV))
    refine ⟨χ, fun _ => ⟨χ.contMDiff.continuous, by simpa using hχ1, fun x hx => ?_, hχI⟩⟩
    by_contra hxV
    have h1 := hχ0.filter_mono (nhds_le_nhdsSet hxV)
    exact notMem_tsupport_iff_eventuallyEq.2 h1 hx
  choose χ hχ using hχ
  have hN : ∀ b, ∃ N : Set M, b ∈ Z → IsOpen N ∧ b ∈ N ∧ PathConnectedSpace N ∧ N ⊆ V b ∧
      ∀ x ∈ N, χ b x = 1 := fun b => by
    by_cases hb : b ∈ Z
    swap
    · exact ⟨∅, fun h => (hb h).elim⟩
    obtain ⟨N, h1, h2, h3, h4⟩ := exists_isOpen_contractibleSpace (I := I)
      (inter_mem ((hV b hb).1.mem_nhds (hV b hb).2.1) (hχ b hb).2.1)
    exact ⟨N, fun _ => ⟨h1, h2, inferInstance, fun x hx => (h3 hx).1, fun x hx => (h3 hx).2⟩⟩
  choose N hN using hN
  have hk : ∀ b, ∃ k : E, b ∈ Z → J b k = ν ∧ Function.Injective (J b) := fun b => by
    by_cases hb : b ∈ Z
    swap
    · exact ⟨0, fun h => (hb h).elim⟩
    let e := (J b).toContinuousLinearEquivOfDetNeZero (hJdet b hb)
    exact ⟨e.symm ν, fun _ => ⟨e.apply_symm_apply ν, e.injective⟩⟩
  choose k hk using hk
  have hχ0 : ∀ b ∈ Z, ∀ x ∉ V b, χ b x = 0 := fun b hb x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hχ b hb).2.2.1 h)
  have hVd : ∀ b ∈ Z, ∀ b' ∈ Z, ∀ x ∈ V b, b' ≠ b → x ∉ V b' := fun b hb b' hb' x hx hne hx' =>
    disjoint_left.1 (hUd hb hb' hne.symm) ((hV b hb).2.2.1 hx) ((hV b' hb').2.2.1 hx')
  -- the fields
  let V₀ : ∀ x : M, TangentSpace I x := fun x => (1 - ∑ b ∈ Z, χ b x) • v x +
    (1 : ℝ) • ∑ b ∈ Z, χ b x • chartField I b (fun z => J b (z - extChartAt I b b)) x
  let V₁ : ∀ x : M, TangentSpace I x := fun x => (1 - ∑ b ∈ Z, χ b x) • w₀ x +
    (1 : ℝ) • ∑ b ∈ Z, χ b x • chartField I b (fun _ => ν) x
  let w : ℝ → ∀ x : M, TangentSpace I x := fun η x => (1 : ℝ) • V₀ x + η • V₁ x
  have hcut : ∀ b ∈ Z, ∀ f : E → E, ContDiff ℝ ∞ f →
      Continuous fun x => (⟨x, χ b x • chartField I b f x⟩ : TangentBundle I M) := by
    intro b hb f hf
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (χ b)
    · exact (Manifold.continuousOn_tangent_smul (p := id) (contMDiffOn_chartField hf).continuousOn
        (hχ b hb).1.continuousOn).continuousAt ((isOpen_extChartAt_source b).mem_nhds
          ((hV b hb).2.2.2.2.1 ((hχ b hb).2.2.1 hx)))
    · refine (Manifold.continuous_tangent_zero (p := id) continuous_id).continuousAt.congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  have hV₀ : Continuous fun x => (⟨x, V₀ x⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := id) hv
      (Manifold.continuous_tangent_finset_sum Z continuous_id fun b hb => hcut b hb _ (by fun_prop))
      (continuous_const.sub (continuous_finsetSum _ fun b hb => (hχ b hb).1)) continuous_const
  have hV₁ : Continuous fun x => (⟨x, V₁ x⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := id) hw₀
      (Manifold.continuous_tangent_finset_sum Z continuous_id fun b hb => hcut b hb _ (by fun_prop))
      (continuous_const.sub (continuous_finsetSum _ fun b hb => (hχ b hb).1)) continuous_const
  have hw : Continuous fun z : ℝ × M => (⟨z.2, w z.1 z.2⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := Prod.snd) (hV₀.comp continuous_snd)
      (hV₁.comp continuous_snd) continuous_const continuous_fst
  have hw_in : ∀ b ∈ Z, ∀ x ∈ V b, ∀ η, w η x = (1 - χ b x) • (v x + η • w₀ x) +
      χ b x • chartField I b (fun z => J b (z - extChartAt I b b) + η • ν) x := by
    intro b hb x hx η
    have h1 : ∀ b' ∈ Z, b' ≠ b → χ b' x = 0 := fun b' hb' hne =>
      hχ0 b' hb' x (hVd b hb b' hb' x hx hne)
    have h2 : ∀ f : M → E → E, ∑ b' ∈ Z, χ b' x • chartField I b' (f b') x =
        χ b x • chartField I b (f b) x := fun f =>
      Finset.sum_eq_single_of_mem b hb fun b' hb' hne => by rw [h1 b' hb' hne, zero_smul]
    have h3 : chartField I b (fun z => J b (z - extChartAt I b b) + η • ν) x =
        chartField I b (fun z => J b (z - extChartAt I b b)) x +
          η • chartField I b (fun _ => ν) x :=
      (map_add (tangentCoordChange I b x x) _ _).trans (congrArg _ (map_smul _ _ _))
    simp only [w, V₀, V₁]
    rw [h2 fun b z => J b (z - extChartAt I b b), h2 fun _ _ => ν,
      Finset.sum_eq_single_of_mem b hb h1, h3]
    module
  have hw_out : ∀ x, (∀ b ∈ Z, x ∉ V b) → ∀ η, w η x = v x + η • w₀ x := by
    intro x hx η
    have h2 : ∀ f : M → E → E, ∑ b ∈ Z, χ b x • chartField I b (f b) x = 0 := fun f =>
      Finset.sum_eq_zero fun b hb => by rw [hχ0 b hb x (hx b hb), zero_smul]
    simp only [w, V₀, V₁]
    rw [h2 fun b z => J b (z - extChartAt I b b), h2 fun _ _ => ν,
      Finset.sum_eq_zero fun b hb => hχ0 b hb x (hx b hb)]
    module
  have hne : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ (⋃ b ∈ Z, N b)ᶜ, w η x ≠ 0 := by
    have h1 : IsCompact (⋃ b ∈ Z, N b)ᶜ :=
      (isOpen_biUnion fun b hb => (hN b hb).1).isClosed_compl.isCompact
    refine h1.eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : IsOpen {z : ℝ × M | w z.1 z.2 ≠ 0} :=
      Manifold.isOpen_setOf_tangent_ne_zero (p := Prod.snd) hw
    refine h2.mem_nhds (show w 0 x ≠ 0 from fun h0 => ?_)
    have hxZ : x ∉ Z := fun h => hx (mem_biUnion h (hN x h).2.1)
    by_cases hxV : ∃ b ∈ Z, x ∈ V b
    · obtain ⟨b, hb, hxb⟩ := hxV
      obtain ⟨-, -, -, -, h3, -, h4⟩ := hV b hb
      rw [hw_in b hb x hxb] at h0
      refine h4 x hxb (fun h => hxZ (h ▸ hb)) (χ b x) ((hχ b hb).2.2.2 x) ?_
      have h5 := tangentCoordChange_chartField
        (f := fun z => J b (z - extChartAt I b b) + (0 : ℝ) • ν) (h3 hxb)
      simp only [zero_smul, add_zero] at h0 h5
      rw [← h5]
      exact ((map_add (tangentCoordChange I x b x) _ _).trans
        (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm.trans
          ((congrArg (tangentCoordChange I x b x) h0).trans (map_zero _))
    · push Not at hxV
      rw [hw_out x hxV, zero_smul, add_zero] at h0
      exact hxZ (hZ x h0)
  have hp : ∀ b ∈ Z, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      extChartAt I b b - η • k b ∈ interior (range I) ∩ (extChartAt I b).target ∧
        (extChartAt I b).symm (extChartAt I b b - η • k b) ∈ N b := by
    intro b hb
    have hc : Continuous fun η : ℝ => extChartAt I b b - η • k b := by fun_prop
    have ht : Tendsto (fun η : ℝ => extChartAt I b b - η • k b) (𝓝[>] 0)
        (𝓝 (extChartAt I b b)) := by
      have := hc.tendsto 0
      rw [zero_smul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), extChartAt I b b - η • k b ∈ interior (range I) := by
      by_cases hbb : b ∈ I.boundary M
      · have h2 : ℓ (extChartAt I b b) = 0 := hbd (mem_extChartAt_source b) hbb
        have h3 : ℓ (k b) < 0 := by
          rw [← hJb b hb hbb, (hk b hb).1]
          refine hν.resolve_left fun h0 => hbb.2 ?_
          rw [hI]
          simp [h0]
        filter_upwards [self_mem_nhdsWithin] with η hη
        refine hint _ ?_
        rw [map_sub, map_smul, h2, zero_sub, smul_eq_mul, neg_pos]
        exact mul_neg_of_pos_of_neg hη h3
      · have h2 : I.IsInteriorPoint b :=
          not_not.1 fun h => hbb ((I.isBoundaryPoint_iff_not_isInteriorPoint b).2 h)
        exact ht.eventually (isOpen_interior.mem_nhds h2)
    have h2 := tendsto_nhdsWithin_iff.2 ⟨ht, h1.mono fun η hη => interior_subset hη⟩
    have h3 : (extChartAt I b).symm ⁻¹' N b ∈ 𝓝 (extChartAt I b b) :=
      (continuousAt_extChartAt_symm b).preimage_mem_nhds (by
        rw [extChartAt_to_inv]
        exact (hN b hb).1.mem_nhds (hN b hb).2.1)
    filter_upwards [h1, h2.eventually (extChartAt_target_mem_nhdsWithin b), ht.eventually h3]
      with η h4 h5 h6 using ⟨⟨h4, h5⟩, h6⟩
  filter_upwards [hne.filter_mono nhdsWithin_le_nhds, (Filter.eventually_all_finset Z).2 hp,
    self_mem_nhdsWithin] with η h1 h2 hη
  let p : M → M := fun b => (extChartAt I b).symm (extChartAt I b b - η • k b)
  have hpN : ∀ b ∈ Z, p b ∈ N b := fun b hb => (h2 b hb).2
  have hep : ∀ b ∈ Z, extChartAt I b (p b) = extChartAt I b b - η • k b := fun b hb =>
    (extChartAt I b).right_inv (h2 b hb).1.2
  have hNs : ∀ b ∈ Z, N b ⊆ (extChartAt I b).source := fun b hb =>
    (hN b hb).2.2.2.1.trans (hV b hb).2.2.2.2.1
  have hpi : ∀ b ∈ Z, I.IsInteriorPoint (p b) := fun b hb =>
    isInteriorPoint_of_mem_interior_range (hNs b hb (hpN b hb)) (by
      rw [hep b hb]
      exact (h2 b hb).1.1)
  let f : M → E → E := fun b z => J b (z - extChartAt I b b) + η • ν
  have hwf : ∀ b ∈ Z, ∀ x ∈ N b, w η x = chartField I b (f b) x := fun b hb x hx => by
    rw [hw_in b hb x ((hN b hb).2.2.2.1 hx), (hN b hb).2.2.2.2 x hx, sub_self, zero_smul, zero_add,
      one_smul]
  have hwf' : ∀ b ∈ Z, ∀ x ∈ N b, ∀ᶠ z in 𝓝 x, w η z = chartField I b (f b) z := fun b hb x hx => by
    filter_upwards [(hN b hb).1.mem_nhds hx] with z hz using hwf b hb z hz
  have hf0 : ∀ b ∈ Z, f b (extChartAt I b (p b)) = 0 := fun b hb => by
    simp only [f]
    rw [hep b hb, sub_sub_cancel_left, map_neg, map_smul, (hk b hb).1, neg_add_cancel]
  -- the zeros and their indices
  have hzero : ∀ x, w η x = 0 → ∃ b ∈ Z, x = p b := fun x hx => by
    have h3 : x ∈ ⋃ b ∈ Z, N b := not_not.1 fun h => h1 x h hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 h3
    refine ⟨b, hb, (extChartAt I b).injOn (hNs b hb hxb) (hNs b hb (hpN b hb)) ?_⟩
    have h4 : f b (extChartAt I b x) = 0 := by
      rw [← tangentCoordChange_chartField (f := f b) (hNs b hb hxb), ← hwf b hb x hxb, hx]
      exact map_zero (tangentCoordChange I x b x)
    exact sub_left_injective ((hk b hb).2 (add_right_cancel (h4.trans (hf0 b hb).symm)))
  have hindex : ∀ b ∈ Z, index I (w η) (p b) = SignType.sign (J b).det := fun b hb => by
    rw [index_congr (hwf' b hb _ (hpN b hb))]
    refine index_chartField (hNs b hb (hpN b hb)) (hpi b hb) (hf0 b hb) ?_
    exact ((J b).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub_const (extChartAt I b b))).add_const (η • ν)
  have htr : IsTraceable I (w η) := by
    refine ⟨hw.comp (f := fun x => (η, x)) (by fun_prop), fun x hx => ?_, fun x hx => ?_,
      fun x hx => ?_⟩
    · by_cases hxV : ∃ b ∈ Z, x ∈ V b
      · obtain ⟨b, hb, hxb⟩ := hxV
        obtain ⟨-, -, -, -, h3, h4, -⟩ := hV b hb
        have hbb : b ∈ I.boundary M := by
          by_contra h5
          exact h4 h5 hxb hx
        rw [hw_in b hb x hxb]
        refine convex_setOf_isOutward x (hout η hη x hx) ?_ (sub_nonneg.2 ((hχ b hb).2.2.2 x).2)
          ((hχ b hb).2.2.2 x).1 (sub_add_cancel _ _)
        show IsOutward I x _
        rw [isOutward_iff_extChartAt (h3 hxb) hx, tangentCoordChange_chartField (h3 hxb)]
        filter_upwards [self_mem_nhdsWithin] with t ht
        refine hint _ ?_
        have h5 : ℓ ν < 0 := hν.resolve_left fun h0 => hbb.2 (by simp [hI, h0])
        rw [map_sub, map_smul, map_add, hJb b hb hbb, map_sub, hbd (h3 hxb) hx,
          hbd (mem_extChartAt_source b) hbb, map_smul, sub_zero, zero_add, zero_sub, neg_pos]
        exact mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg hη h5)
      · push Not at hxV
        rw [hw_out x hxV]
        exact hout η hη x hx
    · obtain ⟨b, hb, rfl⟩ := hzero x hx
      filter_upwards [(hN b hb).1.mem_nhds (hpN b hb)] with z hz
      refine ((contMDiffOn_chartField (f := f b) (by fun_prop)).contMDiffAt
        ((isOpen_extChartAt_source b).mem_nhds (hNs b hb hz))).congr_of_eventuallyEq ?_
      filter_upwards [hwf' b hb z hz] with y hy
      exact congrArg (TotalSpace.mk y) hy
    · obtain ⟨b, hb, rfl⟩ := hzero x hx
      rw [hindex b hb]
      exact coe_sign_ne_zero (hJdet b hb)
  refine ⟨w η, p, htr, fun x hx => hw_out x (fun b hb h => hx b hb ((hV b hb).2.2.2.1 h)) η,
    fun b hb => ⟨(hV b hb).2.2.2.1 ((hN b hb).2.2.2.1 (hpN b hb)), hindex b hb⟩, hzero, ?_⟩
  -- the chains which join the zeros
  have hγ : ∀ b, ∃ γ : C(stdSimplex ℝ (Fin 2), M), b ∈ Z → range γ ⊆ N b ∧
      γ (stdSimplex.vertex 0) = b ∧ γ (stdSimplex.vertex 1) = p b := fun b => by
    by_cases hb : b ∈ Z
    · have := (hN b hb).2.2.1
      obtain ⟨γ, hγ⟩ := exists_simplex_joining (N b) (hN b hb).2.1 (hpN b hb)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨ContinuousMap.const _ b, fun h => (hb h).elim⟩
  choose γ hγ using hγ
  have hpinj : Set.InjOn p Z := fun b hb b' hb' h => by
    by_contra hne
    refine hVd b hb b' hb' (p b) ((hN b hb).2.2.2.1 (hpN b hb)) (Ne.symm hne) ?_
    rw [h]
    exact (hN b' hb').2.2.2.1 (hpN b' hb')
  have hchain : zeroChain I (w η) = ∑ b ∈ Z, (SignType.sign (J b).det : ℤ) • pointChain (p b) := by
    have h3 : (Function.support fun x => index I (w η) x • pointChain x) ⊆ ↑(Z.image p) :=
      fun x hx => by
        by_cases h0 : w η x = 0
        · obtain ⟨b, hb, rfl⟩ := hzero x h0
          exact Finset.mem_coe.2 (Finset.mem_image_of_mem p hb)
        · exact (hx (by simp only [index_eq_zero h0, zero_smul])).elim
    rw [zeroChain, finsum_eq_sum_of_support_subset _ h3, Finset.sum_image hpinj]
    exact Finset.sum_congr rfl fun b hb => by rw [hindex b hb]
  refine ⟨∑ b ∈ Z, (SignType.sign (J b).det : ℤ) • simplexChain (γ b),
    Submodule.sum_mem _ fun b hb => zsmul_mem (simplexChain_mem_carriedChains
      ((hγ b hb).1.trans ((hN b hb).2.2.2.1.trans ((hV b hb).2.2.2.1.trans
        (subset_biUnion_of_mem (u := O) hb))))) _, ?_⟩
  rw [hchain, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_zsmul, d_simplexChain_one, (hγ b hb).2.1, (hγ b hb).2.2, zsmul_sub]

end VectorFieldTrace
