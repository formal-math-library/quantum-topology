import Canon.Lemmas.FareySet.FareyUnique
import Canon.Lemmas.Surface.IdealRealization.ClosedFaces
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Isotopic ideal triangulations have the same lift

Let `p : E → S` be the quotient map of a free and properly discontinuous action of a group `G`
on a space `E`, and let `cusp c` be a filter on `E` for every point `c` of a cyclically ordered
set `C` on which `G` acts: the neighbourhoods in `E` of the cusp `c`.  A labelling of the pairs
of points of `C` is a *lift through* `p` of an ideal triangulation `T₀` of `S` when it has a map
of corners onto the corners of the faces of `T₀` with the four properties of a lift, and every
corner has a continuous lift of its face which tends to the three cusps of the corner at the
three vertices (`FareySet.HasFaceLifts`).

This file shows that the lift depends only on the isotopy class of the triangulation: if two
ideal triangulations of `S` are isotopic (`Surface.IdealTriangulation.IsIsotopic`), their lifts
through the same `p` with the same cusps give the same indices to the same pairs of cusps.

The isotopy lifts to `E`.  An isotopy of a locally compact, locally connected Hausdorff space is
uniformly proper, so that the lift of a side of a face, pushed by the lifted isotopy, still
tends to the same two cusps.  It is a lift of a side of a face of the second triangulation, run
through by another parameter, hence a translate of a lifted side of the second lift, and the
indices are invariant under the group.

The second triangulation is assumed to have a lift through the same `p` for the same cyclic
order of `C`: this is a condition of orientation, which the mirror image of a triangulation
(`Surface.IdealTriangulation.mirrored`, with the same edges) does not satisfy.

## Main definitions

* `FareySet.HasFaceLifts`: the faces of a lifted triangulation are lifts of the faces of an
  ideal triangulation of `S`, with their vertices at the cusps.
* `FareySet.sideArc`, `FareySet.edgeArc`: a side of the ideal triangle and a side of a face, as
  arcs on the open unit interval.

## Main results

* `FareySet.exists_isCompact_forall_of_isHomeomorph`: an isotopy is uniformly proper.
* `FareySet.tendsto_lift_cusp`: the lift of an isotopy keeps the cusps.
* `FareySet.isClosedEmbedding_edgeArc`: a side of a face is a closed embedding of the open unit
  interval.
* `FareySet.label_eq_map_of_isIsotopic`, `FareySet.label_eq_of_isIsotopic`: isotopic ideal
  triangulations have the same lift.
-/

open Filter Topology unitInterval Set

namespace FareySet

/-! ### Isotopies are uniformly proper -/

section Proper

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [LocallyConnectedSpace X]

/-- Let `F` be a homotopy of a locally compact, locally connected Hausdorff space all of whose
stages are homeomorphisms, and let `K` be compact.  Near any time `t₀`, the points that a stage
sends into `K` stay in one compact set. -/
theorem exists_nhds_isCompact_of_isHomeomorph (F : C(I × X, X))
    (hF : ∀ t, IsHomeomorph fun x => F (t, x)) {K : Set X} (hK : IsCompact K) (t₀ : I) :
    ∃ U ∈ 𝓝 t₀, ∃ K' : Set X, IsCompact K' ∧ ∀ t ∈ U, ∀ x, F (t, x) ∈ K → x ∈ K' := by
  set h₀ : X ≃ₜ X := (hF t₀).homeomorph _ with hh₀
  set Q : Set X := h₀ ⁻¹' K with hQdef
  have hQ : IsCompact Q := h₀.isCompact_preimage.mpr hK
  -- connected open sets with compact closure around the points of `Q`
  have hV : ∀ x : X, ∃ V : Set X, IsOpen V ∧ IsPreconnected V ∧ x ∈ V ∧ IsCompact (closure V) := by
    intro x
    obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
    have hx : x ∈ interior N := mem_interior_iff_mem_nhds.mpr hxN
    exact ⟨connectedComponentIn (interior N) x, isOpen_interior.connectedComponentIn,
      isPreconnected_connectedComponentIn, mem_connectedComponentIn hx,
      hN.closure_of_subset ((connectedComponentIn_subset _ _).trans interior_subset)⟩
  choose V hVo hVc hxV hVcl using hV
  obtain ⟨s, hsQ, hsub⟩ := hQ.elim_nhds_subcover V (fun x _ => (hVo x).mem_nhds (hxV x))
  set W₁ : Set X := ⋃ x ∈ s, V x with hW₁
  have hW₁cl : IsCompact (closure W₁) := by
    rw [hW₁, Finset.closure_biUnion]
    exact s.isCompact_biUnion fun x _ => hVcl x
  obtain ⟨W₂, hW₂o, hW₁W₂, hW₂cl⟩ := exists_isOpen_superset_and_isCompact_closure hW₁cl
  set B : Set X := closure W₂ \ W₂ with hBdef
  have hB : IsCompact B := hW₂cl.diff hW₂o
  have hO : IsOpen (h₀ '' closure W₁)ᶜ := (hW₁cl.image h₀.continuous).isClosed.isOpen_compl
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ B, F (t, x) ∈ (h₀ '' closure W₁)ᶜ := by
    refine hB.eventually_forall_of_forall_eventually (fun x hx => ?_)
    have hcont : ContinuousAt (fun z : I × X => F z) (t₀, x) := F.continuous.continuousAt
    refine hcont.eventually (hO.mem_nhds ?_)
    rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := h₀.injective hyx
    subst hyx'
    exact hx.2 (hW₁W₂ hy)
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ s, F (t, x) ∈ h₀ '' V x := by
    rw [eventually_all_finset]
    intro x _
    have hcont : ContinuousAt (fun t : I => F (t, x)) t₀ := by fun_prop
    exact hcont.eventually ((h₀.isOpenMap _ (hVo x)).mem_nhds ⟨x, hxV x, rfl⟩)
  refine ⟨{t | (∀ x ∈ B, F (t, x) ∈ (h₀ '' closure W₁)ᶜ) ∧ ∀ x ∈ s, F (t, x) ∈ h₀ '' V x},
    h1.and h2, closure W₂, hW₂cl, ?_⟩
  rintro t ⟨ht1, ht2⟩ x hx
  obtain ⟨q, hq, hqx⟩ : ∃ q ∈ Q, h₀ q = F (t, x) :=
    ⟨h₀.symm (F (t, x)), by simpa [hQdef] using hx, h₀.apply_symm_apply _⟩
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.mp (hsub hq)
  set ht : X ≃ₜ X := (hF t).homeomorph _ with hht
  set A : Set X := ht ⁻¹' (h₀ '' V i) with hAdef
  have hA : IsPreconnected A := by
    rw [hAdef, ← ht.image_symm]
    exact ((hVc i).image _ h₀.continuous.continuousOn).image _ ht.symm.continuous.continuousOn
  have hxA : x ∈ A := ⟨q, hqi, hqx⟩
  have hiA : i ∈ A := ht2 i hi
  have hAB : A ⊆ W₂ ∪ (closure W₂)ᶜ := by
    intro z hz
    by_contra hcon
    have hzB : z ∈ B := ⟨by_contra fun h => hcon (Or.inr h), fun h => hcon (Or.inl h)⟩
    obtain ⟨v, hv, hvz⟩ := hz
    exact ht1 z hzB ⟨v, subset_closure (mem_biUnion hi hv), hvz⟩
  have hsub2 : A ⊆ W₂ :=
    IsPreconnected.subset_left_of_subset_union hW₂o isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hAB
      ⟨i, hiA, hW₁W₂ (subset_closure (mem_biUnion hi (hxV i)))⟩ hA
  exact subset_closure (hsub2 hxA)

/-- **An isotopy is uniformly proper.**  Let `F` be a homotopy of a locally compact, locally
connected Hausdorff space all of whose stages are homeomorphisms.  The points that some stage
sends into a compact set `K` lie in one compact set. -/
theorem exists_isCompact_forall_of_isHomeomorph (F : C(I × X, X))
    (hF : ∀ t, IsHomeomorph fun x => F (t, x)) {K : Set X} (hK : IsCompact K) :
    ∃ K' : Set X, IsCompact K' ∧ ∀ t x, F (t, x) ∈ K → x ∈ K' := by
  choose U hU K' hK' hUK' using exists_nhds_isCompact_of_isHomeomorph F hF hK
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun t _ => hU t)
  refine ⟨⋃ t ∈ s, K' t, s.isCompact_biUnion fun t _ => hK' t, fun t x hx => ?_⟩
  obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hs (mem_univ t))
  exact mem_biUnion hi (hUK' i t hti x hx)

end Proper

/-! ### The lift of an isotopy to a covering space keeps the cusps -/

section Lift

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {C : Type*} {p : E → S}
  {cusp : C → Filter E}

/-- A homotopy of the base of a covering map that starts at the identity lifts to a homotopy of
the covering space that starts at the identity. -/
theorem exists_lift_homotopy (hp : IsCoveringMap p) (F : C(I × S, S)) (hF0 : ∀ x, F (0, x) = x) :
    ∃ H : C(I × E, E), (∀ t x, p (H (t, x)) = F (t, p x)) ∧ ∀ x, H (0, x) = x := by
  have hpc : Continuous p := hp.continuous
  let H₀ : C(I × E, S) := F.comp ⟨fun q : I × E => (q.1, p q.2), by fun_prop⟩
  refine ⟨hp.liftHomotopy H₀ (ContinuousMap.id E) (fun a => hF0 (p a)), fun t x => ?_,
    fun x => ?_⟩
  · exact congrFun (hp.liftHomotopy_lifts H₀ _ _) (t, x)
  · exact hp.liftHomotopy_zero H₀ _ _ x

/-- **The lift of an isotopy keeps the cusps.**  Let `p : E → S` be a map onto a locally compact,
locally connected Hausdorff space, and let `cusp c` be pairwise disjoint filters on `E` such
that every proper filter with a basis of connected sets along which `p` leaves every compact
set is finer than one of them.  Let `H` be a homotopy of `E` that starts at the identity, over a
homotopy `F` of `S` all of whose stages are homeomorphisms.  If a continuous map `u` tends to
`cusp a` along a proper filter with a basis of connected sets, and `p ∘ u` leaves every compact
set along it, then every stage of `H` composed with `u` tends to `cusp a`. -/
theorem tendsto_lift_cusp [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S]
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (F : C(I × S, S)) (hF : ∀ t, IsHomeomorph fun x => F (t, x)) (H : C(I × E, E))
    (hH : ∀ t x, p (H (t, x)) = F (t, p x)) (hH0 : ∀ x, H (0, x) = x) {A : Type*}
    [TopologicalSpace A] {l : Filter A} [l.NeBot]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) {u : A → E} (hu : Continuous u) {a : C}
    (hua : Tendsto u l (cusp a)) (hpu : Tendsto (fun x => p (u x)) l (cocompact S)) (t₁ : I) :
    Tendsto (fun x => H (t₁, u x)) l (cusp a) := by
  set Φ : A × I → E := fun q => H (q.2, u q.1) with hΦ
  have hΦc : Continuous Φ := by fun_prop
  set L : Filter E := map Φ (l ×ˢ ⊤) with hL
  have hLbasis : ∀ s ∈ L, ∃ t ∈ L, t ⊆ s ∧ IsPreconnected t := by
    intro s hs
    rw [hL, mem_map, mem_prod_top] at hs
    obtain ⟨t, ht, hts, htc⟩ := hl _ hs
    refine ⟨Φ '' (t ×ˢ univ), image_mem_map (prod_mem_prod ht univ_mem), ?_,
      (htc.prod isPreconnected_univ).image Φ hΦc.continuousOn⟩
    rintro _ ⟨⟨x, t'⟩, ⟨hx, -⟩, rfl⟩
    exact hts hx t'
  have hLco : Tendsto p L (cocompact S) := by
    rw [hL, tendsto_map'_iff]
    refine (hasBasis_cocompact.tendsto_right_iff).mpr fun K hK => ?_
    obtain ⟨K', hK', hKK'⟩ := exists_isCompact_forall_of_isHomeomorph F hF hK
    have h1 : ∀ᶠ x in l, p (u x) ∈ K'ᶜ := hpu.eventually hK'.compl_mem_cocompact
    rw [eventually_iff, mem_prod_top]
    filter_upwards [h1] with x hx t hmem
    exact hx (hKK' t _ (by rw [← hH]; exact hmem))
  obtain ⟨c, hc⟩ := hend L inferInstance hLbasis hLco
  have hle : ∀ t : I, Tendsto (fun x => H (t, u x)) l L := fun t =>
    tendsto_map.comp (tendsto_id.prodMk tendsto_top)
  have hca : c = a := by
    by_contra hne
    have h0 : Tendsto u l (cusp c) := by
      have h := (hle 0).mono_right hc
      simpa only [hH0] using h
    exact h0.not_tendsto (hdis c a hne) hua
  rw [← hca]
  exact (hle t₁).mono_right hc

end Lift

/-! ### The two ends of the open unit interval -/

section Interval

/-- The end at `0` of the open unit interval is a proper filter. -/
theorem neBot_comap_zero : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)).NeBot := by
  refine mem_closure_iff_comap_neBot.mp ?_
  rw [closure_Ioo zero_ne_one]
  exact left_mem_Icc.mpr zero_le_one

/-- The end at `1` of the open unit interval is a proper filter. -/
theorem neBot_comap_one : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)).NeBot := by
  refine mem_closure_iff_comap_neBot.mp ?_
  rw [closure_Ioo zero_ne_one]
  exact right_mem_Icc.mpr zero_le_one

/-- The end at `0` of the open unit interval has a basis of connected sets. -/
theorem exists_isPreconnected_comap_zero {s : Set (Ioo (0 : ℝ) 1)}
    (hs : s ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) :
    ∃ t ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0), t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨u, hu, hus⟩ := mem_comap.mp hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨Subtype.val ⁻¹' Iio ε, preimage_mem_comap (Iio_mem_nhds hε), fun t ht => hus (hball ?_),
    ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos t.2.1]
    exact ht
  · rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact (ordConnected_Ioo.inter ordConnected_Iio).isPreconnected

/-- The end at `1` of the open unit interval has a basis of connected sets. -/
theorem exists_isPreconnected_comap_one {s : Set (Ioo (0 : ℝ) 1)}
    (hs : s ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) :
    ∃ t ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1), t ⊆ s ∧ IsPreconnected t := by
  obtain ⟨u, hu, hus⟩ := mem_comap.mp hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨Subtype.val ⁻¹' Ioi (1 - ε), preimage_mem_comap (Ioi_mem_nhds (by linarith)),
    fun t ht => hus (hball ?_), ?_⟩
  · have h1 : (t : ℝ) < 1 := t.2.2
    have h2 : 1 - ε < (t : ℝ) := ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
    exact (ordConnected_Ioo.inter ordConnected_Ioi).isPreconnected

/-- A filter on the open unit interval along which every compact set is left is finer than the
supremum of the two ends. -/
theorem cocompact_Ioo_le :
    cocompact (Ioo (0 : ℝ) 1) ≤ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0) ⊔
      comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1) := by
  intro s hs
  obtain ⟨hs0, hs1⟩ := mem_sup.mp hs
  obtain ⟨u, hu, hus⟩ := mem_comap.mp hs0
  obtain ⟨v, hv, hvs⟩ := mem_comap.mp hs1
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hv
  set ε : ℝ := min ε₀ ε₁ with hε
  have hεpos : 0 < ε := lt_min hε₀ hε₁
  refine mem_cocompact.mpr ⟨Subtype.val ⁻¹' Icc ε (1 - ε), ?_, fun t ht => ?_⟩
  · refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).mpr isCompact_Icc
    rw [Subtype.range_coe]
    exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have h0 : 0 < (t : ℝ) := t.2.1
    have h1 : (t : ℝ) < 1 := t.2.2
    by_cases hlt : (t : ℝ) < ε
    · refine hus (hball₀ ?_)
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
      exact hlt.trans_le (min_le_left _ _)
    · have hgt : 1 - ε < (t : ℝ) := by
        by_contra hcon
        exact ht ⟨not_lt.mp hlt, not_lt.mp hcon⟩
      refine hvs (hball₁ ?_)
      have := min_le_right ε₀ ε₁
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith

end Interval

/-! ### The sides of a face as arcs -/

section Side

open Surface Surface.IdealTriangulation Surface.DiagonalExchange

/-- The side `k` of the ideal triangle, run through from the vertex `k` to the vertex `k + 1`
by the open unit interval. -/
def sideArc (k : Fin 3) (t : Ioo (0 : ℝ) 1) : idealTriangle :=
  ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩

/-- The side of the ideal triangle is a continuous arc. -/
theorem continuous_sideArc (k : Fin 3) : Continuous (sideArc k) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  simp only [sideAt]
  split_ifs <;> fun_prop

/-- The side of the ideal triangle is closed in it: the arc is a closed map. -/
theorem isClosedMap_sideArc (k : Fin 3) : IsClosedMap (sideArc k) := by
  intro Z hZ
  obtain ⟨Z', hZ', rfl⟩ := isClosed_induced_iff.mp hZ
  have h : sideArc k '' (Subtype.val ⁻¹' Z') = {x : idealTriangle |
      (x : Fin 3 → ℝ) (k + 2) = 0 ∧ (x : Fin 3 → ℝ) (k + 1) ∈ Z'} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨sideAt_add_two k t, ?_⟩
      change sideAt k t (k + 1) ∈ Z'
      rw [sideAt_add_one]
      exact ht
    · rintro ⟨h0, h1⟩
      have hpos := (idealTriangle_pos_of_side x.2 h0).2
      have hlt := idealTriangle_lt_one x.2 (k + 1)
      exact ⟨⟨(x : Fin 3 → ℝ) (k + 1), hpos, hlt⟩, h1, Subtype.ext (eq_sideAt x.2 h0).symm⟩
  rw [h]
  exact (isClosed_eq (continuous_coord (k + 2)) continuous_const).inter
    (hZ'.preimage (continuous_coord (k + 1)))

/-- Along the side `k` the barycentric coordinate at the vertex `k` tends to `1` at the end `0`
of the interval. -/
theorem tendsto_sideArc_zero (k : Fin 3) :
    Tendsto (sideArc k) (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) k) (𝓝 1)) := by
  rw [tendsto_comap_iff]
  have h : Tendsto (fun t : Ioo (0 : ℝ) 1 => 1 - (t : ℝ))
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_comap
  rw [sub_zero] at h
  refine h.congr fun t => ?_
  exact (sideAt_self k t).symm

/-- Along the side `k` the barycentric coordinate at the vertex `k + 1` tends to `1` at the end
`1` of the interval. -/
theorem tendsto_sideArc_one (k : Fin 3) :
    Tendsto (sideArc k) (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (k + 1)) (𝓝 1)) := by
  rw [tendsto_comap_iff]
  refine (tendsto_comap (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ))).congr fun t => ?_
  exact (sideAt_add_one k t).symm

variable {F ι : Type*} {S : Type*} [TopologicalSpace S] (T : Surface.IdealTriangulation S F ι)

/-- The side `k` of the face `f` of an ideal triangulation, as an arc in the surface. -/
def edgeArc (f : F) (k : Fin 3) (t : Ioo (0 : ℝ) 1) : S :=
  T.faceMap f (sideArc k t)

/-- A side of a face is a closed embedding of the open unit interval in the surface. -/
theorem isClosedEmbedding_edgeArc (f : F) (k : Fin 3) : IsClosedEmbedding (edgeArc T f k) := by
  refine .of_continuous_injective_isClosedMap
    ((T.continuous_faceMap f).comp (continuous_sideArc k)) ?_
    ((T.isClosedMap_faceMap f).comp (isClosedMap_sideArc k))
  intro t t' h
  have h1 := T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2
  have h2 := T.isSidePoint_faceMap_sideAt f k t'.2.1 t'.2.2
  have h' : T.faceMap f ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩ =
      T.faceMap f ⟨sideAt k t', sideAt_mem k t'.2.1 t'.2.2⟩ := h
  rw [h'] at h1
  exact Subtype.ext (h1.param_eq h2)

/-- A side of a face runs through the whole edge on which it lies. -/
theorem range_edgeArc (f : F) (k : Fin 3) :
    Set.range (edgeArc T f k) = T.edgeSet (T.side f k) := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact T.faceMap_mem_edgeSet (sideAt_add_two k t)
  · intro hs
    obtain ⟨f₂, k₂, t, he, hsp⟩ := mem_edgeSet_iff_isSidePoint.mp hs
    have key : ∀ t, T.IsSidePoint f k t s → s ∈ Set.range (edgeArc T f k) := by
      intro t ht
      obtain ⟨h0, h1⟩ := ht.pos_lt_one
      exact ⟨⟨t, h0, h1⟩, (T.isSidePoint_faceMap_sideAt f k h0 h1).eq ht⟩
    by_cases hne : (f₂, k₂) = (f, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
      exact key t hsp
    · exact key (1 - t) (hsp.opposite hne he)

/-- A continuous map into an edge is a side of a face on that edge run through by a continuous
parameter. -/
theorem exists_reparam (f : F) (k : Fin 3) {A : Type*} [TopologicalSpace A] {c : A → S}
    (hc : Continuous c) (hmem : ∀ a, c a ∈ T.edgeSet (T.side f k)) :
    ∃ θ : A → Ioo (0 : ℝ) 1, Continuous θ ∧ ∀ a, edgeArc T f k (θ a) = c a := by
  have hemb := (isClosedEmbedding_edgeArc T f k).isEmbedding
  have hmem' : ∀ a, c a ∈ Set.range (edgeArc T f k) := fun a => by
    rw [range_edgeArc]
    exact hmem a
  refine ⟨fun a => hemb.toHomeomorph.symm ⟨c a, hmem' a⟩,
    hemb.toHomeomorph.symm.continuous.comp (hc.subtype_mk _), fun a => ?_⟩
  exact congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨c a, hmem' a⟩)

end Side

/-! ### Isotopic triangulations have the same lift -/

section Invariance

open Surface IdealTriangulation

variable {G : Type*} [Group G] {C : Type*} [CircularOrder C] [MulAction G C] {ι : Type*}
  {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] [MulAction G E] {p : E → S}
  {cusp : C → Filter E}

/-- The faces of the lifted triangulation with the labelling `label` are lifts of the faces of
the ideal triangulation `T₀` through the map `p`, with their vertices at the cusps: every
corner `(v, x, y)`, which the map of corners `π` sends to the vertex `k` of the face `f`, has a
continuous lift through `p` of the characteristic map of `f` which tends to `cusp v`, `cusp x`,
`cusp y` as the barycentric coordinate at the vertex `k`, `k + 1`, `k + 2` tends to `1`. -/
def HasFaceLifts (p : E → S) (cusp : C → Filter E) (label : Sym2 C → Option ι) {n : ℕ}
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3) : Prop :=
  ∀ v x y : C, IsCorner label v x y → ∃ L : idealTriangle → E, Continuous L ∧
    (∀ z, p (L z) = T₀.faceMap (π (v, x, y)).1 z) ∧
    Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) (π (v, x, y)).2) (𝓝 1))
      (cusp v) ∧
    Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 1)) (𝓝 1))
      (cusp x) ∧
    Tendsto L (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) ((π (v, x, y)).2 + 2)) (𝓝 1))
      (cusp y)

variable [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S] {ι' : Type*}
  {label : Sym2 C → Option ι} {label' : Sym2 C → Option ι'} {n n' : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin n) ι} {T₀' : Surface.IdealTriangulation S (Fin n') ι'}
  {π : C × C × C → Fin n × Fin 3} {π' : C × C × C → Fin n' × Fin 3}

/-- Let `label` and `label'` be lifts of two ideal triangulations `T₀` and `T₀'` of `S` through
the same covering `p` with the same cusps, and let a homotopy of `S` through homeomorphisms,
starting at the identity, end at a map that carries the edge under the first side of a corner of
`label` into the edge of `T₀'` with the index `e'`.  Then this first side has the index `e'` for
`label'`. -/
theorem label_eq_of_isCorner_of_homotopy (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hco : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hsmul' : ∀ (g : G) (s : Sym2 C), label' (Sym2.map (fun x => g • x) s) = label' s)
    (hπ' : IsCornerMap G label' T₀'.side π')
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp label' T₀' π')
    (F : C(I × S, S)) (hF : ∀ t, IsHomeomorph fun x => F (t, x)) (hF0 : ∀ x, F (0, x) = x)
    {a b z : C} (h : IsCorner label a b z) {e' : ι'}
    (hF1 : ∀ x ∈ T₀.edgeSet (T₀.side (π (a, b, z)).1 (π (a, b, z)).2),
      F (1, x) ∈ T₀'.edgeSet e') :
    label' s(a, b) = some e' := by
  obtain ⟨H, hH, hH0⟩ := exists_lift_homotopy hp.isCoveringMap F hF0
  obtain ⟨L, hLc, hLp, hLa, hLb, -⟩ := hL a b z h
  generalize (π (a, b, z)).1 = f at hF1 hLp
  generalize (π (a, b, z)).2 = k at hF1 hLa hLb
  -- the lift of the side, and its image under the end of the lifted isotopy
  set γ : Ioo (0 : ℝ) 1 → E := fun t => L (sideArc k t) with hγ
  have hγc : Continuous γ := hLc.comp (continuous_sideArc k)
  have hγp : ∀ t, p (γ t) = edgeArc T₀ f k t := fun t => hLp _
  have hγ0 : Tendsto γ (comap Subtype.val (𝓝 0)) (cusp a) := hLa.comp (tendsto_sideArc_zero k)
  have hγ1 : Tendsto γ (comap Subtype.val (𝓝 1)) (cusp b) := hLb.comp (tendsto_sideArc_one k)
  set δ : Ioo (0 : ℝ) 1 → E := fun t => H (1, γ t) with hδ
  have hδc : Continuous δ := by fun_prop
  have := neBot_comap_zero
  have := neBot_comap_one
  have hδ0 : Tendsto δ (comap Subtype.val (𝓝 0)) (cusp a) :=
    tendsto_lift_cusp hdis hend F hF H hH hH0 (fun s hs => exists_isPreconnected_comap_zero hs)
      hγc hγ0 ((hco a).comp hγ0) 1
  have hδ1 : Tendsto δ (comap Subtype.val (𝓝 1)) (cusp b) :=
    tendsto_lift_cusp hdis hend F hF H hH hH0 (fun s hs => exists_isPreconnected_comap_one hs)
      hγc hγ1 ((hco b).comp hγ1) 1
  have hδp : ∀ t, p (δ t) = F (1, edgeArc T₀ f k t) := fun t => by rw [hδ, hH, hγp]
  -- a side of `T₀'` on the edge with the same index, and a lift of it
  obtain ⟨f', k', hside⟩ := T₀'.side_surjective e'
  have harc : Continuous (edgeArc T₀ f k) := (isClosedEmbedding_edgeArc T₀ f k).continuous
  obtain ⟨θ, hθc, hθ⟩ := exists_reparam T₀' f' k' (c := fun t => F (1, edgeArc T₀ f k t))
    (by fun_prop) (fun t => by
      rw [hside]
      refine hF1 _ ?_
      rw [← range_edgeArc]
      exact mem_range_self t)
  obtain ⟨a', b', z', h', hπc⟩ := hπ'.surj (f', k')
  have hlab' : label' s(a', b') = some e' := by
    rw [hπ'.label_eq a' b' z' h', hπc, hside]
  obtain ⟨L', hL'c, hL'p, hL'a, hL'b, -⟩ := hL' a' b' z' h'
  rw [hπc] at hL'p hL'a hL'b
  set γ' : Ioo (0 : ℝ) 1 → E := fun t => L' (sideArc k' t) with hγ'
  have hγ'c : Continuous γ' := hL'c.comp (continuous_sideArc k')
  have hγ'p : ∀ t, p (γ' t) = edgeArc T₀' f' k' t := fun t => hL'p _
  have hγ'0 : Tendsto γ' (comap Subtype.val (𝓝 0)) (cusp a') :=
    hL'a.comp (tendsto_sideArc_zero k')
  have hγ'1 : Tendsto γ' (comap Subtype.val (𝓝 1)) (cusp b') :=
    hL'b.comp (tendsto_sideArc_one k')
  -- the two lifts differ by a deck transformation
  have hpt : ∀ t, p (δ t) = p (γ' (θ t)) := fun t => by rw [hδp, hγ'p, hθ]
  set t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩ with ht₀
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hpt t₀)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hcs := hp.toContinuousConstSMul
  have key : δ = fun t => g • γ' (θ t) :=
    hp.isCoveringMap.eq_of_comp_eq hδc ((hγ'c.comp hθc).const_smul g)
      (funext fun t => by simp only [Function.comp_apply, hp.map_smul, hpt t]) t₀ hg.symm
  -- the parameter leaves every compact set where the side tends to a cusp
  have hθco : ∀ {l : Filter (Ioo (0 : ℝ) 1)} {c : C}, Tendsto γ l (cusp c) →
      Tendsto θ l (cocompact (Ioo (0 : ℝ) 1)) := by
    intro l c hl
    have h1 : Tendsto (edgeArc T₀ f k) l (cocompact S) :=
      ((hco c).comp hl).congr fun t => hγp t
    have h2 : Tendsto (fun t => F (1, edgeArc T₀ f k t)) l (cocompact S) :=
      ((hF 1).homeomorph _).isClosedEmbedding.tendsto_cocompact.comp h1
    refine (hasBasis_cocompact.tendsto_right_iff).mpr fun Z hZ => ?_
    have hZ' : IsCompact (edgeArc T₀' f' k' '' Z) :=
      hZ.image (isClosedEmbedding_edgeArc T₀' f' k').continuous
    filter_upwards [h2.eventually hZ'.compl_mem_cocompact] with t ht htZ
    exact ht ⟨θ t, htZ, hθ t⟩
  have hends : ∀ {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot] {c : C}, Tendsto γ l (cusp c) →
      Tendsto δ l (cusp c) → c = g • a' ∨ c = g • b' := by
    intro l _ c hl hδl
    by_contra hcon
    push Not at hcon
    have h1 : Tendsto θ l (comap Subtype.val (𝓝 0) ⊔ comap Subtype.val (𝓝 1)) :=
      (hθco hl).mono_right cocompact_Ioo_le
    have h2 : Tendsto (fun t => g • γ' t) (comap Subtype.val (𝓝 0) ⊔ comap Subtype.val (𝓝 1))
        (cusp (g • a') ⊔ cusp (g • b')) := by
      rw [← hsmul, ← hsmul]
      exact Tendsto.sup_sup (tendsto_map.comp hγ'0) (tendsto_map.comp hγ'1)
    have h3 : Tendsto δ l (cusp (g • a') ⊔ cusp (g • b')) := by
      rw [key]
      exact h2.comp h1
    exact hδl.not_tendsto (disjoint_sup_right.mpr ⟨hdis _ _ hcon.1, hdis _ _ hcon.2⟩) h3
  have ha := hends hγ0 hδ0
  have hb := hends hγ1 hδ1
  have hab : a ≠ b := h.ne_fst_snd
  have hs : s(a, b) = Sym2.map (fun x => g • x) s(a', b') := by
    rw [Sym2.map_mk]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb]
    · rw [ha, hb, Sym2.eq_swap]
    · exact absurd (ha.trans hb.symm) hab
  rw [hs, hsmul', hlab']

/-- Let `label` and `label'` be lifts of two ideal triangulations `T₀` and `T₀'` of `S` through
the same covering `p` with the same cusps, and let a homotopy of `S` through homeomorphisms,
starting at the identity, end at a map that carries the edge of `T₀` with the index `e` into the
edge of `T₀'` with the index `τ e`, for every `e`.  Then a pair of cusps with an index `e` for
`label` has the index `τ e` for `label'`. -/
theorem label_eq_of_isSome_of_homotopy (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hco : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hT : IsLabelling G label) (hT' : IsLabelling G label')
    (hπ : IsCornerMap G label T₀.side π) (hπ' : IsCornerMap G label' T₀'.side π')
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp label' T₀' π')
    (F : C(I × S, S)) (hF : ∀ t, IsHomeomorph fun x => F (t, x)) (hF0 : ∀ x, F (0, x) = x)
    (τ : ι → ι') (hF1 : ∀ e x, x ∈ T₀.edgeSet e → F (1, x) ∈ T₀'.edgeSet (τ e)) {s : Sym2 C}
    (hs : (label s).isSome) : label' s = (label s).map τ := by
  induction s using Sym2.ind with
  | _ a b =>
    obtain ⟨z, hz | hz⟩ := hT.exists_isCorner_of_isSome hs
    · rw [hπ.label_eq a b z hz, Option.map_some]
      exact label_eq_of_isCorner_of_homotopy hp hdis hsmul hco hend hT'.label_smul hπ' hL hL'
        F hF hF0 hz (hF1 _)
    · rw [Sym2.eq_swap, hπ.label_eq b a z hz, Option.map_some]
      exact label_eq_of_isCorner_of_homotopy hp hdis hsmul hco hend hT'.label_smul hπ' hL hL'
        F hF hF0 hz (hF1 _)

/-- **Isotopic ideal triangulations have the same lift.**  Let `S` be a locally compact, locally
connected Hausdorff space, `p : E → S` the quotient map of a free and properly discontinuous
action of `G` on `E`, and `cusp c` filters on `E`, one for every point of `C`, which are
pairwise disjoint, permuted by `G` as the points of `C`, along which `p` leaves every compact
set, and such that every proper filter with a basis of connected sets along which `p` leaves
every compact set is finer than one of them.  Let `label` and `label'` be labellings of the
pairs of cusps with the laws of the lifted edges of an ideal triangulation, which are lifts of
two ideal triangulations `T₀` and `T₀'` of `S` through `p`: each has a map of corners with the
four properties of a lift, and its faces are lifts of the faces with their vertices at the
cusps.  If `T₀` and `T₀'` are isotopic, the edge of `T₀` with the index `e` corresponding to the
edge of `T₀'` with the index `τ e`, then a pair of cusps has the index `e` for `label` exactly
when it has the index `τ e` for `label'`: the labelling `label'` is `label` re-indexed through
`τ`. -/
theorem label_eq_map_of_isIsotopic (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hco : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hT : IsLabelling G label) (hT' : IsLabelling G label')
    (hπ : IsCornerMap G label T₀.side π) (hπ' : IsCornerMap G label' T₀'.side π')
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp label' T₀' π') {τ : ι ≃ ι'}
    (hiso : T₀.IsIsotopic T₀' τ) (s : Sym2 C) : label' s = (label s).map τ := by
  obtain ⟨h, ⟨F⟩, hedge⟩ := hiso
  have hF : ∀ t, IsHomeomorph fun x => F (t, x) := fun t => F.prop' t
  have hF0 : ∀ x, F (0, x) = x := fun x => F.apply_zero x
  have hF1 : ∀ x, F (1, x) = h x := fun x => F.apply_one x
  have h1 : ∀ s, (label s).isSome → label' s = (label s).map τ := fun s hs =>
    label_eq_of_isSome_of_homotopy hp hdis hsmul hco hend hT hT' hπ hπ' hL hL'
      F.toHomotopy.toContinuousMap hF hF0 τ
      (fun e x hx => by
        have h2 : h x ∈ T₀'.edgeSet (τ e) := by
          rw [← hedge e]
          exact mem_image_of_mem h hx
        exact (hF1 x).symm ▸ h2) hs
  -- the isotopy run backwards, followed by the inverse of its end
  let Grev : C(I × S, S) := ⟨fun q => h.symm (F (σ q.1, q.2)), by fun_prop⟩
  have hG : ∀ t, IsHomeomorph fun x => Grev (t, x) := fun t =>
    h.symm.isHomeomorph.comp (hF (σ t))
  have hG0 : ∀ x, Grev (0, x) = x := fun x => by
    change h.symm (F (σ 0, x)) = x
    rw [unitInterval.symm_zero, hF1, h.symm_apply_apply]
  have hG1 : ∀ e x, x ∈ T₀'.edgeSet e → Grev (1, x) ∈ T₀.edgeSet (τ.symm e) := by
    intro e x hx
    rw [← τ.apply_symm_apply e, ← hedge (τ.symm e)] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change h.symm (F (σ 1, h y)) ∈ T₀.edgeSet (τ.symm e)
    rw [unitInterval.symm_one, hF0, h.symm_apply_apply]
    exact hy
  have h2 : ∀ s, (label' s).isSome → label s = (label' s).map τ.symm := fun s hs =>
    label_eq_of_isSome_of_homotopy hp hdis hsmul hco hend hT' hT hπ' hπ hL' hL Grev hG hG0
      τ.symm hG1 hs
  by_cases hs : (label s).isSome
  · exact h1 s hs
  · by_cases hs' : (label' s).isSome
    · have h3 := h2 s hs'
      rw [h3, Option.map_map, Equiv.self_comp_symm, Option.map_id]
      rfl
    · rw [Option.not_isSome_iff_eq_none] at hs hs'
      rw [hs, hs']
      rfl

/-- **Isotopic ideal triangulations with the same indexing of the edges have the same lift.**
Two lifts, through the same covering with the same cusps, of two ideal triangulations that are
isotopic, the edges with the same index corresponding, are equal. -/
theorem label_eq_of_isIsotopic {label' : Sym2 C → Option ι}
    {T₀' : Surface.IdealTriangulation S (Fin n') ι} (hp : IsQuotientCoveringMap p G)
    (hdis : ∀ c d : C, c ≠ d → Disjoint (cusp c) (cusp d))
    (hsmul : ∀ (g : G) (c : C), map (fun e : E => g • e) (cusp c) = cusp (g • c))
    (hco : ∀ c : C, Tendsto p (cusp c) (cocompact S))
    (hend : ∀ l : Filter E, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c)
    (hT : IsLabelling G label) (hT' : IsLabelling G label')
    (hπ : IsCornerMap G label T₀.side π) (hπ' : IsCornerMap G label' T₀'.side π')
    (hL : HasFaceLifts p cusp label T₀ π) (hL' : HasFaceLifts p cusp label' T₀' π')
    (hiso : T₀.IsIsotopic T₀' (Equiv.refl ι)) : label' = label := by
  funext s
  rw [label_eq_map_of_isIsotopic hp hdis hsmul hco hend hT hT' hπ hπ' hL hL' hiso s]
  exact Option.map_id'

end Invariance

end FareySet
