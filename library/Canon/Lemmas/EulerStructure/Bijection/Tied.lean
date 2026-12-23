/-
Relative vector fields with bounding difference chain are homologous.
-/
import Canon.Lemmas.EulerStructure.Bijection.Induction
import Canon.Lemmas.EulerStructure.Bijection.NearBoundary

/-!
# Vector fields with bounding difference chain

Two relative vector fields on a compact manifold of dimension at least two are homologous as soon as
the trace of the zeros, from one field to the other one, bounds.

## Main results

* `VectorFieldTrace.homologous_of_linked_range`: regular fields.
* `VectorFieldTrace.homologous_of_tied`: continuous fields.
* `VectorFieldTrace.exists_forall_differ_homologous`: a field is determined, up to homology, by its
  difference from another one.
-/

universe u

open Set Filter Bundle AlgebraicTopology SmoothEulerStructure Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I ∞ M]
  {w₀ w w' u u' : ∀ x : M, TangentSpace I x} {C : Set M}

theorem Linked.mem_left {N : Submodule ℤ ((intChains M).X 1)} (h : Linked w₀ C N w w') :
    w ∈ regularOff w₀ C := by
  obtain ⟨T, P, -, -, hT, -, h1, -⟩ := h
  exact hT h1

/-- Fields whose chains differ by `t`, up to an element of a group, as soon as the chains of
finitely many linked pairs are chosen have the trace `t`. -/
theorem hasTrace_of_forall_linked {ι : Type*} [Finite ι] {v v' : ι → ∀ x : M, TangentSpace I x}
    {N : ι → Submodule ℤ ((intChains M).X 1)} {N' : Submodule ℤ ((intChains M).X 1)}
    {t : (intChains M).X 1}
    (h : ∀ i, Linked w₀ C (N i) (v i) (v' i)) (hw : w ∈ regularOff w₀ C)
    (hw' : w' ∈ regularOff w₀ C)
    (H : ∀ (R : (intChains M).X 0) (c : (∀ x : M, TangentSpace I x) → (intChains M).X 1),
      (∀ i, ((intChains M).d 1 0).hom (c (v i)) = R - zeroChain I (v i) ∧
        ((intChains M).d 1 0).hom (c (v' i)) = R - zeroChain I (v' i) ∧ c (v i) - c (v' i) ∈ N i) →
      c w - c w' - t ∈ N') : HasTrace w₀ C N' w w' t := by
  choose T P hT hP hreg hPo hv hv' hN using h
  refine ⟨{w, w'} ∪ ⋃ i, T i, ⋃ i, P i,
    (by simp : ({w, w'} : Set _).Finite).union (finite_iUnion hT), finite_iUnion hP,
    union_subset (by simp [insert_subset_iff, hw, hw']) (iUnion_subset hreg),
    fun p hp => ?_, by simp, by simp, fun R c hc hPc => H R c fun i => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact hPo i p hi
  · have h1 : ∀ z ∈ T i, z ∈ {w, w'} ∪ ⋃ i, T i := fun z hz => Or.inr (mem_iUnion.2 ⟨i, hz⟩)
    exact ⟨hc _ (h1 _ (hv i)), hc _ (h1 _ (hv' i)), hN i R c (fun z hz => hc z (h1 z hz))
      fun p hp z hz z' hz' => hPc p (mem_iUnion.2 ⟨i, hp⟩) z (h1 z hz) z' (h1 z' hz')⟩

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **Regular fields with bounding trace.**  Two regular fields without zeros, equal near the
boundary and directed outwards there, are homologous if the trace of the zeros from one to the other
one bounds in the manifold. -/
theorem homologous_of_linked_range (hE : 1 < finrank ℝ E) (hC : IsCompact C)
    (hCi : C ⊆ I.interior M) (hw₀ : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x))
    (hw : w ∈ regularOff w₀ C) (hw' : w' ∈ regularOff w₀ C) (h0 : ∀ x, w x ≠ 0)
    (h0' : ∀ x, w' x ≠ 0) (h : Linked w₀ C (LinearMap.range ((intChains M).d 2 1).hom) w w') :
    Homologous I w w' := by
  have hio : IsOpen (I.interior M) := by
    rw [← I.compl_boundary]
    exact (I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl
  have heq : ∀ x ∉ C, w x = w' x := fun x hx => (hw.2 x hx).trans (hw'.2 x hx).symm
  -- the trace, which bounds in the interior
  obtain ⟨C₁, hC₁, hCC₁, hC₁i⟩ := exists_compact_between hC hio hCi
  have hCC : C ⊆ C₁ := hCC₁.trans interior_subset
  obtain ⟨t, ht, htr⟩ := exists_hasTrace hC₁i (regularOff_mono hCC hw) (regularOff_mono hCC hw') hC
    isOpen_interior hCC₁ interior_subset heq
  have htd : t - 0 ∈ LinearMap.range ((intChains M).d 2 1).hom :=
    (htr.mono carriedBoundaries_le_range le_rfl).sub_mem hC₁ hC₁i
      ((linked_iff_hasTrace.1 h).mono le_rfl hCC)
  rw [sub_zero] at htd
  obtain ⟨s, hs1, hs2⟩ := mem_carriedBoundaries_interior (carriedChains_mono
    (interior_subset.trans hC₁i) ht) htd
  obtain ⟨L, hLi, hL, hsL⟩ := exists_isCompact_mem_carriedChains hs1
  obtain ⟨C₂, hC₂, hC₁₂, hC₂i⟩ := exists_compact_between (hC₁.union hL) hio
    (union_subset hC₁i hLi)
  have hCC₂ : C₁ ⊆ C₂ := subset_union_left.trans (hC₁₂.trans interior_subset)
  -- finitely many chart balls
  choose! V hV using fun x : M => fun hx : x ∈ C₁ ∪ L =>
    exists_isChartBall (I := I) (hC₂i (interior_subset (hC₁₂ hx)))
      (isOpen_interior.mem_nhds (hC₁₂ hx))
  obtain ⟨S, hS, hU⟩ := (hC₁.union hL).elim_nhds_subcover V fun x hx =>
    (hV x hx).1.isOpen.mem_nhds (hV x hx).2.1
  refine homologous_of_linked hE hC₂ hC₂i hw₀ S (V := V) (fun x hx => (hV x (hS x hx)).1)
    (fun x hx => (hV x (hS x hx)).2.2.trans interior_subset)
    (regularOff_mono (hCC.trans hCC₂) hw) (regularOff_mono (hCC.trans hCC₂) hw') h0 h0' hC
    (hCC.trans (subset_union_left.trans hU)) heq (linked_iff_hasTrace.2 ((htr.mono
      (carriedBoundaries_mono (interior_subset.trans (subset_union_left.trans hU))) hCC₂).congr ?_))
  rw [sub_zero]
  exact ⟨s, carriedChains_mono (subset_union_right.trans hU) hsL, hs2⟩

/-- A relative field has a regular model which is nowhere opposite to it and agrees with a given
outward field near the boundary. -/
theorem exists_mem_regularOff
    (hw₀s : ContMDiff I I.tangent ∞ fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hw₀ : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) (hu : IsRelativeVectorField I u) :
    ∃ C ⊆ I.interior M, IsCompact C ∧ ∃ w ∈ regularOff w₀ C,
      ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • w x ≠ 0 := by
  obtain ⟨w, hw, hws, hwb, hs⟩ := exists_contMDiff_segment hu hw₀s hw₀
  obtain ⟨N, hN, hbN, hNw⟩ := mem_nhdsSet_iff_exists.1 hwb
  refine ⟨Nᶜ, ?_, hN.isClosed_compl.isCompact, w, ⟨⟨hws, fun x hx => (hw.2.1 x hx).elim,
    fun x hx => (hw.2.1 x hx).elim⟩, fun x hx => hNw (not_not.1 hx)⟩, hs⟩
  rw [← I.compl_boundary]
  exact compl_subset_compl.2 hbN

/-- A relative field `v` which differs by `z` from a field with the regular model `w'` has a regular
model whose trace to `w'` is `z`. -/
theorem Differ.exists_hasTrace
    (hw₀s : ContMDiff I I.tangent ∞ fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hw₀ : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) (hC : IsCompact C) (hCi : C ⊆ I.interior M)
    (hu : IsRelativeVectorField I u) (hu' : IsRelativeVectorField I u') {z : (intChains M).X 1}
    (h : Differ u u' z) (hw' : w' ∈ regularOff w₀ C)
    (hs' : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u' x + t • w' x ≠ 0) :
    ∃ C' ⊆ I.interior M, IsCompact C' ∧ C ⊆ C' ∧ ∃ w ∈ regularOff w₀ C',
      (∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u x + t • w x ≠ 0) ∧
        HasTrace w₀ C' (LinearMap.range ((intChains M).d 2 1).hom) w w' z := by
  have h0' : ∀ x, w' x ≠ 0 := fun x => by simpa using hs' x 1 (by simp)
  obtain ⟨P, hP, hP', hPz⟩ := h
  let Q := insert (u, u', univ) (insert (u', w', ∅) P)
  have hQ : ∀ p ∈ Q, IsTraceable I p.1 ∧ IsTraceable I p.2.1 ∧ IsOpen p.2.2 ∧
      ∀ x ∉ p.2.2, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p.1 x + t • p.2.1 x ≠ 0 := by
    rintro p (rfl | rfl | hp)
    · exact ⟨.of_isRelativeVectorField hu, .of_isRelativeVectorField hu', isOpen_univ,
        fun x hx => (hx (mem_univ x)).elim⟩
    · exact ⟨.of_isRelativeVectorField hu', .of_isRelativeVectorField
        (isRelativeVectorField_of_mem_regularOff hCi hw₀ hw' h0'), isOpen_empty, fun x _ => hs' x⟩
    · exact hP' p hp
  have : _root_.Finite Q := ((hP.insert _).insert _).to_subtype
  obtain ⟨C', hC', hCi', hCC', Ψ, hΨ, hΨl, hΨs⟩ := exists_models hw₀s hw₀ hC hCi
    (f := fun i : Q => i.1.1) (f' := fun i : Q => i.1.2.1) (O := fun i : Q => i.1.2.2)
    (fun i => (hQ i i.2).1) (fun i => (hQ i i.2).2.1) (fun i => (hQ i i.2).2.2.1)
    fun i => (hQ i i.2).2.2.2
  let q : Q := ⟨(u, u', univ), Or.inl rfl⟩
  refine ⟨C', hCi', hC', hCC', Ψ u, (hΨl q).2.2.mem_left,
    fun x => hΨs u (Or.inl ⟨q, rfl⟩) x (hu.2.1 x), hasTrace_of_forall_linked (fun i => (hΨl i).2.2)
      (hΨl q).2.2.mem_left (regularOff_mono hCC' hw') fun R c hc => ?_⟩
  have h1 := hPz R (fun g => c (Ψ g)) fun p hp => by
    have h1 := hc ⟨p, Or.inr (Or.inr hp)⟩
    have h2 := hΨl ⟨p, Or.inr (Or.inr hp)⟩
    exact ⟨h1.1.trans (congrArg _ h2.1), h1.2.1.trans (congrArg _ h2.2.1), h1.2.2⟩
  have h2 := (hc ⟨(u', w', ∅), Or.inr (Or.inl rfl)⟩).2.2
  rw [carriedChains_empty, sup_bot_eq, hΨ _ hw'] at h2
  have h3 := add_mem h1 h2
  have h4 : c (Ψ u) - c (Ψ u') - z + (c (Ψ u') - c w') = c (Ψ u) - c w' - z := by abel
  rwa [h4] at h3

/-- **Tied relative fields are homologous**: the converse of `tied_of_homologous`. -/
theorem homologous_of_tied (hE : 1 < finrank ℝ E) (hu : IsRelativeVectorField I u)
    (hu' : IsRelativeVectorField I u') (h : Tied u u') : Homologous I u u' := by
  obtain ⟨w₀, hw₀s, hw₀⟩ := exists_contMDiff_isOutward I M
  obtain ⟨C, hCi, hC, w', hw', hs'⟩ := exists_mem_regularOff hw₀s hw₀ hu'
  obtain ⟨C', hCi', hC', hCC', w, hw, hs, hz⟩ := h.exists_hasTrace hw₀s hw₀ hC hCi hu hu' hw' hs'
  have h0 : ∀ x, w x ≠ 0 := fun x => by simpa using hs x 1 (by simp)
  have h0' : ∀ x, w' x ≠ 0 := fun x => by simpa using hs' x 1 (by simp)
  exact ((homologous_of_segment_ne_zero hu
    (isRelativeVectorField_of_mem_regularOff hCi' hw₀ hw h0) hs).trans
      (homologous_of_linked_range hE hC' hCi' hw₀ hw (regularOff_mono hCC' hw') h0 h0'
        (linked_iff_hasTrace.2 hz))).trans (homologous_of_segment_ne_zero hu'
          (isRelativeVectorField_of_mem_regularOff hCi hw₀ hw' h0') hs').symm

/-- **Relative fields are determined by their difference from one of them.**  For relative fields
`u` and `u'` there is a one-cycle `z` such that every relative field which differs from `u'` by `z`
is homologous to `u`. -/
theorem exists_forall_differ_homologous (hE : 1 < finrank ℝ E) (hu : IsRelativeVectorField I u)
    (hu' : IsRelativeVectorField I u') : ∃ z : (intChains M).X 1, ((intChains M).d 1 0).hom z = 0 ∧
      ∀ v, IsRelativeVectorField I v → Differ v u' z → Homologous I v u := by
  have hio : IsOpen (I.interior M) := by
    rw [← I.compl_boundary]
    exact (I.isClosed_boundary (n := 1) one_ne_zero).isOpen_compl
  -- regular models of the two fields, and their trace
  obtain ⟨w₀, hw₀s, hw₀⟩ := exists_contMDiff_isOutward I M
  obtain ⟨C, hCi, hC, w, hw, hs⟩ := exists_mem_regularOff hw₀s hw₀ hu
  obtain ⟨C', hCi', hC', w', hw', hs'⟩ := exists_mem_regularOff hw₀s hw₀ hu'
  have h0 : ∀ x, w x ≠ 0 := fun x => by simpa using hs x 1 (by simp)
  have h0' : ∀ x, w' x ≠ 0 := fun x => by simpa using hs' x 1 (by simp)
  obtain ⟨C₁, hC₁, hCC₁, hC₁i⟩ := exists_compact_between (hC.union hC') hio (union_subset hCi hCi')
  have hwC := regularOff_mono (subset_union_left.trans (hCC₁.trans interior_subset)) hw
  have hwC' := regularOff_mono (subset_union_right.trans (hCC₁.trans interior_subset)) hw'
  obtain ⟨z, -, hz⟩ := exists_hasTrace hC₁i hwC hwC' (hC.union hC') isOpen_interior hCC₁
    interior_subset fun x hx => (hw.2 x fun h => hx (Or.inl h)).trans
      (hw'.2 x fun h => hx (Or.inr h)).symm
  refine ⟨z, ?_, fun v hv hvz => ?_⟩
  · rw [hz.d_eq hC₁ hC₁i, zeroChain_eq_zero h0, zeroChain_eq_zero h0', sub_self]
  -- a regular model of the third field
  obtain ⟨C₂, hC₂i, hC₂, hCC₂, x, hx, hsx, hxz⟩ := hvz.exists_hasTrace hw₀s hw₀ hC₁ hC₁i hv hu' hwC'
    hs'
  have h0x : ∀ y, x y ≠ 0 := fun y => by simpa using hsx y 1 (by simp)
  have hlink := hxz.trans (hz.mono carriedBoundaries_le_range hCC₂).symm
  rw [add_neg_cancel] at hlink
  exact ((homologous_of_segment_ne_zero hv
    (isRelativeVectorField_of_mem_regularOff hC₂i hw₀ hx h0x) hsx).trans
      (homologous_of_linked_range hE hC₂ hC₂i hw₀ hx (regularOff_mono hCC₂ hwC) h0x h0
        (linked_iff_hasTrace.2 hlink))).trans (homologous_of_segment_ne_zero hu
          (isRelativeVectorField_of_mem_regularOff hCi hw₀ hw h0) hs).symm

end VectorFieldTrace
