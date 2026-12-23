/-
The upper part of the boundary deforms onto the upper surface.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.Basic
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# The upper part of the boundary

Where a coordinate across the annuli is not negative the boundary consists of `R₊` and the upper
halves of the annuli.  Pushing those halves up to their edges deforms this part onto `R₊`, and in a
balanced manifold it joins each point to a suture.

## Main results

* `Sutured.NotTaut.IsCoordinate.mem_upper_iff`: the upper part.
* `Sutured.NotTaut.IsCoordinate.exists_deformation`: the deformation onto `R₊`.
* `Sutured.NotTaut.exists_edge_mem_component`: each component of `R₊` reaches an annulus.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {T : (𝓡∂ 3).boundary M → ℝ}

/-- The annuli are compact. -/
theorem isCompact_annuli (γ : SuturedManifold o) : IsCompact γ.annuli :=
  isCompact_iUnion fun i => by
    rw [show {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext p; simp]
    exact (isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous

/-- A balanced manifold has no toral component. -/
theorem tori_eq_empty (hγ : γ.IsBalanced) : γ.tori = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hxb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inr hx))
  obtain ⟨y, hy, hya⟩ := hγ.2.2 x hxb
  have hcover : (𝓡∂ 3).boundary M ⊆ γ.tori ∪ (γ.rPlus ∪ γ.rMinus ∪ γ.annuli) := by
    intro z hz
    rcases γ.boundary_eq.subset hz with ((h | h) | h) | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl h
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩))
  obtain ⟨z, -, hzt, (hz | hz)⟩ := isPreconnected_closed_iff.1
    isPreconnected_connectedComponentIn _ _ γ.isClosed_tori
    ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union (isCompact_annuli γ).isClosed)
    ((connectedComponentIn_subset _ x).trans hcover) ⟨x, mem_connectedComponentIn hxb, hx⟩
    ⟨y, hy, Or.inr hya⟩
  · exact γ.disjoint_tori.ne_of_mem hzt hz rfl
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hz
    exact (γ.disjoint_tori_collar i).ne_of_mem hzt (mem_range_self p) rfl

/-- The collar of an annulus as an embedding into the boundary. -/
theorem isEmbedding_collarToBoundary (γ : SuturedManifold o) (i : Fin γ.numAnnuli) :
    IsEmbedding (γ.collarToBoundary i) :=
  (γ.collar_isEmbedding i).codRestrict _ _

namespace IsCoordinate

variable (hT : IsCoordinate γ T)
include hT

/-- The coordinate is `t` at `t` in an annulus. -/
theorem apply_collar_of_abs_le (i : Fin γ.numAnnuli) (z : Circle) {t : ℝ} (ht : |t| ≤ 3 / 2) :
    T (γ.collarToBoundary i (z, t)) = t := by
  rw [hT.apply_collar, Profile.saturate_of_abs_le ht]

/-- The coordinate is at least one on `R₊`. -/
theorem one_le {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus) : 1 ≤ T y := by
  by_cases hA : (y : M) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, h⟩ := mem_iUnion.1 hA
    have h1 : 1 ≤ t := (γ.mem_rPlus_iff i (z, t)).1 (h ▸ hy)
    have e : y = γ.collarToBoundary i (z, t) := Subtype.ext h.symm
    rw [e, hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    exact h1
  · exact (hT.one_lt y ⟨hy, hA⟩).le

/-- The three kinds of boundary points. -/
theorem cases (htori : γ.tori = ∅) (y : (𝓡∂ 3).boundary M) :
    (1 < T y ∧ (y : M) ∈ γ.rPlus \ γ.annuli) ∨ (T y < -1 ∧ (y : M) ∈ γ.rMinus \ γ.annuli) ∨
      ∃ i z t, t ∈ Icc (-1 : ℝ) 1 ∧ γ.collarToBoundary i (z, t) = y ∧ T y = t := by
  by_cases hA : (y : M) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, h⟩ := mem_iUnion.1 hA
    obtain rfl : γ.collarToBoundary i (z, t) = y := Subtype.ext h
    exact Or.inr (Or.inr ⟨i, z, t, ht, rfl,
      hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩)
  · rcases γ.boundary_eq.subset y.2 with ((h | h) | h) | h
    · exact Or.inl ⟨hT.one_lt y ⟨h, hA⟩, h, hA⟩
    · exact Or.inr (Or.inl ⟨hT.lt_neg_one y ⟨h, hA⟩, h, hA⟩)
    · exact absurd h (by simp [htori])
    · obtain ⟨i, p, hp, hpy⟩ := mem_iUnion.1 h
      exact absurd (show (y : M) ∈ γ.annuli from
        mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, hpy⟩) hA

/-- A coordinate zero is a suture. -/
theorem exists_eq_collar_zero (htori : γ.tori = ∅) {y : (𝓡∂ 3).boundary M} (hy : T y = 0) :
    ∃ i z, γ.collarToBoundary i (z, 0) = y := by
  rcases hT.cases htori y with h | h | ⟨i, z, t, -, h, ht⟩
  · linarith [h.1]
  · linarith [h.1]
  · exact ⟨i, z, by rwa [← ht, hy] at h⟩

/-- The upper part is `R₊` with the upper halves of the annuli. -/
theorem mem_upper_iff (htori : γ.tori = ∅) {y : (𝓡∂ 3).boundary M} :
    0 ≤ T y ↔ (y : M) ∈ γ.rPlus ∨
      ∃ i, y ∈ γ.collarToBoundary i '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  constructor
  · intro h
    rcases hT.cases htori y with h' | h' | ⟨i, z, t, ht, hy, e⟩
    · exact Or.inl h'.2.1
    · linarith [h'.1]
    · exact Or.inr ⟨i, (z, t), ⟨mem_univ _, e ▸ h, ht.2⟩, hy⟩
  · rintro (h | ⟨i, ⟨z, t⟩, ht, rfl⟩)
    · linarith [hT.one_le h]
    · rw [hT.apply_collar_of_abs_le i z (abs_le.2 ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩)]
      exact ht.2.1

/-- The upper part deforms onto `R₊`, which stays in place. -/
theorem exists_deformation (htori : γ.tori = ∅) :
    ∃ k : C(I × {y // 0 ≤ T y}, {y // 0 ≤ T y}), (∀ y, k (0, y) = y) ∧
      (∀ y, ((k (1, y)).1 : M) ∈ γ.rPlus) ∧
      ∀ t y, (y.1 : M) ∈ γ.rPlus → k (t, y) = y := by
  classical
  let A : Option (Fin γ.numAnnuli) → Set (I × {y // 0 ≤ T y}) := fun o => o.elim
    {p | (p.2.1 : M) ∈ γ.rPlus}
    fun i => {p | p.2.1 ∈ γ.collarToBoundary i '' (univ ×ˢ Icc (0 : ℝ) 1)}
  have hA : ∀ p, ∃ o, p ∈ A o := fun p => ((hT.mem_upper_iff htori).1 p.2.2).elim
    (fun h => ⟨none, h⟩) fun ⟨i, h⟩ => ⟨some i, h⟩
  let F : I × {y // 0 ≤ T y} → (𝓡∂ 3).boundary M := fun p =>
    if (p.2.1 : M) ∈ γ.rPlus then p.2.1 else
      if h : ∃ (i : Fin γ.numAnnuli) (q : Circle × ℝ), γ.collarToBoundary i q = p.2.1 then
        γ.collarToBoundary h.choose (h.choose_spec.choose.1,
          (1 - (p.1 : ℝ)) * h.choose_spec.choose.2 + p.1)
      else p.2.1
  have hFi : ∀ (i : Fin γ.numAnnuli) (q : Circle × ℝ) (p : I × {y // 0 ≤ T y}),
      q.2 ∈ Icc (0 : ℝ) 1 → γ.collarToBoundary i q = p.2.1 →
      F p = γ.collarToBoundary i (q.1, (1 - (p.1 : ℝ)) * q.2 + p.1) := by
    intro i q p hq hpq
    by_cases hP : (p.2.1 : M) ∈ γ.rPlus
    · have : q.2 = 1 := hq.2.antisymm ((γ.mem_rPlus_iff i q).1 (by
        rwa [← hpq] at hP))
      simp only [F, if_pos hP]
      rw [← hpq, this, mul_one, sub_add_cancel, ← this]
    · have h : ∃ (i : Fin γ.numAnnuli) (q : Circle × ℝ), γ.collarToBoundary i q = p.2.1 :=
        ⟨i, q, hpq⟩
      simp only [F, if_neg hP, dif_pos h]
      have hu : ∀ i' q', γ.collarToBoundary i' q' = p.2.1 →
          γ.collarToBoundary i' (q'.1, (1 - (p.1 : ℝ)) * q'.2 + p.1) =
            γ.collarToBoundary i (q.1, (1 - (p.1 : ℝ)) * q.2 + p.1) := fun i' q' h' => by
        obtain ⟨rfl, rfl⟩ := γ.eq_of_collarToBoundary_eq (h'.trans hpq.symm)
        rfl
      exact hu _ _ h.choose_spec.choose_spec
  have hF0 : ∀ p, 0 ≤ T (F p) := fun p => by
    rcases (hT.mem_upper_iff htori).1 p.2.2 with h | ⟨i, q, hq, hpq⟩
    · simp only [F, if_pos h]
      exact p.2.2
    · rw [hFi i q p hq.2 hpq, hT.mem_upper_iff htori]
      refine Or.inr ⟨i, _, ⟨mem_univ _, ?_, ?_⟩, rfl⟩ <;>
        nlinarith [hq.2.1, hq.2.2, p.1.2.1, p.1.2.2]
  have hFc : Continuous F := by
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set (I × {y // 0 ≤ T y})) = ⋃ o, A o from
      (eq_univ_of_forall fun p => mem_iUnion.2 (hA p)).symm]
    refine (locallyFinite_of_finite A).continuousOn_iUnion (fun o => ?_) fun o => ?_
    · cases o with
      | none => exact γ.isClosed_rPlus.preimage (by fun_prop)
      | some i =>
        exact (((isCompact_univ.prod isCompact_Icc).image
          (γ.contMDiff_collarToBoundary i).continuous).isClosed).preimage (by fun_prop)
    · cases o with
      | none =>
        exact (show Continuous fun p : I × {y // 0 ≤ T y} => p.2.1 by fun_prop).continuousOn.congr
          fun p hp => if_pos hp
      | some i =>
        rw [continuousOn_iff_continuous_domRestrict]
        have hmem : ∀ p : A (some i), p.1.2.1 ∈ range (γ.collarToBoundary i) := fun p =>
          image_subset_range _ _ p.2
        let e := (isEmbedding_collarToBoundary γ i).toHomeomorph
        let q : A (some i) → Circle × ℝ := fun p => e.symm ⟨p.1.2.1, hmem p⟩
        have hq : ∀ p, γ.collarToBoundary i (q p) = p.1.2.1 := fun p =>
          congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2.1, hmem p⟩)
        have hqc : Continuous q := e.symm.continuous.comp (by fun_prop)
        have hq1 : ∀ p, (q p).2 ∈ Icc (0 : ℝ) 1 := fun p => by
          obtain ⟨q', hq', he⟩ := p.2
          rw [(γ.injective_collarToBoundary i) ((hq p).trans he.symm)]
          exact hq'.2
        refine ((γ.contMDiff_collarToBoundary i).continuous.comp
          (show Continuous fun p : A (some i) =>
            ((q p).1, (1 - (p.1.1 : ℝ)) * (q p).2 + p.1.1) by fun_prop)).congr fun p => ?_
        exact (hFi i (q p) p.1 (hq1 p) (hq p)).symm
  refine ⟨⟨fun p => ⟨F p, hF0 p⟩, hFc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => ?_,
    fun t y hy => Subtype.ext (if_pos hy)⟩
  · rcases (hT.mem_upper_iff htori).1 y.2 with h | ⟨i, q, hq, hpq⟩
    · exact if_pos h
    · show F (0, y) = y.1
      rw [hFi i q (0, y) hq.2 hpq]
      simpa using hpq
  · show ((F (1, y) : (𝓡∂ 3).boundary M) : M) ∈ γ.rPlus
    rcases (hT.mem_upper_iff htori).1 y.2 with h | ⟨i, q, hq, hpq⟩
    · simp only [F, if_pos h]
      exact h
    · rw [hFi i q (1, y) hq.2 hpq]
      exact (γ.mem_rPlus_iff i _).2 (by simp)

end IsCoordinate

/-- In a balanced manifold each component of `R₊` holds an upper edge of an annulus. -/
theorem exists_edge_mem_component (hγ : γ.IsBalanced) {x : M} (hx : x ∈ γ.rPlus) :
    ∃ i z, γ.collar i (z, 1) ∈ connectedComponentIn γ.rPlus x := by
  have : CompactSpace γ.rPlus := isCompact_iff_compactSpace.1 γ.isClosed_rPlus.isCompact
  have htori := tori_eq_empty hγ
  by_contra! hne
  set E : Set γ.rPlus := Subtype.val ⁻¹' γ.annuli
  have hE : IsCompact E := ((isCompact_annuli γ).isClosed.preimage continuous_subtype_val).isCompact
  have hdis : E ∩ connectedComponent (⟨x, hx⟩ : γ.rPlus) = ∅ := by
    refine eq_empty_of_forall_notMem fun a ⟨ha, hac⟩ => ?_
    obtain ⟨i, ⟨z, t⟩, ht, e⟩ := mem_iUnion.1 (show (a : M) ∈ γ.annuli from ha)
    obtain rfl : t = 1 := ht.2.antisymm ((γ.mem_rPlus_iff i (z, t)).1 (e ▸ a.2))
    refine hne i z ?_
    rw [connectedComponentIn_eq_image hx]
    exact ⟨a, hac, e.symm⟩
  rw [connectedComponent_eq_iInter_isClopen] at hdis
  obtain ⟨Q, hxQ, hQE⟩ : ∃ Q : Set γ.rPlus, (IsClopen Q ∧ ⟨x, hx⟩ ∈ Q) ∧ E ∩ Q = ∅ := by
    have : Nonempty {s : Set γ.rPlus // IsClopen s ∧ (⟨x, hx⟩ : γ.rPlus) ∈ s} :=
      ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨s, hs⟩ := hE.elim_directed_family_closed
      (fun s : {s : Set γ.rPlus // IsClopen s ∧ (⟨x, hx⟩ : γ.rPlus) ∈ s} => s.1)
      (fun s => s.2.1.isClosed) hdis fun s s' =>
        ⟨⟨s.1 ∩ s'.1, s.2.1.inter s'.2.1, s.2.2, s'.2.2⟩, inter_subset_left, inter_subset_right⟩
    exact ⟨s.1, s.2, hs⟩
  obtain ⟨V, hV, hVQ⟩ := isOpen_induced_iff.1 hxQ.1.isOpen
  set Q' : Set M := Subtype.val '' Q
  have hQ'c : IsClosed Q' :=
    γ.isClosed_rPlus.isClosedEmbedding_subtypeVal.isClosedMap _ hxQ.1.isClosed
  -- inside the boundary the part is open too
  have hopen : (𝓡∂ 3).boundary M ∩ (V \ (γ.annuli ∪ γ.rMinus)) = Q' := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · have hyR : y ∈ γ.rPlus := by
        rcases γ.boundary_eq.subset hy.1 with ((h | h) | h) | h
        · exact h
        · exact absurd (Or.inr h) hy.2.2
        · exact absurd h (by simp [htori])
        · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
          exact absurd (Or.inl (show γ.collar i p ∈ γ.annuli from
            mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩)) hy.2.2
      exact ⟨⟨y, hyR⟩, hVQ.subset hy.2.1, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl a.2))), hVQ.superset ha, ?_⟩
      rintro (h | h)
      · exact eq_empty_iff_forall_notMem.1 hQE a ⟨h, ha⟩
      · exact γ.disjoint_rPlus_rMinus.ne_of_mem a.2 h rfl
  have hxb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨y, hy, hya⟩ := hγ.2.2 x hxb
  have hW : IsOpen (V \ (γ.annuli ∪ γ.rMinus)) :=
    hV.sdiff ((isCompact_annuli γ).isClosed.union γ.isClosed_rMinus)
  have hcB := connectedComponentIn_subset ((𝓡∂ 3).boundary M) x
  obtain ⟨w, -, hwQ, hwn⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    Q' _ hQ'c hW.isClosed_compl
    (fun z (hz : z ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x) =>
      (em (z ∈ V \ (γ.annuli ∪ γ.rMinus))).imp (fun h => hopen.subset ⟨hcB hz, h⟩) id)
    ⟨x, mem_connectedComponentIn hxb, ⟨x, hx⟩, hxQ.2, rfl⟩
    ⟨y, hy, fun h => h.2 (Or.inl hya)⟩
  exact hwn (hopen.superset hwQ).2

end Sutured.NotTaut
