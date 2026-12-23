/-
The traces of squares on blocks.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Count.Upper.BlockSpans
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Insert

/-!
# Squares as traces on blocks

Squares inside a fibred submanifold lie in its components, each inside or disjoint.  When their
preimages in the blocks of a component are whole lines over disjoint proper arcs and miss the
lines over the ends of the arcs of the gluing, the union of those in the component is a set with
traces: its ends are free marks or inside arcs, and a point of a vertical side of each square off
`P` lies over a marked point.  So the squares become kept rectangles and the component, or the
whole manifold, is spanned through them.

## Main results

* `SkeinStructure.Guts.Blocks.hasTraces_squares`
* `SkeinStructure.Guts.exists_spans_of_traces`
* `SkeinStructure.Guts.exists_spans_univ_of_traces`
-/

open Set Topology Metric Manifold3 AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {P W : Set X}

omit [T2Space X] in
/-- A square inside a set is inside a component or misses it. -/
theorem subset_interior_or_disjoint [LocallyConnectedSpace X] {C : Set X} (q : C(I × I, X))
    (hq : range q ⊆ interior C) (x : X) :
    range q ⊆ interior (connectedComponentIn C x) ∨
      Disjoint (range q) (connectedComponentIn C x) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨y, hyq, hy⟩ := not_disjoint_iff.1 h
  intro z hz
  exact mem_interior_connectedComponentIn ((subset_component_of_mem
    (isPreconnected_range q.continuous) (hq.trans interior_subset) hyq hy) hz) (hq hz)

/-- **Squares as traces.**  Squares inside a union of blocks or outside it, whose preimages in
the blocks are whole lines over disjoint proper arcs and miss the lines over the ends of the arcs
of the gluing, have traces in the blocks. -/
theorem Blocks.hasTraces_squares (hX : IsPared P) {b k : ℕ} (B : Blocks P W b k)
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hq : ∀ j, range (q j) ⊆ interior W ∨ Disjoint (range (q j)) W)
    (hend : ∀ j t, t = 0 ∨ t = 1 → B.block (B.owner j) (B.arc j t, 0) ∉ ⋃ i, range (q i))
    (harcs : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ) :
    B.HasTraces (W ∩ ⋃ j, range (q j)) := by
  have hint : ∀ y ∈ W ∩ ⋃ j, range (q j), y ∈ interior W := fun y ⟨hy, hyq⟩ => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyq
    exact (hq j).elim (fun h => h hj) fun h => absurd hy (disjoint_left.1 h hj)
  refine ⟨inter_subset_left, fun r => ?_, fun y hy => ?_⟩
  · obtain ⟨n, γ, hγ, hd, hpre⟩ := harcs r
    refine ⟨n, γ, hγ, hd, fun i t ht => ?_, ?_⟩
    swap
    · rw [← hpre]
      exact ext fun p => ⟨fun h => h.2, fun h => ⟨B.block_mem r p, h⟩⟩
    · have hline : B.block r (γ i t, 0) ∈ ⋃ j, range (q j) := by
        show (γ i t, (0 : I)) ∈ B.block r ⁻¹' ⋃ j, range (q j)
        rw [hpre]
        exact ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, trivial⟩
      by_cases harc : B.IsArcInner r (γ i t)
      · exact Or.inr harc
      have hnot : ∀ j, B.owner j = r → ∀ u : I, B.arc j u = γ i t → u = 0 ∨ u = 1 := by
        intro j hj u hu
        by_contra h
        obtain ⟨h0, h1⟩ := not_or.1 h
        exact harc ⟨j, u, hj, h0, h1, hu⟩
      refine Or.inl ⟨by_contra fun hm => B.notMem_interior r _ (((hγ i).norm_eq_one_iff t).2 ht)
        hnot hm 0 (hint _ ⟨B.block_mem r _, hline⟩), ?_⟩
      rintro j hj ⟨u, hu⟩
      refine hend j u (hnot j hj u hu) ?_
      rwa [hj, hu]
  · have hyW := hy.1
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
    have hsub : range (q j) ⊆ interior W :=
      (hq j).resolve_right fun h => disjoint_left.1 h hj hyW
    let h : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hb : q j (0, h) ∈ TopManifold.boundary 3 X :=
      closure_minimal sdiff_subset
        (TopManifold.isClosed_boundary_of_forall_exists_chart fun v =>
          hX.isManifold.exists_halfSpace_chart v)
        ((H.mem_parabolic_iff hX j (0, h)).2 (Or.inl rfl))
    have hP : q j (0, h) ∉ P := fun hP => by
      rcases ((H.square j).2.2 (0, h)).1 hP with h' | h' <;>
        exact absurd (congrArg Subtype.val h') (by norm_num [h])
    obtain ⟨r, z, hz, s, hs⟩ := B.exists_mem_marked (hsub (mem_range_self _)) hb hP
    refine ⟨q j (0, h), ?_, mem_iUnion.2 ⟨r, (z, s), ⟨hz, trivial⟩, hs⟩⟩
    exact (isPreconnected_range (q j).continuous).subset_connectedComponentIn hj
      (fun w hw => show w ∈ W ∩ ⋃ i, range (q i) from
        ⟨interior_subset (hsub hw), mem_iUnion.2 ⟨j, hw⟩⟩) (mem_range_self _)

/-- **Squares as kept rectangles.**  Squares that have traces in blocks are kept rectangles of
blocks of the same union. -/
theorem Blocks.exists_keep_squares (hX : IsPared P) {b k : ℕ} (B : Blocks P W b k)
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hq : ∀ j, range (q j) ⊆ interior W ∨ Disjoint (range (q j)) W)
    (hend : ∀ j t, t = 0 ∨ t = 1 → B.block (B.owner j) (B.arc j t, 0) ∉ ⋃ i, range (q i))
    (harcs : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ) :
    ∃ (b' k' : ℕ) (B' : Blocks P W b' k') (keep : Finset (Fin k')),
      (∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
        B'.arc (e, o) t ∈ B'.marked (B'.owner (e, o))) ∧
      (∀ j, range (q j) ⊆ W → ∃ e ∈ keep, B'.rectangle e = range (q j)) ∧
      ∀ e ∈ keep, ∃ j, B'.rectangle e = range (q j) := by
  classical
  have hK : W ∩ ⋃ j, range (q j) = ⋃ j : {j // range (q j) ⊆ W}, range (q j) := by
    refine Subset.antisymm (fun y ⟨hy, hyq⟩ => ?_) (iUnion_subset fun j y hy =>
      ⟨j.2 hy, mem_iUnion.2 ⟨j, hy⟩⟩)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyq
    exact mem_iUnion.2 ⟨⟨j, ((hq j).resolve_right fun h =>
      disjoint_left.1 h hj hy).trans interior_subset⟩, hj⟩
  have hT : B.HasTraces (⋃ j : {j // range (q j) ⊆ W}, range (q j.1)) :=
    hK ▸ B.hasTraces_squares hX H hq hend harcs
  obtain ⟨b', k', B', keep, h1, h2, h3, -⟩ := HasTraces.exists_keep
    (Q := fun j : {j // range (q j) ⊆ W} => range (q j.1))
    (fun j => (isCompact_range (q j).continuous).isClosed)
    (fun j => isPreconnected_range (q j).continuous) (fun j => range_nonempty _)
    (fun (i j : {j // range (q j) ⊆ W}) hij => H.disjoint (i := Sum.inr i.1) (j := Sum.inr j.1)
      fun h => hij (Subtype.ext (Sum.inr_injective h))) hT
  exact ⟨b', k', B', keep, h1, fun j hj => h2 ⟨j, hj⟩, fun e he =>
    let ⟨j, hj⟩ := h3 e he; ⟨j.1, hj⟩⟩

/-- **Spanning a component from traces.**  A bundle component given as blocks in which the
squares inside the submanifold have traces is spanned through those in it by `-χ` discs, unless
it is the whole manifold and the squares number `1 - χ`. -/
theorem exists_spans_of_traces {C : Set X} (hX : IsPared P) (hC : IsFibredSubmanifold P C) {x : X}
    (hx : x ∈ C) {b k : ℕ} (B : Blocks P (connectedComponentIn C x) b k)
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hqC : ∀ j, range (q j) ⊆ interior C)
    (hend : ∀ j t, t = 0 ∨ t = 1 → B.block (B.owner j) (B.arc j t, 0) ∉ ⋃ i, range (q i))
    (harcs : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ)
    (hne : connectedComponentIn C x ≠ univ ∨ (l : ℤ) ≠ 1 - eulerCharacteristic X)
    (hpar : eulerCharacteristic ↥(connectedComponentIn C x) < 0 →
      (connectedComponentIn C x ∩ parabolic P).Nonempty) :
    ∃ E, Spans P (connectedComponentIn C x) E ∧
      (∀ j, range (q j) ⊆ connectedComponentIn C x → range (q j) ∈ E) ∧
      (E.card : ℤ) = -eulerCharacteristic ↥(connectedComponentIn C x) := by
  have := hX.connectedSpace
  have := TopManifold.IsTopologicalManifold.locallyPathConnectedSpace hX.isManifold
  obtain ⟨b', k', B', keep, h1, h2, h3⟩ := B.exists_keep_squares hX H
    (fun j => subset_interior_or_disjoint (q j) (hqC j) x) hend harcs
  exact exists_spans_of_blocks hX hC hx B' keep h1 H h2 h3 hsep hne hpar

/-- **Spanning the whole manifold from traces.**  A whole manifold given as blocks in which
squares numbering `1 - χ` have traces is spanned by the squares. -/
theorem exists_spans_univ_of_traces (hX : IsPared P) {b k : ℕ} (B : Blocks P (univ : Set X) b k)
    {l : ℕ} {q : Fin l → C(I × I, X)} (H : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hend : ∀ j t, t = 0 ∨ t = 1 → B.block (B.owner j) (B.arc j t, 0) ∉ ⋃ i, range (q i))
    (harcs : ∀ r, ∃ (n : ℕ) (γ : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ i, IsProperArc (γ i)) ∧ Pairwise (fun i i' => Disjoint (range (γ i)) (range (γ i'))) ∧
      B.block r ⁻¹' (⋃ j, range (q j)) = (⋃ i, range (γ i)) ×ˢ univ)
    (hsep : IsPreconnected (⋃ j, range (q j))ᶜ) (hl : (l : ℤ) = 1 - eulerCharacteristic X) :
    ∃ F : Finset (Set X), Spans P univ F ∧ (∀ j, range (q j) ∈ F) ∧ F.card = l := by
  obtain ⟨b', k', B', keep, h1, h2, h3⟩ :=
    B.exists_keep_squares hX H (fun _ => Or.inl (by simp)) hend harcs
  exact exists_spans_univ_of_blocks hX B' keep h1 H (fun j => h2 j (subset_univ _)) h3 hsep hl

end SkeinStructure.Guts

end
