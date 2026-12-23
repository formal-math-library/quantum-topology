/-
The body of three levels round one capped body of the third level.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Levels
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Sockets
import Canon.Lemmas.DiscEmbedding.Grope.ChildMeridian

/-!
# The body round one capped body of the third level

For a capped body of a storey of height four the rest of the body of three levels is closed,
meets the root in its rims alone and the circles under it in real fibres, and misses the upper
part and the sockets of the root. Hence near such a socket the body is the punctured torus of
that socket alone, so a push of the socket which dies off the body, with the segment back to it
off the body, makes all small pushes die there.

## Main definitions

* `DiscEmbedding.StoreyLevels.otherBody`: the body less one root.

## Main results

* `DiscEmbedding.StoreyLevels.body_eq_union_otherBody`, `root_stage_inter_otherBody`,
  `disjoint_upper_otherBody`, `meetsInRealFibres_otherBody`: how it lies to the capped body.
* `DiscEmbedding.StoreyLevels.exists_flat_socket_body`: flatness.
* `DiscEmbedding.StoreyLevels.eventually_isNullIn_socket`: one null push gives all small ones.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}
  (L : StoreyLevels J X C S)

/-- The body less the root of one capped body. -/
def otherBody (h h' : Bool) : Set M :=
  L.first.stages ∪ (L.second h).stages ∪ (L.second (!h)).stages ∪
    ((L.node h (!h')).root.stages ∪ ⋃ d', (L.node (!h) d').root.stages)

/-- The body is the root and the rest. -/
theorem body_eq_union_otherBody (h h' : Bool) :
    L.body = (L.node h h').root.stages ∪ L.otherBody h h' := by
  refine Subset.antisymm ?_ ?_
  · rintro y ((hy | hy) | hy)
    · exact Or.inr (Or.inl (Or.inl (Or.inl hy)))
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hy
      obtain rfl | hd' := eq_or_ne d h
      · exact Or.inr (Or.inl (Or.inl (Or.inr hd)))
      · obtain rfl : d = !h := Bool.eq_not.2 hd'
        exact Or.inr (Or.inl (Or.inr hd))
    · obtain ⟨d, d', hd⟩ := mem_iUnion₂.1 hy
      obtain rfl | hd₁ := eq_or_ne d h
      · obtain rfl | hd₂ := eq_or_ne d' h'
        · exact Or.inl hd
        · obtain rfl : d' = !h' := Bool.eq_not.2 hd₂
          exact Or.inr (Or.inr (Or.inl hd))
      · obtain rfl : d = !h := Bool.eq_not.2 hd₁
        exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨d', hd⟩)))
  · rintro y (hy | ((hy | hy) | hy) | hy | hy)
    exacts [Or.inr (mem_iUnion₂.2 ⟨h, h', hy⟩), Or.inl (Or.inl hy),
      Or.inl (Or.inr (mem_iUnion.2 ⟨h, hy⟩)), Or.inl (Or.inr (mem_iUnion.2 ⟨!h, hy⟩)),
      Or.inr (mem_iUnion₂.2 ⟨h, !h', hy⟩), Or.inr (mem_iUnion.2 ⟨!h, hy⟩)]

/-- The rest is closed. -/
theorem isClosed_otherBody [T2Space M] [Finite κ] (h h' : Bool) : IsClosed (L.otherBody h h') :=
  ((L.first.isClosed_stages.union (L.second h).isClosed_stages).union
    (L.second (!h)).isClosed_stages).union ((L.node h (!h')).root.isClosed_stages.union
      (isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages))

/-- A root meets the rest in what is below it. -/
theorem root_inter_otherBody_subset (h h' : Bool) :
    (L.node h h').root.stages ∩ L.otherBody h h' ⊆ X ∪ L.first.stages ∪ (L.second h).stages := by
  rintro y ⟨hy, ((hm | hm) | hm) | hm | hm⟩
  · exact Or.inl (Or.inr hm)
  · exact Or.inr hm
  · exact absurd (Or.inr hm) (disjoint_left.1 (L.whole_below h h') (Or.inl hy))
  · exact Or.inr (L.whole_inter h h' ⟨Or.inl hy, Or.inl hm⟩)
  · obtain ⟨d', hd⟩ := mem_iUnion.1 hm
    exact absurd (Or.inl hd) (disjoint_left.1 (L.whole_other h h' d') (Or.inl hy))

/-- **A stage of a root meets the rest in its rim alone.** -/
theorem root_stage_inter_otherBody (h h' : Bool) (i : {pq // pq ∈ (L.second h).pairs}) :
    (L.node h h').root.stage i ∩ L.otherBody h h' ⊆ (L.node h h').root.rim i := fun y hy =>
  ((L.node h h').root.stage_inter_eq_rim (L.attachedTo_node h h') (fun _ hpq =>
    (L.bulges_node h h').mono_left fun _ hz => mem_iUnion₂.2 ⟨_, hpq, hz⟩) i).subset
      ⟨hy.1, L.root_inter_otherBody_subset h h' ⟨mem_iUnion.2 ⟨i, hy.1⟩, hy.2⟩⟩

/-- **The upper part misses the rest.** -/
theorem disjoint_upper_otherBody (h h' : Bool) :
    Disjoint (L.node h h').upper (L.otherBody h h') := by
  refine disjoint_left.2 fun y hy => ?_
  rintro (((hm | hm) | hm) | hm | hm)
  · exact disjoint_left.1 (L.upper_below h h') hy (Or.inl (Or.inr hm))
  · exact disjoint_left.1 (L.upper_below h h') hy (Or.inr hm)
  · exact disjoint_left.1 (L.whole_below h h') (Or.inr hy) (Or.inr hm)
  · exact disjoint_left.1 (L.disjoint_upper_whole (h := h) (h' := h') (d := h) (d' := !h')
      (by simp)) hy (Or.inl hm)
  · obtain ⟨d', hd⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (L.whole_other h h' d') (Or.inr hy) (Or.inl hd)

/-- The sockets of a root miss the rest. -/
theorem socket_notMem_otherBody (h h' s : Bool) (pq : {pq // pq ∈ (L.node h h').root.pairs})
    (t : ℝ) : (L.node h h').root.socket s pq ((t : ℂ), 0) ∉ L.otherBody h h' := fun hm =>
  disjoint_left.1 (L.bulges_node h h')
    ((L.node h h').root.socket_core_subset_bulges s pq ⟨t, rfl⟩)
    (L.root_inter_otherBody_subset h h' ⟨TubedDiscs.bulges_subset_stages
      ((L.node h h').root.socket_core_subset_bulges s pq ⟨t, rfl⟩), hm⟩)

variable [T2Space M] [Finite κ]

/-- **The circles under a root meet the rest in real fibres.** -/
theorem meetsInRealFibres_otherBody [CompleteSpace EM] [IsManifold J ∞ M] (h h' : Bool)
    (q : {pq // pq ∈ (L.second h).pairs}) :
    MeetsInRealFibres ((L.second h).socket (!h') q) (L.otherBody h h') := by
  set A := L.first.stages ∪ (L.second (!h)).stages ∪ ⋃ d', (L.node (!h) d').root.stages
  have hA : IsClosed A := (L.first.isClosed_stages.union (L.second (!h)).isClosed_stages).union
    (isClosed_iUnion_of_finite fun d' => (L.node (!h) d').root.isClosed_stages)
  have hcore : ∀ t : ℝ, (L.second h).socket (!h') q ((t : ℂ), 0) ∉ A := fun t hm => by
    have hb := (L.second h).socket_core_subset_bulges (!h') q ⟨t, rfl⟩
    have hs := TubedDiscs.bulges_subset_stages hb
    have hno := disjoint_left.1 (L.bulges_second h) hb
    rcases hm with (hm | hm) | hm
    · exact hno (Or.inr hm)
    · cases h
      exacts [hno (Or.inr (L.second_inter ⟨hs, hm⟩)), hno (Or.inr (L.second_inter ⟨hm, hs⟩))]
    · obtain ⟨d', hd⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (L.whole_below (!h) d') (Or.inl hd)
        (Or.inr (by rwa [Bool.not_not]))
  obtain ⟨δ, hδ, hout⟩ := ((L.second h).isTube_socket (!h') q).exists_forall_of_eventually
    (Q := fun y _ _ => y ∉ A) fun x =>
      (((L.second h).isTube_socket (!h') q).contMDiff.continuous.continuousAt
        (x := ((x : ℂ), 0))).eventually_mem (hA.isOpen_compl.mem_nhds (hcore x))
  obtain ⟨δ', hδ', hflat⟩ := (L.second h).exists_flat_socket (!h') q
  have hav : MeetsInRealFibres ((L.second h).socket (!h') q) A :=
    ⟨δ, hδ, fun z w hz hw hm => absurd hm (hout z w hz hw)⟩
  refine ((hav.union (show MeetsInRealFibres _ (L.second h).stages from
    ⟨δ', hδ', fun z w hz hw hm => by simp [hflat z w hz hw hm]⟩)).union
    ((L.second h).meetsInRealFibres_socket_child (!(!h')) (!h') (L.node h (!h')).root
      (L.attachedTo_node h (!h'))
      (fun _ hpq => (L.bulges_node h (!h')).mono_left fun _ hz => mem_iUnion₂.2 ⟨_, hpq, hz⟩)
      (L.hasCollar_node h (!h')) subset_union_right q)).mono ?_
  rintro y (((hy | hy) | hy) | hy | hy)
  exacts [Or.inl (Or.inl (Or.inl (Or.inl hy))), Or.inl (Or.inr hy),
    Or.inl (Or.inl (Or.inl (Or.inr hy))), Or.inr hy, Or.inl (Or.inl (Or.inr hy))]

/-- **The body is flat at the sockets of the third level.** -/
theorem exists_flat_socket_body (h h' s : Bool) (pq : {pq // pq ∈ (L.node h h').root.pairs}) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      (L.node h h').root.socket s pq (z, w) ∈ L.body → w = 0 := by
  obtain ⟨δ₁, hδ₁, hflat⟩ := (L.node h h').root.exists_flat_socket s pq
  obtain ⟨δ₂, hδ₂, hout⟩ := ((L.node h h').root.isTube_socket s pq).exists_forall_of_eventually
    (Q := fun y _ _ => y ∉ L.otherBody h h') fun x =>
      (((L.node h h').root.isTube_socket s pq).contMDiff.continuous.continuousAt
        (x := ((x : ℂ), 0))).eventually_mem
          ((L.isClosed_otherBody h h').isOpen_compl.mem_nhds
            (L.socket_notMem_otherBody h h' s pq x))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z w hz hw hm => ?_⟩
  rcases (L.body_eq_union_otherBody h h').subset hm with hm | hm
  · exact hflat z w (hz.trans_le (min_le_left _ _)) (hw.trans_le (min_le_left _ _)) hm
  · exact absurd hm (hout z w (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)))

/-- **One null push gives all small ones**, off the body. -/
theorem eventually_isNullIn_socket {U : Set M} (hU : IsOpen U) (hLU : L.body \ X ⊆ U)
    (h h' s : Bool) (pq : {pq // pq ∈ (L.node h h').root.pairs}) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hseg : ∀ t : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      (L.node h h').root.socket s pq ((t : ℂ), (r : ℂ) * w₀) ∈ U \ L.body)
    (hnull : IsNullIn (U \ L.body) ((L.node h h').root.socket s pq) 0 1 w₀) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), IsNullIn (U \ L.body) ((L.node h h').root.socket s pq) 0 1 w := by
  refine ((L.node h h').root.isTube_socket s pq).eventually_isNullIn_push hU (fun x => hLU ⟨?_, ?_⟩)
    (L.exists_flat_socket_body h h' s pq) hw₀ hseg hnull
  · exact Or.inr (mem_iUnion₂.2 ⟨h, h', TubedDiscs.bulges_subset_stages
      ((L.node h h').root.socket_core_subset_bulges s pq ⟨x, rfl⟩)⟩)
  · exact fun hX => disjoint_left.1 (L.bulges_node h h')
      ((L.node h h').root.socket_core_subset_bulges s pq ⟨x, rfl⟩) (Or.inl (Or.inl hX))

end StoreyLevels

end DiscEmbedding
