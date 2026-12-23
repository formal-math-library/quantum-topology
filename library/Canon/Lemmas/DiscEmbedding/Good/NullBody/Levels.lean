/-
The levels of a storey of height four.
-/
import Canon.Lemmas.DiscEmbedding.Good.CappedBody.OfStorey
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Split

/-!
# The levels of a storey of height four

A storey of height four is a body of three levels — first stages, two families of second stages
on their sockets, four families of third stages on the sockets of these — and four capped bodies
on the third stages. The body is closed and meets what the storey is built on in the circles, the
upper part of a capped body meets the body in the sockets of its root alone, and two capped bodies
meet only where their roots do, in their rims.

## Main definitions

* `DiscEmbedding.CappedBody.whole`: all of a capped body.
* `DiscEmbedding.StoreyLevels`: the levels, with the ways they may meet.
* `DiscEmbedding.StoreyLevels.body`: the three levels.

## Main results

* `DiscEmbedding.IsStorey.exists_storeyLevels`: storeys of height four have levels.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- All of a capped body. -/
def CappedBody.whole {κ : Type} (B : CappedBody J M κ) : Set M := B.root.stages ∪ B.upper

/-- **The levels of a storey** `S` of height four on the circles `C` in `X`: two levels of stages,
and capped bodies whose roots are the third level. The half `h = false` is the socket `true`. -/
structure StoreyLevels (J : ModelWithCorners ℝ EM HM) {κ : Type} (X : Set M)
    (C : κ → ℂ × ℂ → M) (S : Set M) where
  /-- The first stages. -/
  first : TubedDiscs J M κ
  /-- The second stages, on the sockets of either side. -/
  second : Bool → TubedDiscs J M {pq // pq ∈ first.pairs}
  /-- The capped bodies, on the sockets of either side of the second stages. -/
  node : ∀ h, Bool → CappedBody J M {pq // pq ∈ (second h).pairs}
  /-- The first stages leave the circles. -/
  hasCollar_first : ∀ i, first.HasCollar i (C i)
  /-- The second stages leave their sockets. -/
  hasCollar_second : ∀ h pq, (second h).HasCollar pq (first.socket (!h) pq)
  /-- The roots leave their sockets. -/
  hasCollar_node : ∀ h h' pq, (node h h').root.HasCollar pq ((second h).socket (!h') pq)
  /-- The first stages are attached to what the storey is built on. -/
  attachedTo_first : first.StagesAttachedTo X
  /-- The second stages are attached to what is below them. -/
  attachedTo_second : ∀ h, (second h).StagesAttachedTo (X ∪ first.stages)
  /-- The roots are attached to what is below them. -/
  attachedTo_node : ∀ h h', (node h h').root.StagesAttachedTo (X ∪ first.stages ∪ (second h).stages)
  /-- The first tubes and tori miss `X`. -/
  bulges_first : Disjoint first.bulges X
  /-- The second tubes and tori miss what is below them. -/
  bulges_second : ∀ h, Disjoint (second h).bulges (X ∪ first.stages)
  /-- The tubes and tori of the roots miss what is below them. -/
  bulges_node : ∀ h h',
    Disjoint (node h h').root.bulges (X ∪ first.stages ∪ (second h).stages)
  /-- The second stages of the two sides meet only in the first stages. -/
  second_inter : (second false).stages ∩ (second true).stages ⊆ first.stages
  /-- The upper part of a capped body misses what is below its root. -/
  upper_below : ∀ h h', Disjoint (node h h').upper (X ∪ first.stages ∪ (second h).stages)
  /-- A capped body misses what is below its side and the second stages of the other. -/
  whole_below : ∀ h h', Disjoint (node h h').whole (X ∪ first.stages ∪ (second (!h)).stages)
  /-- Capped bodies of different sides are disjoint. -/
  whole_other : ∀ h h' d', Disjoint (node h h').whole (node (!h) d').whole
  /-- The capped bodies of one side meet only in its second stages. -/
  whole_inter : ∀ h h', (node h h').whole ∩ (node h (!h')).whole ⊆ (second h).stages
  /-- The first stages lie in the storey. -/
  first_subset : first.stages ⊆ S
  /-- The second stages lie in the storey. -/
  second_subset : ∀ h, (second h).stages ⊆ S
  /-- The capped bodies lie in the storey. -/
  whole_subset : ∀ h h', (node h h').whole ⊆ S
  /-- The first discs cross only themselves. -/
  self_first : ∀ pq ∈ first.pairs, pq.1.1 = pq.2.1
  /-- The second discs cross only themselves. -/
  self_second : ∀ h, ∀ pq ∈ (second h).pairs, pq.1.1 = pq.2.1
  /-- The discs of the roots cross only themselves. -/
  self_node : ∀ h h', ∀ pq ∈ (node h h').root.pairs, pq.1.1 = pq.2.1
  /-- The caps are balanced. -/
  cap_balanced : ∀ h h' d d', ((node h h').cap d d').IsBalancedSelf

/-- **A storey of height four has levels.** -/
theorem IsStorey.exists_storeyLevels [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {X : Set M} {κ : Type} {C : κ → ℂ × ℂ → M}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C 4 P S) :
    Nonempty (StoreyLevels J X C S) := by
  obtain ⟨T, part, hX, hC, hoff, hsub, hbase, hpartX, hmeet, hTS, hpartS, hself⟩ :=
    h.exists_split
  choose base P₁ hpart hle using hsub
  choose second part₂ hsX hsC hsoff hsub₂ hbase₂ hp₂X hmeet₂ hsecS hp₂S hself₂ using
    fun d => (hpart d).exists_split
  choose base₂ P₂ hpart₂ hle₂ using hsub₂
  choose node hnX hnC hnoff hnself hrootS hchildS hcapS hbal _ using
    fun d e => (hpart₂ d e).exists_cappedBody
  have hupS : ∀ d e, (node d e).upper ⊆ part₂ d e := fun d e =>
    union_subset (iUnion_subset (hchildS d e)) (iUnion₂_subset (hcapS d e))
  have hnoff' : ∀ d e, Disjoint (node d e).root.bulges (base₂ d e) := fun d e =>
    disjoint_iUnion₂_left.2 (hnoff d e)
  -- on the base the upper part could only lie on the circles of the root
  have hupX : ∀ d e, Disjoint (node d e).upper (base₂ d e) := fun d e => by
    refine disjoint_left.2 fun y hy hyb => ?_
    obtain ⟨q, hq⟩ := mem_iUnion.1 ((hpart₂ d e).inter_eq_cores.subset ⟨hupS d e hy, hyb⟩)
    rw [← (hnC d e q).rim_eq] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have hr : (node d e).root.toFun q (x, 0) ∈ (node d e).root.stages :=
      mem_iUnion.2 ⟨q, Or.inl
        ⟨x, (node d e).root.mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx), rfl⟩⟩
    obtain ⟨s, hs⟩ := mem_iUnion.1 ((node d e).upper_inter_root_subset ⟨hy, hr⟩)
    obtain ⟨pq, hpq⟩ := mem_iUnion.1 hs
    exact disjoint_left.1 (hnoff' d e) ((node d e).root.socket_core_subset_bulges s pq hpq) hyb
  have hwhole : ∀ d e, (node d e).whole ⊆ part₂ d e := fun d e =>
    union_subset (hrootS d e) (hupS d e)
  have hbelow : ∀ d, X ∪ T.stages ∪ (second d).stages ⊆ base d ∪ (second d).stages := fun d =>
    union_subset_union_left _ (hle d)
  refine ⟨{
    first := T
    second := second
    node := node
    hasCollar_first := hC
    hasCollar_second := hsC
    hasCollar_node := hnC
    attachedTo_first := hX
    attachedTo_second := fun d i x hx => ⟨fun hy => (hsX d i x hx).1 (hle d hy), fun h1 => ?_⟩
    attachedTo_node := fun d e i x hx =>
      ⟨fun hy => (hnX d e i x hx).1 (hle₂ d e (hbelow d hy)), fun h1 => ?_⟩
    bulges_first := hoff
    bulges_second := fun d => (hsoff d).mono_right (hle d)
    bulges_node := fun d e => (hnoff' d e).mono_right ((hbelow d).trans (hle₂ d e))
    second_inter := fun y hy => hmeet false ⟨hsecS false hy.1, hsecS true hy.2⟩
    upper_below := fun d e => (hupX d e).mono_right ((hbelow d).trans (hle₂ d e))
    whole_below := fun d e => disjoint_left.2 fun y hy hy' => ?_
    whole_other := fun d e d' => disjoint_left.2 fun y hy hy' => ?_
    whole_inter := fun d e y hy => hmeet₂ d e ⟨hwhole d e hy.1, hwhole d (!e) hy.2⟩
    first_subset := hTS
    second_subset := fun d => (hsecS d).trans (hpartS d)
    whole_subset := fun d e => (hwhole d e).trans ((hp₂S d e).trans (hpartS d))
    self_first := hself
    self_second := hself₂
    self_node := hnself
    cap_balanced := hbal }⟩
  · obtain ⟨t, ht⟩ := (hsC d i).rim_eq.subset ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
    exact Or.inr (TubedDiscs.bulges_subset_stages (T.socket_core_subset_bulges _ i ⟨t, ht⟩))
  · obtain ⟨t, ht⟩ := (hnC d e i).rim_eq.subset ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
    exact Or.inr (TubedDiscs.bulges_subset_stages
      ((second d).socket_core_subset_bulges _ i ⟨t, ht⟩))
  · have h1 := hwhole d e hy
    rcases hy' with hy' | hy'
    · exact disjoint_left.1 (hp₂X d e) h1 (hle d hy')
    · exact disjoint_left.1 (hp₂X d e) h1
        (hle d (Or.inr (hmeet d ⟨hp₂S d e h1, hsecS (!d) hy'⟩)))
  · have h1 := hwhole d e hy
    exact disjoint_left.1 (hp₂X d e) h1
      (hle d (Or.inr (hmeet d ⟨hp₂S d e h1, hp₂S (!d) d' (hwhole (!d) d' hy')⟩)))

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M} (L : StoreyLevels J X C S)

/-- The body of three levels. -/
def body : Set M :=
  L.first.stages ∪ (⋃ h, (L.second h).stages) ∪ ⋃ h, ⋃ h', (L.node h h').root.stages

/-- The body is closed. -/
theorem isClosed_body [T2Space M] [Finite κ] : IsClosed L.body :=
  (L.first.isClosed_stages.union (isClosed_iUnion_of_finite fun h => (L.second h).isClosed_stages)
    ).union (isClosed_iUnion_of_finite fun h => isClosed_iUnion_of_finite fun h' =>
      (L.node h h').root.isClosed_stages)

/-- The body lies in the storey. -/
theorem body_subset : L.body ⊆ S :=
  union_subset (union_subset L.first_subset (iUnion_subset L.second_subset))
    (iUnion₂_subset fun h h' => subset_union_left.trans (L.whole_subset h h'))

/-- A second stage meets what is below it in the socket lines alone. -/
theorem second_inter_subset (h : Bool) : (L.second h).stages ∩ (X ∪ L.first.stages) ⊆
    ⋃ pq, range fun t : ℝ => L.first.socket (!h) pq ((t : ℂ), 0) := fun y hy => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((L.second h).stages_inter_subset (L.attachedTo_second h)
    (L.bulges_second h) hy)
  exact mem_iUnion.2 ⟨i, (L.hasCollar_second h i).rim_eq ▸ hi⟩

/-- A root meets what is below it in the socket lines alone. -/
theorem root_inter_subset (h h' : Bool) :
    (L.node h h').root.stages ∩ (X ∪ L.first.stages ∪ (L.second h).stages) ⊆
      ⋃ pq, range fun t : ℝ => (L.second h).socket (!h') pq ((t : ℂ), 0) := fun y hy => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((L.node h h').root.stages_inter_subset (L.attachedTo_node h h')
    (L.bulges_node h h') hy)
  exact mem_iUnion.2 ⟨i, (L.hasCollar_node h h' i).rim_eq ▸ hi⟩

/-- Roots of different capped bodies meet in their rims alone. -/
theorem root_inter_root_subset {h h' d d' : Bool} (hne : (h, h') ≠ (d, d')) :
    (L.node h h').root.stages ∩ (L.node d d').root.stages ⊆
      (⋃ pq, range fun t : ℝ => (L.second h).socket (!h') pq ((t : ℂ), 0)) ∩
        ⋃ pq, range fun t : ℝ => (L.second d).socket (!d') pq ((t : ℂ), 0) := by
  rintro y ⟨hy, hy'⟩
  rcases eq_or_ne d h with rfl | hd
  · obtain rfl : d' = !h' := Bool.eq_not.2 fun he => hne (by rw [he])
    have hs := L.whole_inter d h' ⟨Or.inl hy, Or.inl hy'⟩
    exact ⟨L.root_inter_subset d h' ⟨hy, Or.inr hs⟩,
      L.root_inter_subset d (!h') ⟨hy', Or.inr hs⟩⟩
  · obtain rfl : d = !h := Bool.eq_not.2 hd
    exact absurd (Or.inl hy') (disjoint_left.1 (L.whole_other h h' d') (Or.inl hy))

/-- **The upper part of a capped body misses the other capped bodies.** -/
theorem disjoint_upper_whole {h h' d d' : Bool} (hne : (h, h') ≠ (d, d')) :
    Disjoint (L.node h h').upper (L.node d d').whole := by
  refine disjoint_left.2 fun y hy hy' => ?_
  rcases eq_or_ne d h with rfl | hd
  · obtain rfl : d' = !h' := Bool.eq_not.2 fun he => hne (by rw [he])
    exact disjoint_left.1 (L.upper_below d h') hy (Or.inr (L.whole_inter d h' ⟨Or.inr hy, hy'⟩))
  · obtain rfl : d = !h := Bool.eq_not.2 hd
    exact disjoint_left.1 (L.whole_other h h' d') (Or.inr hy) hy'

/-- The upper part of a capped body misses `X`. -/
theorem disjoint_upper (h h' : Bool) : Disjoint (L.node h h').upper X :=
  (L.upper_below h h').mono_right fun _ hy => Or.inl (Or.inl hy)

end StoreyLevels

end DiscEmbedding
