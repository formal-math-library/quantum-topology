/-
One sectioned open set in which the third level of a body has null sockets.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Assemble
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Levels
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles

/-!
# The sectioned region of a storey body

If for each capped body of a storey of height four, whatever closed set its root and its upper
part miss can be avoided by null homotopies of small pushes of these sockets that
lift on one sheet, then one open set in the interior off `X`, with a section of the covering,
holds the body less `X` and null homotopies of pushes of all sockets of the third level, off the
body.

## Main definitions

* `DiscEmbedding.CappedBody.socketCores`: the sockets of a root.
* `DiscEmbedding.CappedBody.HasNullPushes`: pushes of these, null off a given set, with the
  segments back to them.

## Main results

* `DiscEmbedding.StoreyLevels.exists_region`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace CappedBody

variable {κ : Type} (B : CappedBody J M κ)

/-- The sockets of the root. -/
def socketCores : Set M :=
  ⋃ s, ⋃ pq, range fun t : ℝ => B.root.socket s pq ((t : ℂ), 0)

/-- Every socket of the root has a push null in `T ∖ G₀`, the segments to it lying in `T` and
meeting `G₀` only in the socket. -/
def HasNullPushes (G₀ T : Set M) : Prop :=
  ∀ s pq, ∃ w : ℂ, w ≠ 0 ∧
    (∀ (t : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, B.root.socket s pq ((t : ℂ), (r : ℂ) * w) ∈ T) ∧
    (∀ (t : ℝ), ∀ r ∈ Ioc (0 : ℝ) 1, B.root.socket s pq ((t : ℂ), (r : ℂ) * w) ∉ G₀) ∧
    IsNullIn (T \ G₀) (B.root.socket s pq) 0 1 w

theorem HasNullPushes.mono {G₀ T T' : Set M} (h : B.HasNullPushes G₀ T) (hT : T ⊆ T') :
    B.HasNullPushes G₀ T' := fun s pq => by
  obtain ⟨w, hw, hseg, hoff, hnull⟩ := h s pq
  exact ⟨w, hw, fun t r hr => hT (hseg t r hr), hoff, hnull.mono fun y hy => ⟨hT hy.1, hy.2⟩⟩

/-- The sockets are compact. -/
theorem isCompact_socketCores : IsCompact B.socketCores := by
  refine isCompact_iUnion fun s => isCompact_iUnion fun pq => ?_
  have hT := B.root.isTube_socket s pq
  have hp : Periodic (fun t : ℝ => B.root.socket s pq ((t : ℂ), 0)) 1 := fun t =>
    (hT.eq_iff _ _).2 ⟨rfl, AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩⟩
  rw [← hp.image_Icc zero_lt_one 0]
  exact isCompact_Icc.image (hT.contMDiff.continuous.comp (by fun_prop))

/-- The upper part is compact. -/
theorem isCompact_upper [Finite κ] : IsCompact B.upper :=
  (isCompact_iUnion fun h => isCompact_iUnion fun i => (B.child h).isCompact_stage i).union
    (isCompact_iUnion fun h => isCompact_iUnion fun h' => (B.cap h h').isCompact_support)

end CappedBody

namespace StoreyLevels

variable {κ : Type} [Finite κ] {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M}
  (L : StoreyLevels J X C S) [T2Space M]

omit [T2Space M] in
/-- The body is compact. -/
theorem isCompact_body : IsCompact L.body :=
  ((isCompact_iUnion fun i => L.first.isCompact_stage i).union
    (isCompact_iUnion fun h => isCompact_iUnion fun i => (L.second h).isCompact_stage i)).union
      (isCompact_iUnion fun h => isCompact_iUnion fun h' => isCompact_iUnion fun i =>
        (L.node h h').root.isCompact_stage i)

omit [Finite κ] [T2Space M] in
/-- The body lies in the interior. -/
theorem body_subset_interior : L.body ⊆ J.interior M :=
  union_subset (union_subset (iUnion_subset fun i => L.first.stage_subset_interior i)
    (iUnion_subset fun h => iUnion_subset fun i => (L.second h).stage_subset_interior i))
      (iUnion₂_subset fun h h' => iUnion_subset fun i =>
        (L.node h h').root.stage_subset_interior i)

omit [Finite κ] [T2Space M] in
/-- The sockets of a root and its upper part miss those of the other capped bodies. -/
theorem disjoint_sockets_upper {i j : Bool × Bool} (hne : i ≠ j) :
    Disjoint ((L.node i.1 i.2).socketCores ∪ (L.node i.1 i.2).upper)
      ((L.node j.1 j.2).socketCores ∪ (L.node j.1 j.2).upper) := by
  have hroot : ∀ (a : Bool × Bool), (L.node a.1 a.2).socketCores ⊆ (L.node a.1 a.2).root.stages :=
    fun a => iUnion₂_subset fun s pq => ((L.node a.1 a.2).root.socket_core_subset_bulges s pq).trans
      TubedDiscs.bulges_subset_stages
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨disjoint_left.2 fun y hy hy' => ?_,
    ((L.disjoint_upper_whole fun h => hne (h.symm : (i.1, i.2) = (j.1, j.2))).mono_right
      ((hroot i).trans subset_union_left)).symm⟩,
    (L.disjoint_upper_whole hne).mono_right
      (union_subset ((hroot j).trans subset_union_left) subset_union_right)⟩
  have h2 := (L.root_inter_root_subset hne ⟨hroot i hy, hroot j hy'⟩).1
  obtain ⟨s, pq, hpq⟩ := mem_iUnion₂.1 hy
  obtain ⟨q, hq⟩ := mem_iUnion.1 h2
  exact disjoint_left.1 (L.bulges_node i.1 i.2) ((L.node i.1 i.2).root.socket_core_subset_bulges s
    pq hpq) (Or.inr (TubedDiscs.bulges_subset_stages ((L.second i.1).socket_core_subset_bulges _ q
      hq)))

omit [Finite κ] [T2Space M] in
/-- A root misses the sockets and upper parts of the other capped bodies. -/
theorem disjoint_root_sockets_upper {i j : Bool × Bool} (hne : i ≠ j) :
    Disjoint (L.node i.1 i.2).root.stages
      ((L.node j.1 j.2).socketCores ∪ (L.node j.1 j.2).upper) := by
  refine disjoint_union_right.2 ⟨disjoint_left.2 fun y hy hy' => ?_,
    ((L.disjoint_upper_whole hne.symm).mono_right subset_union_left).symm⟩
  obtain ⟨s, pq, hpq⟩ := mem_iUnion₂.1 hy'
  have hyj := (L.node j.1 j.2).root.socket_core_subset_bulges s pq hpq
  obtain ⟨q, hq⟩ := mem_iUnion.1
    (L.root_inter_root_subset hne ⟨hy, TubedDiscs.bulges_subset_stages hyj⟩).2
  exact disjoint_left.1 (L.bulges_node j.1 j.2) hyj
    (Or.inr (TubedDiscs.bulges_subset_stages ((L.second j.1).socket_core_subset_bulges _ q hq)))

omit [Finite κ] [T2Space M] in
/-- `X` misses the sockets of the third level and what is above them. -/
theorem disjoint_sockets_upper_base (h h' : Bool) :
    Disjoint X ((L.node h h').socketCores ∪ (L.node h h').upper) := by
  refine disjoint_union_right.2 ⟨disjoint_left.2 fun y hyX hy => ?_, (L.disjoint_upper h h').symm⟩
  obtain ⟨s, pq, hpq⟩ := mem_iUnion₂.1 hy
  exact disjoint_left.1 (L.bulges_node h h') ((L.node h h').root.socket_core_subset_bulges s pq hpq)
    (Or.inl (Or.inl hyX))

/-- **The region**: one sectioned open set holds null pushes of all sockets of the third level. -/
theorem exists_region {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] [Nonempty E]
    {p : E → M} (hp : IsQuotientCoveringMap p G) (hJ : IsOpen (J.interior M)) (hX : IsClosed X)
    {s : M → E} (hs : ContinuousOn s L.body) (hps : ∀ a ∈ L.body, p (s a) = a)
    (step : ∀ h h' (Z : Set M), IsClosed Z →
      Disjoint Z ((L.node h h').socketCores ∪ (L.node h h').upper) →
      Disjoint Z (L.node h h').root.stages → ∃ K : Set E, IsCompact K ∧
        InjOn p K ∧ p '' K ⊆ J.interior M ∧ Disjoint (p '' K) Z ∧
        (∀ e ∈ K, p e ∈ L.body → p e ∈ (L.node h h').socketCores ∧ e = s (p e)) ∧
        (L.node h h').HasNullPushes L.body (p '' K)) :
    ∃ (U : Set M) (s' : M → E), IsOpen U ∧ U ⊆ J.interior M \ X ∧ L.body \ X ⊆ U ∧
      ContinuousOn s' U ∧ (∀ a ∈ U, p (s' a) = a) ∧ EqOn s' s (L.body \ X) ∧
      ∃ D : Set M, IsCompact D ∧ D ⊆ U ∧ ∀ h h', (L.node h h').HasNullPushes L.body D := by
  obtain ⟨U, s', hU, hGU, hUW, hs', hps', heq, D, hD, hDU, hnull⟩ := exists_sectioned_region hp hJ
    L.isCompact_body L.body_subset_interior hs hps hX
    (fun i : Bool × Bool => (L.node i.1 i.2).socketCores) (fun i => (L.node i.1 i.2).upper)
    (fun i => (L.node i.1 i.2).isCompact_socketCores) (fun i => (L.node i.1 i.2).isCompact_upper)
    (fun i j => L.disjoint_sockets_upper) (fun i => L.disjoint_sockets_upper_base i.1 i.2)
    (fun i => (L.node i.1 i.2).root.stages)
    (fun i _ hy => Or.inr (mem_iUnion₂.2 ⟨i.1, i.2, hy⟩))
    (fun i => (L.whole_below i.1 i.2).symm.mono (fun _ hy => Or.inl (Or.inl hy)) subset_union_left)
    (fun i j => L.disjoint_root_sockets_upper)
    (fun i T => (L.node i.1 i.2).HasNullPushes L.body T) (fun _ _ _ hT h => h.mono _ hT)
    fun i => step i.1 i.2
  exact ⟨U \ X, s', hU.sdiff hX, sdiff_subset_sdiff_left hUW, sdiff_subset_sdiff_left hGU,
    hs'.mono sdiff_subset, fun a ha => hps' a ha.1, heq.mono sdiff_subset,
    D, hD, hDU, fun h h' => hnull (h, h')⟩

end StoreyLevels

end DiscEmbedding
