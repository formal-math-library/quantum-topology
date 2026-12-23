/-
The body of a storey of height four lifts.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Cores
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Levels

/-!
# The body of three levels lifts

A cap bounds the socket line it leaves and the rim of a stage dies with the lines of the stage.
So, from the caps downwards, all loops of the stages of the body of a storey of height four die in
the manifold. The stages over one circle hang together along socket lines, which are path
connected, so they make a piece whose loops die. The body is the disjoint union of these finitely
many pieces and has a continuous section of every covering.

## Main definitions

* `DiscEmbedding.StoreyLevels.branch`: a second stage with the roots on it.
* `DiscEmbedding.StoreyLevels.component`: the part of the body over one circle.

## Main results

* `DiscEmbedding.CappedBody.loopNullPiece_root_stage`, `StoreyLevels.loopNullPiece_branch`,
  `StoreyLevels.loopNullPiece_component`: their loops die.
* `DiscEmbedding.StoreyLevels.exists_section_body`: the body lifts.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable [T2Space M] {ι : Type*} {T : TubedDiscs J M ι}

/-- **A stage whose socket lines die** has loops that die. -/
theorem loopNullPiece_stage_of_socket (i : ι)
    (h : ∀ pq : {pq // pq ∈ T.pairs}, pq.1.1.1 = i → ∀ (s : Bool) (x : ↥(univ : Set M))
      (γ : Path x x), (∀ t : I, (γ t : M) = T.socket s pq (((t : ℝ) : ℂ), 0)) →
        γ.Homotopic (Path.refl x)) :
    LoopNullPiece (Subtype.val ⁻¹' T.stage i : Set ↥(univ : Set M)) := by
  refine T.loopNullPiece_stage (exists_nhds_univ_loops_null M J) i (subset_univ _)
    fun pq hpq hi x γ w hw hγ => ?_
  obtain ⟨s, rfl⟩ : ∃ s : Bool, w = if s then 1 else Complex.I :=
    hw.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  refine h ⟨pq, hpq⟩ hi s x γ fun t => ?_
  rw [hγ t, T.socket_core_apply]
  refine ((T.isTube_torus pq hpq).eq_iff _ _).2 ⟨rfl, mem_gaussLattice.2 ?_⟩
  cases s <;> exact ⟨⟨1, by simp; ring⟩, 1, by simp; ring⟩

omit [T2Space M] in
/-- **A socket line bounded by a disc dies.** -/
theorem socket_null_of_disc {κ : Type*} {D : PlumbedDiscs J M κ} {k : κ} {s : Bool}
    {pq : {pq // pq ∈ T.pairs}} (hC : D.HasCollar k (T.socket s pq)) (x : ↥(univ : Set M))
    (γ : Path x x) (hγ : ∀ t : I, (γ t : M) = T.socket s pq (((t : ℝ) : ℂ), 0)) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨η, hη, hC⟩ := hC
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let f : C(↥(closedBall (0 : ℂ) 1), ↥(univ : Set M)) :=
    ⟨fun y => ⟨D.toFun k (y.1, 0), mem_univ _⟩,
      ((D.contMDiffOn k).continuousOn.comp_continuous (by fun_prop) fun y =>
        ⟨closedBall_subset_ball one_lt_two y.2, mem_ball_self D.radius_pos⟩).subtype_mk _⟩
  refine homotopic_refl_of_map_null f (fun u l => ?_) γ
    (L := fun t => ⟨collarPoint t 0, by
      rw [mem_closedBall_zero_iff, norm_collarPoint _ zero_le_one, sub_zero]⟩) ?_ ?_
    fun t => Subtype.ext ?_
  · exact (SimplyConnectedSpace.paths_homotopic l (Path.refl u)).map f
  · refine Continuous.subtype_mk ?_ _
    unfold collarPoint
    fun_prop
  · exact Subtype.ext (by simpa using collarPoint_add_int 0 0 1)
  · exact (hγ t).trans (hC t 0 0 (by simpa using hη) (by simpa using hη)).symm

/-- A stage with stages whose loops die on all its sockets has loops that die. -/
theorem loopNullPiece_stage_of_stages (i : ι) {U : Bool → TubedDiscs J M {pq // pq ∈ T.pairs}}
    (hU : ∀ h pq, (U h).HasCollar pq (T.socket (!h) pq))
    (hnull : ∀ h pq, pq.1.1.1 = i →
      LoopNullPiece (Subtype.val ⁻¹' (U h).stage pq : Set ↥(univ : Set M))) :
    LoopNullPiece (Subtype.val ⁻¹' T.stage i : Set ↥(univ : Set M)) := by
  refine T.loopNullPiece_stage_of_socket i fun pq hi s x γ hγ => ?_
  have hline : ∀ t, γ t ∈ (Subtype.val ⁻¹' (U (!s)).stage pq : Set ↥(univ : Set M)) := fun t => by
    have hr : (γ t : M) ∈ (U (!s)).rim pq :=
      (hU (!s) pq).rim_eq ▸ ⟨(t : ℝ), by rw [Bool.not_not, hγ t]⟩
    obtain ⟨y, hy, he⟩ := hr
    exact Or.inl ⟨y, (U (!s)).mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hy), he⟩
  exact (hnull _ pq hi).homotopic hline fun _ => by simpa using hline 0

/-- **A stage with pieces hung on its sockets**, which meet it in the socket lines and one
another in it, is a piece. -/
theorem loopNullPiece_stage_union (i : ι)
    (hT : LoopNullPiece (Subtype.val ⁻¹' T.stage i : Set ↥(univ : Set M)))
    {K : Bool × {pq // pq ∈ T.pairs} → Set M}
    (hK : ∀ a, a.2.1.1.1 = i → LoopNullPiece (Subtype.val ⁻¹' K a : Set ↥(univ : Set M)))
    (hline : ∀ a, (range fun t : ℝ => T.socket (!a.1) a.2 ((t : ℂ), 0)) ⊆ K a)
    (hmeet : ∀ a, a.2.1.1.1 = i →
      K a ∩ T.stage i ⊆ range fun t : ℝ => T.socket (!a.1) a.2 ((t : ℂ), 0))
    (hpair : ∀ a b, a ≠ b → a.2.1.1.1 = i → b.2.1.1.1 = i → K a ∩ K b ⊆ T.stage i) :
    LoopNullPiece (Subtype.val ⁻¹' (T.stage i ∪
      ⋃ a : {a : Bool × {pq // pq ∈ T.pairs} // a.2.1.1.1 = i}, K a.1) :
        Set ↥(univ : Set M)) := by
  classical
  set ch := {a : Bool × {pq // pq ∈ T.pairs} // a.2.1.1.1 = i}
  have hall : ∀ s : Finset ch,
      LoopNullPiece (Subtype.val ⁻¹' (T.stage i ∪ ⋃ a ∈ s, K a.1) : Set ↥(univ : Set M)) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using hT
    | insert a s has ih =>
      rw [Finset.set_biUnion_insert, union_left_comm, union_comm, preimage_union]
      refine ih.union (exists_nhds_univ_loops_null M J) (hK a.1 a.2) ?_
      have hcore : IsPathConnected (range fun t : ℝ => T.socket (!a.1.1) a.1.2 ((t : ℂ), 0)) :=
        isPathConnected_range ((T.isTube_socket _ a.1.2).contMDiff.continuous.comp (by fun_prop))
      convert hcore.preimage_coe (subset_univ _) using 1
      rw [← preimage_inter]
      refine congrArg _ (Subset.antisymm ?_ fun y hy => ?_)
      · rintro y ⟨hy | hy, hya⟩
        · exact hmeet a.1 a.2 ⟨hya, hy⟩
        · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
          refine hmeet a.1 a.2 ⟨hya, hpair a.1 b.1 (fun e => has ?_) a.2 b.2 ⟨hya, hyb⟩⟩
          exact (Subtype.ext e : a = b) ▸ hb
      · refine ⟨Or.inl ?_, hline a.1 hy⟩
        have h1 := (T.core_socket_subset _ a.1.2 hy).1
        exact T.mem_stage_iff.2 (Or.inr ⟨a.1.2.1, a.1.2.2, a.2, Or.inr h1⟩)
  have := Fintype.ofFinite ch
  simpa using hall Finset.univ

end TubedDiscs

namespace CappedBody

variable [T2Space M] {κ : Type} (B : CappedBody J M κ)

/-- **The loops of a child stage die**: the caps bound its socket lines. -/
theorem loopNullPiece_child_stage (h : Bool) (q : {pq // pq ∈ B.root.pairs}) :
    LoopNullPiece (Subtype.val ⁻¹' (B.child h).stage q : Set ↥(univ : Set M)) :=
  TubedDiscs.loopNullPiece_stage_of_socket q fun pq _ s x γ hγ =>
    TubedDiscs.socket_null_of_disc (D := B.cap h (!s))
      (by simpa using B.hasCollar_cap h (!s) pq) x γ hγ

/-- **The loops of a root stage die**: the children carry its socket lines. -/
theorem loopNullPiece_root_stage (i : κ) :
    LoopNullPiece (Subtype.val ⁻¹' B.root.stage i : Set ↥(univ : Set M)) :=
  TubedDiscs.loopNullPiece_stage_of_stages i B.hasCollar_child
    fun h pq _ => B.loopNullPiece_child_stage h pq

end CappedBody

namespace StoreyLevels

variable {κ : Type} {X : Set M} {C : κ → ℂ × ℂ → M} {S : Set M} (L : StoreyLevels J X C S)

/-- A second stage with the roots on its sockets. -/
def branch (a : Bool × {pq // pq ∈ L.first.pairs}) : Set M :=
  (L.second a.1).stage a.2 ∪
    ⋃ b : {b : Bool × {pq // pq ∈ (L.second a.1).pairs} // b.2.1.1.1 = a.2},
      (L.node a.1 b.1.1).root.stage b.1.2

/-- The part of the body over one circle. -/
def component (k : κ) : Set M :=
  L.first.stage k ∪
    ⋃ a : {a : Bool × {pq // pq ∈ L.first.pairs} // a.2.1.1.1 = k}, L.branch a.1

/-- The body is the union of its components. -/
theorem iUnion_component : ⋃ k, L.component k = L.body := by
  refine Subset.antisymm (iUnion_subset fun k => ?_) ?_
  · rintro y (hy | hy)
    · exact Or.inl (Or.inl (mem_iUnion.2 ⟨k, hy⟩))
    · obtain ⟨⟨⟨h, q⟩, _⟩, hy | hy⟩ := mem_iUnion.1 hy
      · exact Or.inl (Or.inr (mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨q, hy⟩⟩))
      · obtain ⟨⟨⟨h', b⟩, _⟩, hy⟩ := mem_iUnion.1 hy
        exact Or.inr (mem_iUnion₂.2 ⟨h, h', mem_iUnion.2 ⟨b, hy⟩⟩)
  · rintro y ((hy | hy) | hy)
    · obtain ⟨k, hy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨k, Or.inl hy⟩
    · obtain ⟨h, hy⟩ := mem_iUnion.1 hy
      obtain ⟨q, hy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨q.1.1.1, Or.inr (mem_iUnion.2 ⟨⟨(h, q), rfl⟩, Or.inl hy⟩)⟩
    · obtain ⟨h, h', hy⟩ := mem_iUnion₂.1 hy
      obtain ⟨b, hy⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨b.1.1.1.1.1.1, Or.inr (mem_iUnion.2
        ⟨⟨(h, b.1.1.1), rfl⟩, Or.inr (mem_iUnion.2 ⟨⟨(h', b), rfl⟩, hy⟩)⟩)⟩

/-- A root meets what is below it in its socket line. -/
theorem root_stage_inter_subset (h h' : Bool) (b : {pq // pq ∈ (L.second h).pairs}) :
    (L.node h h').root.stage b ∩ (X ∪ L.first.stages ∪ (L.second h).stages) ⊆
      range fun t : ℝ => (L.second h).socket (!h') b ((t : ℂ), 0) :=
  ((L.node h h').root.stage_inter_eq_rim (L.attachedTo_node h h')
    (fun _ hpq => (L.bulges_node h h').mono_left fun _ hz => mem_iUnion₂.2 ⟨_, hpq, hz⟩) b
    ).subset.trans (L.hasCollar_node h h' b).rim_eq.subset

/-- A branch meets the first stages in its socket line. -/
theorem branch_inter_subset (a : Bool × {pq // pq ∈ L.first.pairs}) :
    L.branch a ∩ L.first.stages ⊆
      range fun t : ℝ => L.first.socket (!a.1) a.2 ((t : ℂ), 0) := by
  rintro y ⟨hy | hy, hy'⟩
  · exact (L.hasCollar_second a.1 a.2).rim_eq.subset (((L.second a.1).stage_inter_eq_rim
      (L.attachedTo_second a.1)
      (fun _ hpq => (L.bulges_second a.1).mono_left fun _ hz => mem_iUnion₂.2 ⟨_, hpq, hz⟩)
      a.2).subset ⟨hy, Or.inr hy'⟩)
  · obtain ⟨⟨⟨h', b⟩, _⟩, hy⟩ := mem_iUnion.1 hy
    exact absurd (Or.inl (Or.inr hy')) (disjoint_left.1 (L.whole_below a.1 h')
      (Or.inl (mem_iUnion.2 ⟨b, hy⟩)))

/-- Different branches meet only in the first stages. -/
theorem branch_inter_branch_subset {a a' : Bool × {pq // pq ∈ L.first.pairs}} (hne : a ≠ a') :
    L.branch a ∩ L.branch a' ⊆ L.first.stages := by
  obtain ⟨h, q⟩ := a
  obtain ⟨d, q'⟩ := a'
  rintro y ⟨hy, hy'⟩
  rcases eq_or_ne d h with rfl | hd
  · -- on one side branches are disjoint
    have hq : q ≠ q' := fun e => hne (by rw [e])
    have hin : ∀ {p : {pq // pq ∈ L.first.pairs}}, y ∈ L.branch (d, p) →
        y ∈ (L.second d).stages → y ∈ (L.second d).stage p := by
      rintro p (hp | hp) hs
      · exact hp
      · obtain ⟨⟨⟨h', b⟩, hb⟩, hp⟩ := mem_iUnion.1 hp
        obtain ⟨t, rfl⟩ := L.root_stage_inter_subset d h' b ⟨hp, Or.inr hs⟩
        exact (L.second d).mem_stage_iff.2 (Or.inr ⟨b.1, b.2, hb,
          Or.inr ((L.second d).core_socket_subset _ b ⟨t, rfl⟩).1⟩)
    have hno : y ∉ (L.second d).stages := fun hs =>
      disjoint_left.1 ((L.second d).disjoint_stage hq) (hin hy hs) (hin hy' hs)
    rcases hy with hy | hy
    · exact absurd (mem_iUnion.2 ⟨q, hy⟩) hno
    rcases hy' with hy' | hy'
    · exact absurd (mem_iUnion.2 ⟨q', hy'⟩) hno
    obtain ⟨⟨⟨h', b⟩, hb⟩, hy⟩ := mem_iUnion.1 hy
    obtain ⟨⟨⟨d', b'⟩, hb'⟩, hy'⟩ := mem_iUnion.1 hy'
    rcases eq_or_ne d' h' with rfl | hd'
    · rcases eq_or_ne b b' with rfl | hbb
      · exact absurd (hb.symm.trans hb') hq
      · exact absurd hy' (disjoint_left.1 ((L.node d d').root.disjoint_stage hbb) hy)
    · obtain rfl : d' = !h' := Bool.eq_not.2 hd'
      exact absurd (L.whole_inter d h' ⟨Or.inl (mem_iUnion.2 ⟨b, hy⟩),
        Or.inl (mem_iUnion.2 ⟨b', hy'⟩)⟩) hno
  · -- the two sides
    obtain rfl : d = !h := Bool.eq_not.2 hd
    rcases hy with hy | hy <;> rcases hy' with hy' | hy'
    · cases h
      · exact L.second_inter ⟨mem_iUnion.2 ⟨q, hy⟩, mem_iUnion.2 ⟨q', hy'⟩⟩
      · exact L.second_inter ⟨mem_iUnion.2 ⟨q', hy'⟩, mem_iUnion.2 ⟨q, hy⟩⟩
    · obtain ⟨⟨⟨d', b'⟩, _⟩, hy'⟩ := mem_iUnion.1 hy'
      refine absurd (Or.inr (mem_iUnion.2 ⟨q, ?_⟩))
        (disjoint_left.1 (L.whole_below (!h) d') (Or.inl (mem_iUnion.2 ⟨b', hy'⟩)))
      rwa [Bool.not_not]
    · obtain ⟨⟨⟨h', b⟩, _⟩, hy⟩ := mem_iUnion.1 hy
      exact absurd (Or.inr (mem_iUnion.2 ⟨q', hy'⟩))
        (disjoint_left.1 (L.whole_below h h') (Or.inl (mem_iUnion.2 ⟨b, hy⟩)))
    · obtain ⟨⟨⟨h', b⟩, _⟩, hy⟩ := mem_iUnion.1 hy
      obtain ⟨⟨⟨d', b'⟩, _⟩, hy'⟩ := mem_iUnion.1 hy'
      exact absurd (Or.inl (mem_iUnion.2 ⟨b', hy'⟩))
        (disjoint_left.1 (L.whole_other h h' d') (Or.inl (mem_iUnion.2 ⟨b, hy⟩)))

/-- The socket line of a branch lies in the first stage of its index. -/
theorem socket_core_subset_stage (a : Bool × {pq // pq ∈ L.first.pairs}) :
    (range fun t : ℝ => L.first.socket (!a.1) a.2 ((t : ℂ), 0)) ⊆ L.first.stage a.2.1.1.1 :=
  fun _ hy => L.first.mem_stage_iff.2
    (Or.inr ⟨a.2.1, a.2.2, rfl, Or.inr (L.first.core_socket_subset _ a.2 hy).1⟩)

/-- **The components are disjoint.** -/
theorem pairwise_disjoint_component : Pairwise (Disjoint on L.component) := by
  intro k l hkl
  refine disjoint_left.2 fun y hy hy' => ?_
  have hin : ∀ {m}, y ∈ L.component m → y ∈ L.first.stages → y ∈ L.first.stage m := by
    rintro m (hm | hm) hs
    · exact hm
    · obtain ⟨⟨a, rfl⟩, hm⟩ := mem_iUnion.1 hm
      exact L.socket_core_subset_stage a (L.branch_inter_subset a ⟨hm, hs⟩)
  have hno : y ∉ L.first.stages := fun hs =>
    disjoint_left.1 (L.first.disjoint_stage hkl) (hin hy hs) (hin hy' hs)
  rcases hy with hy | hy
  · exact hno (mem_iUnion.2 ⟨k, hy⟩)
  rcases hy' with hy' | hy'
  · exact hno (mem_iUnion.2 ⟨l, hy'⟩)
  obtain ⟨⟨a, ha⟩, hy⟩ := mem_iUnion.1 hy
  obtain ⟨⟨a', ha'⟩, hy'⟩ := mem_iUnion.1 hy'
  exact hno (L.branch_inter_branch_subset
    (fun e => hkl (ha.symm.trans ((congrArg (fun c => c.2.1.1.1) e).trans ha'))) ⟨hy, hy'⟩)

variable [T2Space M]

/-- The loops of a second stage die. -/
theorem loopNullPiece_second (h : Bool) (q : {pq // pq ∈ L.first.pairs}) :
    LoopNullPiece (Subtype.val ⁻¹' (L.second h).stage q : Set ↥(univ : Set M)) :=
  TubedDiscs.loopNullPiece_stage_of_stages q (U := fun h' => (L.node h h').root)
    (L.hasCollar_node h) fun h' pq _ => (L.node h h').loopNullPiece_root_stage pq

/-- The loops of a first stage die. -/
theorem loopNullPiece_first (k : κ) :
    LoopNullPiece (Subtype.val ⁻¹' L.first.stage k : Set ↥(univ : Set M)) :=
  TubedDiscs.loopNullPiece_stage_of_stages k L.hasCollar_second
    fun h pq _ => L.loopNullPiece_second h pq

/-- **The loops of a branch die.** -/
theorem loopNullPiece_branch (a : Bool × {pq // pq ∈ L.first.pairs}) :
    LoopNullPiece (Subtype.val ⁻¹' L.branch a : Set ↥(univ : Set M)) := by
  obtain ⟨h, q⟩ := a
  refine (L.second h).loopNullPiece_stage_union q (L.loopNullPiece_second h q)
    (K := fun b => (L.node h b.1).root.stage b.2)
    (fun b _ => (L.node h b.1).loopNullPiece_root_stage b.2) (fun b y hy => ?_)
    (fun b _ y hy => L.root_stage_inter_subset h b.1 b.2
      ⟨hy.1, Or.inr (mem_iUnion.2 ⟨q, hy.2⟩)⟩)
    fun b b' hne hb _ y hy => ?_
  · exact ((L.node h b.1).root.stage_inter_eq_rim (L.attachedTo_node h b.1)
      (fun _ hpq => (L.bulges_node h b.1).mono_left fun _ hz => mem_iUnion₂.2 ⟨_, hpq, hz⟩)
      b.2).superset ((L.hasCollar_node h b.1 b.2).rim_eq.superset hy) |>.1
  · rcases eq_or_ne b'.1 b.1 with he | he
    · have hbb : b.2 ≠ b'.2 := fun e => hne (Prod.ext he.symm e)
      exact absurd (he ▸ hy.2) (disjoint_left.1 ((L.node h b.1).root.disjoint_stage hbb) hy.1)
    · have hs := L.whole_inter h b.1 ⟨Or.inl (mem_iUnion.2 ⟨b.2, hy.1⟩),
        (Bool.eq_not.2 he) ▸ Or.inl (mem_iUnion.2 ⟨b'.2, hy.2⟩)⟩
      exact (L.second h).mem_stage_iff.2 (Or.inr ⟨b.2.1, b.2.2, hb, Or.inr
        ((L.second h).core_socket_subset _ b.2
          (L.root_stage_inter_subset h b.1 b.2 ⟨hy.1, Or.inr hs⟩)).1⟩)

/-- **The loops of a component die.** -/
theorem loopNullPiece_component (k : κ) :
    LoopNullPiece (Subtype.val ⁻¹' L.component k : Set ↥(univ : Set M)) := by
  refine L.first.loopNullPiece_stage_union k (L.loopNullPiece_first k) (K := L.branch)
    (fun a _ => L.loopNullPiece_branch a) (fun a y hy => Or.inl ?_)
    (fun a _ y hy => L.branch_inter_subset a ⟨hy.1, mem_iUnion.2 ⟨k, hy.2⟩⟩)
    fun a b hne ha _ y hy => ha ▸ L.socket_core_subset_stage a
      (L.branch_inter_subset a ⟨hy.1, L.branch_inter_branch_subset hne hy⟩)
  obtain ⟨x, hx, he⟩ := (L.hasCollar_second a.1 a.2).rim_eq.superset hy
  exact Or.inl ⟨x, (L.second a.1).mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx), he⟩

/-- **The body lifts**: it has a continuous section of every covering. -/
theorem exists_section_body [Finite κ] {E : Type*} [TopologicalSpace E] {p : E → M}
    (hp : IsCoveringMap p) (hs : Surjective p) :
    ∃ s : M → E, ContinuousOn s L.body ∧ ∀ x ∈ L.body, p (s x) = x := by
  classical
  choose ℓ hℓ hpℓ using fun k => exists_lift_of_loopNullPiece hp hs (L.loopNullPiece_component k)
  let s : M → E := fun x => if h : ∃ k, x ∈ L.component k then
    ℓ h.choose ⟨x, h.choose_spec⟩ else surjInv hs x
  have hsk : ∀ k (x : M) (hx : x ∈ L.component k), s x = ℓ k ⟨x, hx⟩ := fun k x hx => by
    have h : ∃ k, x ∈ L.component k := ⟨k, hx⟩
    obtain rfl : k = h.choose := by
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_component hne) hx h.choose_spec
    exact dif_pos h
  refine ⟨s, L.iUnion_component ▸ ?_, fun x hx => ?_⟩
  · refine (locallyFinite_of_finite L.component).continuousOn_iUnion (fun k => ?_) fun k => ?_
    · have h := ((L.loopNullPiece_component k).isCompact.image continuous_subtype_val).isClosed
      rwa [Subtype.image_preimage_coe, univ_inter] at h
    · rw [continuousOn_iff_continuous_domRestrict]
      convert hℓ k using 1
      ext y
      exact hsk k y y.2
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (L.iUnion_component.superset hx)
    rw [hsk k x hk]
    exact hpℓ k ⟨x, hk⟩

end StoreyLevels

end DiscEmbedding
