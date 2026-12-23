/-
Smoothing a crossing of an alternating diagram.
-/
import Canon.Lemmas.Diagram.AlternatingStateGraph
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.StateCount
import Canon.Lemmas.Diagram.CircleCard

/-!
# Smoothing a crossing of a connected alternating diagram

Both smoothings of a crossing `c` of an alternating diagram are alternating.  If the two arcs
of `c` lie on one circle of the all-`B` state, changing `c` from the `A`- to the `B`-smoothing
merges two circles in every state; if they lie on one circle of the all-`A` state, it splits a
circle in every state.  Otherwise, when the diagram is connected, both smoothings are connected,
and in every case the smoothings that are connected have the circle counts that the dual state
lemma predicts.

## Main results

* `Diagram.PD.IsAlternating.resolve`: smoothing keeps a diagram alternating;
* `Diagram.PD.IsAlternating.dartCircle_ne_of_allTrue`,
  `Diagram.PD.IsAlternating.dartCircle_eq_of_allFalse`: the two rigid cases;
* `Diagram.PD.IsAlternating.isConnected_resolve_false`,
  `Diagram.PD.IsAlternating.isConnected_resolve_true`: connectedness of the smoothings.
-/

namespace StateCircles

variable {H C : Type*} {α a b : H → H} {cr : H → C}

/-- If the two arcs that replace a crossing in the all-`b` state lie on one circle of that state,
then giving the crossing the other smoothing raises the number of circles by one in every
state, provided the dual state count holds. -/
theorem IsSmoothingPair.numCircles_insert_of_rel [DecidableEq C] [Fintype C] [Finite H]
    (h : IsSmoothingPair α a b cr)
    (hg : numCircles α a + numCircles α b =
      Fintype.card C + 2 * Nat.card (Quotient (connSetoid α a b)))
    {T : Finset C} {c : C} (hc : c ∉ T) {d : H} (hd : cr d = c)
    (hr : circleSetoid α b d (a d)) :
    numCircles α (statePairing a b cr (insert c T)) =
      numCircles α (statePairing a b cr T) + 1 := by
  have hb : ∀ x, circleSetoid α b x (b x) := circleSetoid_apply_right α b
  have hpair : ∀ d', cr d' = c →
      (Quotient.mk'' d' : Quotient (circleSetoid α b)) = Quotient.mk'' (a d') := by
    intro d' hd'
    refine Quotient.sound ?_
    have hba : circleSetoid α b (b d) (a (b d)) := by
      rw [h.a_b]
      exact Setoid.trans' _ (Setoid.symm' _ (hb d)) (Setoid.trans' _ hr (hb (a d)))
    rcases h.fibre d d' (hd'.trans hd.symm) with rfl | rfl | rfl | rfl
    · exact hr
    · rw [h.a_a]; exact Setoid.symm' _ hr
    · exact hba
    · rw [h.a_a]; exact Setoid.symm' _ hba
  have hle : graphSetoid α a b cr (insert c T) = graphSetoid α a b cr T := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_mono ?_)
    · rintro p q ⟨d', hd', rfl, rfl⟩
      rcases Finset.mem_insert.1 hd' with hd' | hd'
      · rw [hpair d' hd']
      · exact Relation.EqvGen.rel _ _ ⟨d', hd', rfl, rfl⟩
    · rintro p q ⟨d', hd', hp, hq⟩
      exact ⟨d', Finset.mem_insert_of_mem hd', hp, hq⟩
  have h1 := h.numCircles_add_eq hg T
  have h2 := h.numCircles_add_eq hg (insert c T)
  have hn : numComponentsB α a b cr (insert c T) = numComponentsB α a b cr T := by
    unfold numComponentsB
    rw [hle]
  rw [Finset.card_insert_of_notMem hc, hn] at h2
  omega

end StateCircles

namespace Diagram

namespace PD

open StateCircles LinkPoly

variable {D : PD}

/-- A smoothing arc joins an over dart to an under dart. -/
theorem isOver_smooth_eq_not (D : PD) (s : D.State) (d : D.Dart) :
    D.isOver (D.smooth s d) = !D.isOver d := by
  obtain ⟨c, i⟩ := d
  unfold smooth
  split_ifs
  · exact D.isOver_rot c i
  · rw [D.isOver_sub_one c i]

/-- A diagram with a crossing smoothed inherits alternation. -/
theorem IsAlternating.resolve (halt : D.IsAlternating) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).IsAlternating := by
  intro x
  rw [isOver_resolve, isOver_resolve, resolveDart_edge]
  set d := D.resolveDart c b x
  unfold resolveEdge
  split_ifs with h1 h2 h3
  · exact absurd h1 (D.resolveDart_fst_ne c b x)
  · exact halt d
  · rw [halt, D.isOver_smooth_eq_not, halt, Bool.not_not]
  · rw [halt, D.isOver_smooth_eq_not, halt, D.isOver_smooth_eq_not, halt]
    simp only [Bool.not_not]

/-- The numbers of circles of the all-`A` state and of the all-`B` state of a smoothed diagram. -/
theorem numCircles_resolve_const (c : D.Crossing) (b v : Bool) :
    (D.resolve c b).numCircles (fun _ => v) = D.numCircles (Function.update (fun _ => v) c b) := by
  have h := D.numCircles_resolve_of_eq c b (Function.update (fun _ => v) c b)
    (Function.update_self ..)
  rw [← h]
  congr 1
  funext x
  rw [Function.update_of_ne (skip_ne c x)]

/-- Merging two circles lowers the number of circles, splitting one raises it. -/
theorem numCircles_lt_of_ne_of_eq {s t : D.State} {u v : D.Edge}
    (hne : D.circleOf s u ≠ D.circleOf s v) (heq : D.circleOf t u = D.circleOf t v)
    (h : ∀ x y, D.circleOf s x = D.circleOf s y → D.circleOf t x = D.circleOf t y) :
    D.numCircles t < D.numCircles s := by
  rw [← card_circle, ← card_circle]
  let f : D.Circle s → D.Circle t := fun C => D.circleOf t (D.circleOf_surjective s C).choose
  have hf : ∀ x, f (D.circleOf s x) = D.circleOf t x := fun x =>
    h _ _ (D.circleOf_surjective s (D.circleOf s x)).choose_spec
  refine Fintype.card_lt_of_surjective_not_injective f (fun C => ?_) fun hi => hne (hi ?_)
  · obtain ⟨x, rfl⟩ := D.circleOf_surjective t C
    exact ⟨_, hf x⟩
  · rw [hf, hf, heq]

/-- A state in which the two arcs at a crossing lie on two circles has more circles than the state
with the other smoothing there, and conversely. -/
theorem numCircles_update_lt_iff (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.numCircles (Function.update s c true) < D.numCircles s ↔
      D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) ∧
    (D.numCircles s < D.numCircles (Function.update s c true) ↔
      D.dartCircle s (c, 0) = D.dartCircle s (c, 2)) := by
  rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hlt := numCircles_lt_of_ne_of_eq h1 h2 fun x y hxy => (h3 x y).2 (Or.inl hxy)
    exact ⟨iff_of_true hlt h1, iff_of_false (by omega) h1⟩
  · have hlt := numCircles_lt_of_ne_of_eq h2 h1 fun x y hxy => (h3 x y).2 (Or.inl hxy)
    exact ⟨iff_of_false (by omega) (not_not.2 h1), iff_of_true hlt h1⟩

/-- In a planar diagram two darts on one circle of a state are related by the circle relation. -/
theorem circleSetoid_of_dartCircle_eq {s : D.State} {d d' : D.Dart}
    (h : D.dartCircle s d = D.dartCircle s d') : StateCircles.circleSetoid D.edge (D.smooth s) d d' :=
  (InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (D.smooth_involutive s) d d').1 ((D.dartCircle_eq_iff s d d').1 h)

/-- The dual state count of an alternating diagram, in the two orders. -/
theorem IsAlternating.numCircles_pair_eq (halt : D.IsAlternating) :
    StateCircles.numCircles D.edge (D.smooth fun _ => true) +
        StateCircles.numCircles D.edge (D.smooth fun _ => false) =
      Fintype.card D.Crossing + 2 * Nat.card (Quotient (connSetoid D.edge
        (D.smooth fun _ => true) (D.smooth fun _ => false))) := by
  have h := D.numCircles_add_numCircles_eq_of_alternating D.isPlanar halt
  have hc : connSetoid D.edge (D.smooth fun _ => true) (D.smooth fun _ => false) =
      connSetoid D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) := by
    unfold connSetoid
    congr 1
    funext x y
    exact propext (or_congr Iff.rfl or_comm)
  rw [hc]
  omega

/-- **All edges merge.**  If the two arcs at `c` lie on one circle of the all-`B` state of an
alternating diagram, they lie on two circles of every state with the `A`-smoothing at `c`. -/
theorem IsAlternating.dartCircle_ne_of_allTrue (halt : D.IsAlternating) {c : D.Crossing}
    (h : D.dartCircle (fun _ => true) (c, 0) = D.dartCircle (fun _ => true) (c, 2))
    {s : D.State} (hs : s c = false) : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := by
  refine (D.numCircles_update_lt_iff s c hs).1.1 ?_
  have hA : D.aSetEquiv s = insert c (D.aSetEquiv (Function.update s c true)) := by
    ext x
    by_cases hx : x = c
    · subst hx; simp [aSetEquiv, hs]
    · simp [aSetEquiv, hx]
  have hc : c ∉ D.aSetEquiv (Function.update s c true) := by simp [aSetEquiv]
  have hr : StateCircles.circleSetoid D.edge (D.smooth fun _ => true) (c, 0)
      (D.smooth (fun _ => false) (c, 0)) := by
    have h' := D.mk_smooth_false_eq (c, 0)
    have h2 : D.opp (c, 0) = (c, 2) := by simp [opp]
    rw [h2] at h'
    exact Setoid.trans' _ (circleSetoid_of_dartCircle_eq h) (Setoid.symm' _ (Quotient.exact' h'))
  have key := D.isSmoothingPair.numCircles_insert_of_rel
    (D.numCircles_add_numCircles_eq_of_alternating D.isPlanar halt) hc rfl hr
  rw [← hA] at key
  rw [D.numCircles_eq_aSet, D.numCircles_eq_aSet, key]
  omega

/-- **All edges split.**  If the two arcs at `c` lie on one circle of the all-`A` state of an
alternating diagram, they lie on one circle of every state with the `A`-smoothing at `c`. -/
theorem IsAlternating.dartCircle_eq_of_allFalse (halt : D.IsAlternating) {c : D.Crossing}
    (h : D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) (c, 2))
    {s : D.State} (hs : s c = false) : D.dartCircle s (c, 0) = D.dartCircle s (c, 2) := by
  refine (D.numCircles_update_lt_iff s c hs).2.1 ?_
  set T : Finset D.Crossing := Finset.univ.filter fun x => s x = true with hT
  have hc : c ∉ T := by simp [hT, hs]
  have hs' : stateOf D T = s := by
    funext x
    simp [stateOf, hT]
  have hs'' : stateOf D (insert c T) = Function.update s c true := by
    funext x
    by_cases hx : x = c
    · subst hx; simp [stateOf]
    · simp [stateOf, hT, hx]
  have hr : StateCircles.circleSetoid D.edge (D.smooth fun _ => false) (c, 0)
      (D.smooth (fun _ => true) (c, 0)) := by
    have h2 : D.opp (c, 0) = (c, 2) := by simp [opp]
    have h3 : D.smooth (fun _ => false) (D.smooth (fun _ => true) (c, 0)) = (c, 2) := by
      rw [D.smooth_false_smooth_true, h2]
    have h4 := StateCircles.circleSetoid_apply_right D.edge (D.smooth fun _ => false)
      (D.smooth (fun _ => true) (c, 0))
    rw [h3] at h4
    exact Setoid.trans' _ (circleSetoid_of_dartCircle_eq h) (Setoid.symm' _ h4)
  have key := D.isSmoothingPair.symm.numCircles_insert_of_rel halt.numCircles_pair_eq hc rfl hr
  rw [← hs'', ← hs', D.numCircles_stateOf, D.numCircles_stateOf, key]
  omega

/-- The smoothing of a crossing of a connected alternating diagram whose two dual circle counts
leave room for one piece only is connected. -/
theorem IsAlternating.isConnected_resolve_of_lt (halt : D.IsAlternating) (hc : D.IsConnected)
    (c : D.Crossing) (b : Bool)
    (h : D.numCircles (Function.update (fun _ => !b) c b) < D.numCircles (fun _ => !b)) :
    (D.resolve c b).IsConnected ∧
      (D.resolve c b).numCircles (fun _ => b) = D.numCircles (fun _ => b) ∧
      (D.resolve c b).numCircles (fun _ => !b) + 1 = D.numCircles (fun _ => !b) := by
  have h0 : (D.resolve c b).numCircles (fun _ => b) = D.numCircles (fun _ => b) := by
    rw [numCircles_resolve_const]
    congr 1
    exact Function.update_eq_self_iff.2 rfl
  have h1 := numCircles_resolve_const c b (!b)
  have hsumD := halt.numCircles_add_numCircles D.isPlanar
  have hsum := (halt.resolve c b).numCircles_add_numCircles (D.resolve c b).isPlanar
  rw [D.isConnected_iff_numPieces_add_loops.1 hc] at hsumD
  have hn := numCrossings_resolve_add_one D c b
  have hswap : ∀ (E : PD) (v : Bool), E.numCircles (fun _ => false) + E.numCircles (fun _ => true) =
      E.numCircles (fun _ => v) + E.numCircles (fun _ => !v) := fun E v => by
    cases v
    · rfl
    · exact add_comm _ _
  rw [hswap _ b] at hsum hsumD
  have hpos : 0 < (D.resolve c b).numPieces + (D.resolve c b).loops := by
    by_contra hz
    have hz' : (D.resolve c b).numPieces = 0 ∧ (D.resolve c b).loops = 0 := by omega
    have hcr : (D.resolve c b).numCrossings = 0 := by
      by_contra hne
      exact absurd ((D.resolve c b).numPieces_pos_iff.2 (Nat.pos_of_ne_zero hne)) (by omega)
    have := D.one_le_numCircles_of_crossing (fun _ => b) c
    omega
  exact ⟨(D.resolve c b).isConnected_iff_numPieces_add_loops.2 (by omega), h0, by omega⟩

/-- If the two arcs at `c` lie on two circles of the all-`B` state of a connected alternating
diagram, the `A`-smoothing is connected and keeps the circles of the all-`A` state. -/
theorem IsAlternating.isConnected_resolve_false (halt : D.IsAlternating) (hc : D.IsConnected)
    (c : D.Crossing) (h : D.dartCircle (fun _ => true) (c, 0) ≠ D.dartCircle (fun _ => true) (c, 2)) :
    (D.resolve c false).IsConnected ∧
      (D.resolve c false).numCircles (fun _ => false) = D.numCircles (fun _ => false) := by
  set s := Function.update (fun _ => true : D.State) c false
  have hs : s c = false := Function.update_self ..
  have hup : Function.update s c true = fun _ => true :=
    (Function.update_idem _ _ _).trans (Function.update_eq_self_iff.2 rfl)
  have hlt : D.numCircles s < D.numCircles (fun _ => true) := by
    rcases D.isPlanar.circleOf_merge_or_split s c hs with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · rw [hup] at h2
      exact absurd h2 h
    · rw [← hup]
      exact (D.numCircles_update_lt_iff s c hs).2.2 h1
  exact (halt.isConnected_resolve_of_lt hc c false hlt).imp_right And.left

/-- If the two arcs at `c` lie on two circles of the all-`A` state of a connected alternating
diagram, the `B`-smoothing is connected and has one circle less in its all-`A` state. -/
theorem IsAlternating.isConnected_resolve_true (halt : D.IsAlternating) (hc : D.IsConnected)
    (c : D.Crossing)
    (h : D.dartCircle (fun _ => false) (c, 0) ≠ D.dartCircle (fun _ => false) (c, 2)) :
    (D.resolve c true).IsConnected ∧
      (D.resolve c true).numCircles (fun _ => false) + 1 = D.numCircles (fun _ => false) :=
  (halt.isConnected_resolve_of_lt hc c true
    ((D.numCircles_update_lt_iff (fun _ => false) c rfl).1.2 h)).imp_right And.right

end PD

end Diagram
