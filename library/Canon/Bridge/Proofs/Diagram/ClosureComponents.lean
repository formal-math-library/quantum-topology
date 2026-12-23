import Canon.Bridge.Proofs.Diagram.SlicedClosureColours
import Canon.Lemmas.Diagram.Component

/-!
# The components of the code of the closure of a bottom tangle word

Every end of a piece of the closed word lies on exactly one component of the tangle, and two
darts of the code of the closed word lie on one component of the code exactly when their ends lie
on one component of the tangle. The loops of the code are the components without crossings.

## Main definitions

* `Diagram.Sliced.OnComponent T n j z`: the end `z` of the closed word is on the `j`-th component.

## Main results

* `Diagram.Sliced.IsBottomTangle.mem_bottomPath_iff`: the ends along a component against its
  direction are those left by its entrances.
* `Diagram.Sliced.IsBottomTangle.loops_toPD_closure`: the loops of the code.
* `Diagram.Sliced.IsBottomTangle.circleSetoid_of_onComponent`: darts on one component are joined.
* `Diagram.Sliced.IsBottomTangle.numComponentsB_toPD_closure`: the code has `n` components.
-/

namespace Diagram

namespace Sliced

variable {T : List (List Elementary)} {n : ℕ}

/-- The end `z` of the closed word lies on the `j`-th component: a strand that follows the
component enters or leaves there. -/
def OnComponent (T : List (List Elementary)) (n : ℕ) (j : Fin n) (z : ℕ × Bool × ℕ) : Prop :=
  z ∈ componentEnds T n j ∨ Sliced.exit (Sliced.closure T n) z ∈ componentEnds T n j

/-- Ends of crossings of the closed word are ends of the word. -/
theorem isEnd_of_isCrossEnd_closure {z : ℕ × Bool × ℕ} (hz : IsEnd (Sliced.closure T n) z)
    (hc : isCrossEnd (Sliced.closure T n) z = true) : IsEnd T z := by
  obtain ⟨P, side, loc, hP, hl, rfl⟩ := hz.exists_piece_endOf
  rw [hP.isCrossEnd_endOf hl] at hc
  have hlt := hP.row_lt
  rw [Sliced.closure, List.length_append] at hlt
  rcases Nat.lt_or_ge P.row T.length with h | h
  · rwa [IsEnd, show (P.endOf side loc).1 = P.row from rfl, layer_closure_of_lt T n h] at hz
  · have hrow : (Sliced.closure T n)[P.row]? = some (P.left ++ P.kind :: P.right) := hP
    obtain hr : P.row = T.length := by simp at hlt; omega
    rw [hr, closure_getElem?_length, Option.some.injEq] at hrow
    have := List.eq_of_mem_replicate (hrow.symm ▸ by simp :
      P.kind ∈ List.replicate n Elementary.min)
    simp [this, Elementary.isCross] at hc

/-- The maxima kept by `leadersAux` are among those given, no later one is on the component of an
earlier one, and every one given is on the component of one kept. -/
theorem leadersAux_spec (w : List (List Elementary)) :
    ∀ (gs acc : List (ℕ × Bool × ℕ)),
      (∀ a ∈ leadersAux w gs acc, a ∈ acc ∨ a ∈ gs) ∧ (∀ a ∈ acc, a ∈ leadersAux w gs acc) ∧
      (∀ g ∈ gs, ∃ a ∈ leadersAux w gs acc, a = g ∨ onOrbit w a g = true) ∧
      (acc.Pairwise (fun a b => onOrbit w a b = false) →
        (leadersAux w gs acc).Pairwise fun a b => onOrbit w a b = false)
  | [], acc => ⟨fun a ha => Or.inl ha, fun a ha => ha, by simp, id⟩
  | g :: gs, acc => by
    rw [leadersAux]
    split_ifs with h
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := leadersAux_spec w gs acc
      refine ⟨fun a ha => (h₁ a ha).imp id (List.mem_cons_of_mem _), h₂, fun x hx => ?_, h₄⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨a, ha, hag⟩ := List.any_eq_true.1 h
        exact ⟨a, h₂ a ha, Or.inr hag⟩
      · exact h₃ x hx
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := leadersAux_spec w gs (acc ++ [g])
      refine ⟨fun a ha => ?_, fun a ha => h₂ a (List.mem_append_left _ ha), fun x hx => ?_,
        fun hp => h₄ ?_⟩
      · rcases h₁ a ha with h' | h'
        · rcases List.mem_append.1 h' with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_singleton.1 h' ▸ List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h')
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨x, h₂ x (by simp), Or.inl rfl⟩
        · exact h₃ x hx
      · refine List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
        obtain rfl := List.mem_singleton.1 hb
        simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
        exact h a ha

namespace IsBottomTangle

variable (hT : IsBottomTangle T n)

include hT

/-- An entrance on a component is an end of the closed word. -/
theorem isEnd_of_mem_componentEnds {j : Fin n} {z : ℕ × Bool × ℕ}
    (hz : z ∈ componentEnds T n j) : IsEnd (Sliced.closure T n) z :=
  hT.isEnd_of_mem_forwardEnds (mem_forwardEnds_of_componentEnds hz)

/-- A component is entered first at the right end point of its arc. -/
theorem base_mem_componentEnds (j : Fin n) :
    IsEnd (Sliced.closure T n) (T.length - 1, false, 2 * j.1 + 1) ∧
      (T.length - 1, false, 2 * j.1 + 1) ∈ componentEnds T n j := by
  have hg : (T.length - 1, false, 2 * j.1 + 1) ∈
      (List.range n).map fun i => (T.length - 1, false, 2 * i + 1) :=
    List.mem_map.2 ⟨j.1, List.mem_range.2 j.2, rfl⟩
  exact ⟨hT.forward_basePoints.isEnd hg,
    ((hT.forward_basePoints.isEnd hg).orbit_closed hT.forward_basePoints.1).2.2.2.2⟩

/-- Following a component one stays on it, in both directions. -/
theorem next_mem_componentEnds_iff {j : Fin n} {z : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T n) z) :
    Sliced.next (Sliced.closure T n) z ∈ componentEnds T n j ↔ z ∈ componentEnds T n j := by
  have hW := hT.forward_basePoints.1
  obtain ⟨hg, -⟩ := hT.base_mem_componentEnds j
  refine ⟨fun h => ?_, fun h => hg.next_mem_orbit hW h⟩
  have hmem : z ∈ orbit (Sliced.closure T n) (Sliced.next (Sliced.closure T n) z) :=
    hz.mem_orbit_symm hW (by simpa using hz.iterate_next_mem_orbit hW 1)
  exact (hg.orbit_perm hW h).mem_iff.1 hmem

/-- Every end lies on some component. -/
theorem exists_onComponent {z : ℕ × Bool × ℕ} (hz : IsEnd (Sliced.closure T n) z) :
    ∃ j, OnComponent T n j z := by
  by_cases h : z ∈ forwardEnds T n
  · obtain ⟨j, hj⟩ := exists_mem_componentEnds h
    exact ⟨j, Or.inl hj⟩
  · obtain ⟨j, hj⟩ := exists_mem_componentEnds ((hT.exit_mem_forwardEnds_iff hz).2 h)
    exact ⟨j, Or.inr hj⟩

/-- An end lies on one component only. -/
theorem onComponent_unique {i j : Fin n} {z : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T n) z) (hi : OnComponent T n i z) (hj : OnComponent T n j z) :
    i = j := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt i.2⟩
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact (hT.componentOf_eq hi).symm.trans (hT.componentOf_eq hj)
  · exact absurd (mem_forwardEnds_of_componentEnds hi)
      ((hT.exit_mem_forwardEnds_iff hz).1 (mem_forwardEnds_of_componentEnds hj))
  · exact absurd (mem_forwardEnds_of_componentEnds hj)
      ((hT.exit_mem_forwardEnds_iff hz).1 (mem_forwardEnds_of_componentEnds hi))
  · exact (hT.componentOf_eq hi).symm.trans (hT.componentOf_eq hj)

omit hT in
/-- The two ends of a strand of a piece lie on one component. -/
theorem onComponent_exit {j : Fin n} {z : ℕ × Bool × ℕ} (hz : IsEnd (Sliced.closure T n) z)
    (h : OnComponent T n j z) : OnComponent T n j (Sliced.exit (Sliced.closure T n) z) := by
  rcases h with h | h
  · exact Or.inr (by rwa [hz.exit_exit])
  · exact Or.inl h

/-- The two ends at one point of a line lie on one component. -/
theorem onComponent_cross {j : Fin n} {z : ℕ × Bool × ℕ} (hz : IsEnd (Sliced.closure T n) z)
    (h : OnComponent T n j z) : OnComponent T n j (Sliced.cross z) := by
  have hW := hT.forward_basePoints.1
  rcases h with h | h
  · right
    refine (hT.next_mem_componentEnds_iff (hz.cross hW).exit).1 ?_
    rwa [Sliced.next, (hz.cross hW).exit_exit, hz.cross_cross hW]
  · left
    have := (hT.next_mem_componentEnds_iff hz.exit).2 h
    rwa [Sliced.next, hz.exit_exit] at this

/-- A walk stays on one component. -/
theorem onComponent_iterate_next {j : Fin n} {z : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T n) z) (h : OnComponent T n j z) (i : ℕ) :
    OnComponent T n j ((Sliced.next (Sliced.closure T n))^[i] z) := by
  have hW := hT.forward_basePoints.1
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hT.onComponent_cross (hz.iterate_next hW i).exit
      (onComponent_exit (hz.iterate_next hW i) ih)

/-- The walk around the component of an end meets every end of the component, or the other end
of its strand in the piece. -/
theorem mem_orbit_or_exit_mem_orbit {j : Fin n} {z w : ℕ × Bool × ℕ}
    (hz : IsEnd (Sliced.closure T n) z) (hw : IsEnd (Sliced.closure T n) w)
    (hzj : OnComponent T n j z) (hwj : OnComponent T n j w) :
    w ∈ orbit (Sliced.closure T n) z ∨
      Sliced.exit (Sliced.closure T n) w ∈ orbit (Sliced.closure T n) z := by
  have hW := hT.forward_basePoints.1
  obtain ⟨hg, -⟩ := hT.base_mem_componentEnds j
  rcases hzj with hzj | hzj
  · have hperm := hg.orbit_perm hW (show z ∈ orbit _ _ from hzj)
    exact hwj.imp (fun h => hperm.mem_iff.2 h) fun h => hperm.mem_iff.2 h
  · -- the walk runs against the component
    have key : ∀ y ∈ componentEnds T n j,
        Sliced.exit (Sliced.closure T n) y ∈ orbit (Sliced.closure T n) z := fun y hy => by
      have hy' := hT.isEnd_of_mem_componentEnds hy
      have h₁ : Sliced.next (Sliced.closure T n) z ∈
          orbit (Sliced.closure T n) (Sliced.cross y) :=
        hz.exit.cross_mem_orbit_cross hW
          ((hg.orbit_perm hW (show _ ∈ orbit _ _ from hzj)).mem_iff.2 hy)
      have hcy := hy'.cross hW
      have h₂ : Sliced.cross y ∈ orbit (Sliced.closure T n) z := by
        have := hcy.mem_orbit_symm hW h₁
        exact (hz.orbit_perm hW (by simpa using hz.iterate_next_mem_orbit hW 1)).mem_iff.1 this
      have h₃ : Sliced.next (Sliced.closure T n) (Sliced.exit (Sliced.closure T n) y) =
          Sliced.cross y := by rw [Sliced.next, hy'.exit_exit]
      have h₄ := hy'.exit.mem_orbit_symm hW
        (by simpa [h₃] using hy'.exit.iterate_next_mem_orbit hW 1)
      exact (hz.orbit_perm hW h₂).mem_iff.1 h₄
    rcases hwj with h | h
    · exact Or.inr (key w h)
    · exact Or.inl (by simpa [hw.exit_exit] using key _ h)

/-- The ends along a component against its direction are those left by its entrances. -/
theorem mem_bottomPath_iff {j : Fin n} {y : ℕ × Bool × ℕ} (hy : IsEnd T y) :
    y ∈ bottomPath T j ↔ Sliced.exit (Sliced.closure T n) y ∈ componentEnds T n j := by
  have hlt := lt_length_of_lt_simpleEnds hy
  have hexit : Sliced.exit (Sliced.closure T n) y = Sliced.exit T y := by
    simp only [Sliced.exit, layer_closure_of_lt T n hlt]
  rw [hexit]
  refine ⟨fun h => (hT.isEnd_and_exit_mem_componentEnds h).2, fun h => ?_⟩
  rw [componentEnds, hT.orbit_closure_eq_append j.2, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · rw [orbit_eq_reverse_map_exit hT.1 (a := 2 * j.1) (by omega) (hT.2.1 j j.2)
      (by simp [isOuter]; omega), List.mem_reverse] at h
    obtain ⟨b, hb, hby⟩ := List.mem_map.1 h
    have hbE := (hT.isEnd_and_exit_mem_componentEnds (i := j) hb).1
    rwa [show y = b by rw [← hy.exit_exit, ← hby, hbE.exit_exit]]
  · have := lt_length_of_lt_simpleEnds hy.exit
    rw [h] at this
    exact absurd this (lt_irrefl _)

/-- Every component runs through a maximum. -/
theorem exists_isMaxEnd (j : Fin n) :
    ∃ z, IsEnd (Sliced.closure T n) z ∧ isMaxEnd (Sliced.closure T n) z = true ∧
      OnComponent T n j z := by
  have hW := hT.forward_basePoints.1
  obtain ⟨hg, hgj⟩ := hT.base_mem_componentEnds j
  by_contra hno
  push Not at hno
  have key : ∀ i, ((Sliced.next (Sliced.closure T n))^[i]
      (T.length - 1, false, 2 * j.1 + 1)).2.1 = false := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have hE := hg.iterate_next hW i
      have hon := hT.onComponent_iterate_next hg (Or.inl hgj) i
      rw [Function.iterate_succ_apply', next_snd_fst]
      generalize (Sliced.next (Sliced.closure T n))^[i] _ = x at ih hE hon ⊢
      obtain ⟨P, side, loc, hP, hl, rfl⟩ := hE.exists_piece_endOf
      obtain rfl : side = false := ih
      rw [hP.exit_endOf hl]
      obtain ⟨row, l, e, r⟩ := P
      cases e
      case max =>
        exfalso
        have hmax : ∀ loc', loc' = 0 → isMaxEnd (Sliced.closure T n)
            ((⟨row, l, Elementary.max, r⟩ : Piece).endOf false loc') = true := by
          rintro _ rfl
          rw [isMaxEnd, hP.pieceAt_endOf (by simp [Elementary.ends])]
          rfl
        obtain rfl | rfl : loc = 0 ∨ loc = 1 := by simp [Elementary.ends] at hl; omega
        · exact hno _ hE (hmax 0 rfl) hon
        · have hE' := hE.exit
          have hon' := onComponent_exit hE hon
          rw [hP.exit_endOf hl] at hE' hon'
          simp only [Elementary.through] at hE' hon'
          exact hno _ hE' (hmax _ rfl) hon'
      all_goals simp [Elementary.through, Elementary.ends, Piece.endOf] at hl ⊢
  have hlast : (T.length, true, 2 * j.1) ∈ componentEnds T n j := by
    rw [componentEnds, hT.orbit_closure_eq_append j.2]
    simp
  obtain ⟨i, hi⟩ := exists_iterate_of_mem_orbit hlast
  have := key i
  rw [← hi] at this
  exact Bool.noConfusion this

/-- The leaders of the closed word without crossings are as many as the components without
crossings. -/
theorem length_filter_leaders : ((leaders (Sliced.closure T n)).filter fun g =>
      (orbit (Sliced.closure T n) g).all fun x => !isCrossEnd (Sliced.closure T n) x).length =
    Nat.card {j : Fin n // ∀ z, IsEnd (Sliced.closure T n) z → OnComponent T n j z →
      isCrossEnd (Sliced.closure T n) z = false} := by
  classical
  have hW := hT.forward_basePoints.1
  obtain ⟨h₁, -, h₃, h₄⟩ := leadersAux_spec (Sliced.closure T n)
    ((allEnds (Sliced.closure T n)).filter (isMaxEnd (Sliced.closure T n))) []
  have hmem : ∀ g ∈ leaders (Sliced.closure T n),
      IsEnd (Sliced.closure T n) g ∧ isMaxEnd (Sliced.closure T n) g = true := fun g hg => by
    rcases h₁ g hg with h | h
    · simp at h
    · exact ⟨mem_allEnds_iff_isEnd.1 (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  have hright : ∀ g, IsEnd (Sliced.closure T n) g → isMaxEnd (Sliced.closure T n) g = true →
      (g.1, false, g.2.2 + 1) = Sliced.exit (Sliced.closure T n) g := by
    intro g hg hmax
    obtain ⟨P, side, loc, hP, hl, rfl⟩ := hg.exists_piece_endOf
    rw [isMaxEnd, hP.pieceAt_endOf hl] at hmax
    obtain ⟨row, l, e, r⟩ := P
    cases e <;> simp at hmax
    obtain rfl : loc = 0 := by
      rcases loc with _ | _ <;> simp at hmax ⊢
    obtain rfl : side = false := by cases side <;> simp [Elementary.ends] at hl ⊢
    rw [hP.exit_endOf hl]
    simp [Piece.endOf, Elementary.through]
  have hon : ∀ a g, IsEnd (Sliced.closure T n) a → IsEnd (Sliced.closure T n) g →
      isMaxEnd (Sliced.closure T n) g = true →
      (onOrbit (Sliced.closure T n) a g = true ↔
        ∀ j, OnComponent T n j a → OnComponent T n j g) := by
    intro a g ha hg hmax
    rw [onOrbit, hright g hg hmax, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (h | h) j hj
      · obtain ⟨i, rfl⟩ := exists_iterate_of_mem_orbit h
        exact hT.onComponent_iterate_next ha hj i
      · obtain ⟨i, hi⟩ := exists_iterate_of_mem_orbit h
        have h' := onComponent_exit (ha.iterate_next hW i) (hT.onComponent_iterate_next ha hj i)
        rwa [← hi, hg.exit_exit] at h'
    · intro h
      obtain ⟨j, hj⟩ := hT.exists_onComponent ha
      exact hT.mem_orbit_or_exit_mem_orbit ha hg hj (h j hj)
  have hp : ∀ g j, IsEnd (Sliced.closure T n) g → OnComponent T n j g →
      (((orbit (Sliced.closure T n) g).all fun x => !isCrossEnd (Sliced.closure T n) x) = true ↔
        ∀ z, IsEnd (Sliced.closure T n) z → OnComponent T n j z →
          isCrossEnd (Sliced.closure T n) z = false) := by
    intro g j hg hj
    rw [List.all_eq_true]
    constructor
    · intro h z hz hzj
      rcases hT.mem_orbit_or_exit_mem_orbit hg hz hj hzj with h' | h'
      · simpa using h _ h'
      · simpa [hz.isCrossEnd_exit] using h _ h'
    · intro h x hx
      obtain ⟨i, rfl⟩ := exists_iterate_of_mem_orbit hx
      simp [h _ (hg.iterate_next hW i) (hT.onComponent_iterate_next hg hj i)]
  have hnd : (leaders (Sliced.closure T n)).Nodup := by
    refine List.Pairwise.imp_of_mem ?_ (h₄ List.Pairwise.nil)
    intro a b ha _ h hab
    subst hab
    obtain ⟨hE, hmax⟩ := hmem a ha
    rw [(hon a a hE hE hmax).2 fun _ h => h] at h
    exact Bool.noConfusion h
  choose c hc using fun g : {g // g ∈ leaders (Sliced.closure T n)} =>
    hT.exists_onComponent (hmem g g.2).1
  rw [← List.toFinset_card_of_nodup (hnd.filter _), ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun g =>
    ⟨c ⟨g.1, (List.mem_filter.1 (List.mem_toFinset.1 g.2)).1⟩,
      (hp _ _ (hmem g.1 (List.mem_filter.1 (List.mem_toFinset.1 g.2)).1).1
        (hc ⟨g.1, (List.mem_filter.1 (List.mem_toFinset.1 g.2)).1⟩)).1
          (List.mem_filter.1 (List.mem_toFinset.1 g.2)).2⟩) ⟨?_, ?_⟩)
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    obtain ⟨ha', -⟩ := List.mem_filter.1 (List.mem_toFinset.1 ha)
    obtain ⟨hb', -⟩ := List.mem_filter.1 (List.mem_toFinset.1 hb)
    have hab' : c ⟨a, ha'⟩ = c ⟨b, hb'⟩ := congrArg Subtype.val hab
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Subtype.ext h)
    have hsym : ∀ x y (hx : x ∈ leaders (Sliced.closure T n))
        (hy : y ∈ leaders (Sliced.closure T n)), c ⟨x, hx⟩ = c ⟨y, hy⟩ →
        onOrbit (Sliced.closure T n) x y = true := fun x y hx hy h =>
      (hon x y (hmem x hx).1 (hmem y hy).1 (hmem y hy).2).2 fun j hj => by
        rw [hT.onComponent_unique (hmem x hx).1 hj (hc ⟨x, hx⟩), h]
        exact hc ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_iff_getElem.1 ha'
    obtain ⟨y, hy, rfl⟩ := List.mem_iff_getElem.1 hb'
    have hpw := List.pairwise_iff_getElem.1 (h₄ List.Pairwise.nil)
    rcases Nat.lt_trichotomy x y with h | h | h
    · have := hpw x y hx hy h
      exact Bool.noConfusion ((hsym _ _ ha' hb' hab').symm.trans this)
    · subst h
      exact hne' rfl
    · have := hpw y x hy hx h
      exact Bool.noConfusion ((hsym _ _ hb' ha' hab'.symm).symm.trans this)
  · rintro ⟨j, hj⟩
    obtain ⟨z, hz, hmax, hzj⟩ := hT.exists_isMaxEnd j
    obtain ⟨a, ha, haz⟩ := h₃ z (List.mem_filter.2 ⟨mem_allEnds_iff_isEnd.2 hz, hmax⟩)
    have haj : c ⟨a, ha⟩ = j := by
      refine hT.onComponent_unique hz ?_ hzj
      rcases haz with rfl | h
      · exact hc ⟨a, ha⟩
      · exact (hon a z (hmem a ha).1 hz hmax).1 h _ (hc ⟨a, ha⟩)
    refine ⟨⟨a, List.mem_toFinset.2 (List.mem_filter.2 ⟨ha, ?_⟩)⟩, Subtype.ext haj⟩
    exact (hp a j (hmem a ha).1 (haj ▸ hc ⟨a, ha⟩)).2 hj

/-- The darts of the code of the closed word at the ends of its crossings. -/
theorem closureDartEnd_spec :
    Function.Injective (closureDartEnd T n) ∧
      (∀ d, IsEnd (Sliced.closure T n) (closureDartEnd T n d) ∧
        isCrossEnd (Sliced.closure T n) (closureDartEnd T n d) = true) ∧
      (∀ z, IsEnd (Sliced.closure T n) z → isCrossEnd (Sliced.closure T n) z = true →
        ∃ d, closureDartEnd T n d = z) ∧
      (∀ d, closureDartEnd T n ((toPD (Sliced.closure T n)).opp d) =
        Sliced.exit (Sliced.closure T n) (closureDartEnd T n d)) ∧
      (∀ d, FirstCross (Sliced.closure T n) (Sliced.cross (closureDartEnd T n d))
        (closureDartEnd T n ((toPD (Sliced.closure T n)).edge d))) ∧
      (toPD (Sliced.closure T n)).loops = ((leaders (Sliced.closure T n)).filter fun g =>
        (orbit (Sliced.closure T n) g).all fun x => !isCrossEnd (Sliced.closure T n) x).length := by
  have hW := hT.forward_basePoints.1
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, toPD (Sliced.closure T n) = Q₀ := ⟨_, rfl⟩
  have hval := hQ₀
  rw [toPD_eq] at hval
  dsimp only at hval
  rw [dif_pos ⟨hW, hT.edgeFun_closure⟩] at hval
  unfold closureDartEnd
  rw [hQ₀]
  subst hval
  refine ⟨dartEnd_injective, fun d => mem_dartEnds_iff.1 (dartEnd_mem d),
    fun z hz hc => exists_dartEnd_eq (mem_dartEnds_iff.2 ⟨hz, hc⟩), fun d => ?_, fun d => ?_, rfl⟩
  · obtain ⟨c, i⟩ := d
    obtain ⟨j, s₁, e, s₂, hrow, he, h0, h1, h2, h3⟩ := exists_piece_dartEnd c
    show dartEnd _ (c, i + 2) = Sliced.exit _ (dartEnd _ (c, i))
    have hP : (⟨j, s₁, e, s₂⟩ : Piece).Mem (Sliced.closure T n) := hrow
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have hl : ∀ side loc, loc < 2 → loc < e.ends side := fun side loc h => by
      revert he
      cases e <;> simp [Elementary.isCross, Elementary.ends]
      all_goals cases side <;> omega
    have hx : ∀ side loc, loc < 2 → Sliced.exit (Sliced.closure T n)
        ((⟨j, s₁, e, s₂⟩ : Piece).endOf side loc) =
          (⟨j, s₁, e, s₂⟩ : Piece).endOf (!side) (1 - loc) := fun side loc h => by
      rw [hP.exit_endOf (hl side loc h)]
      revert he
      cases e <;> simp [Elementary.isCross, Elementary.through]
    rcases key i with rfl | rfl | rfl | rfl
    · rw [show (0 : ZMod 4) + 2 = 2 from rfl, h0, h2]
      exact (hx false 0 (by omega)).symm
    · rw [show (1 : ZMod 4) + 2 = 3 from rfl, h1, h3]
      exact (hx false 1 (by omega)).symm
    · rw [show (2 : ZMod 4) + 2 = 0 from rfl, h2, h0]
      exact (hx true 1 (by omega)).symm
    · rw [show (3 : ZMod 4) + 2 = 1 from rfl, h3, h1]
      exact (hx true 0 (by omega)).symm
  · show FirstCross _ (Sliced.cross (dartEnd _ d)) (dartEnd _ (edgeFun _ d))
    obtain ⟨hd, hc⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    rw [dartEnd_edgeFun hW]
    exact firstCross_walk hW hd hc

/-- The loops of the code of the closed word. -/
theorem loops_toPD_closure : (toPD (Sliced.closure T n)).loops =
    Nat.card {j : Fin n // ∀ z, IsEnd (Sliced.closure T n) z → OnComponent T n j z →
      isCrossEnd (Sliced.closure T n) z = false} :=
  hT.closureDartEnd_spec.2.2.2.2.2.trans hT.length_filter_leaders

/-- The component does not change along an arc of the code. -/
theorem onComponent_edge {j : Fin n} (d : (toPD (Sliced.closure T n)).Dart)
    (h : OnComponent T n j (closureDartEnd T n d)) :
    OnComponent T n j (closureDartEnd T n ((toPD (Sliced.closure T n)).edge d)) := by
  obtain ⟨-, hE, -, -, hedge, -⟩ := hT.closureDartEnd_spec
  obtain ⟨k, -, -, hk⟩ := hedge d
  rw [← hk]
  exact hT.onComponent_iterate_next ((hE d).1.cross hT.forward_basePoints.1)
    (hT.onComponent_cross (hE d).1 h) k

/-- The component does not change across a crossing of the code. -/
theorem onComponent_opp {j : Fin n} (d : (toPD (Sliced.closure T n)).Dart)
    (h : OnComponent T n j (closureDartEnd T n d)) :
    OnComponent T n j (closureDartEnd T n ((toPD (Sliced.closure T n)).opp d)) := by
  obtain ⟨-, hE, -, hopp, -, -⟩ := hT.closureDartEnd_spec
  rw [hopp]
  exact onComponent_exit (hE d).1 h

/-- Darts on one component are joined by arcs and crossings. -/
theorem circleSetoid_of_onComponent {j : Fin n} {d d' : (toPD (Sliced.closure T n)).Dart}
    (h : OnComponent T n j (closureDartEnd T n d))
    (h' : OnComponent T n j (closureDartEnd T n d')) :
    StateCircles.circleSetoid (toPD (Sliced.closure T n)).edge (toPD (Sliced.closure T n)).opp
      d d' := by
  obtain ⟨hinj, hE, hsurj, hopp, hedge, -⟩ := hT.closureDartEnd_spec
  have hW := hT.forward_basePoints.1
  have key : ∀ i, ∀ a b : (toPD (Sliced.closure T n)).Dart,
      (Sliced.next (Sliced.closure T n))^[i] (closureDartEnd T n a) = closureDartEnd T n b →
      StateCircles.circleSetoid (toPD (Sliced.closure T n)).edge
        (toPD (Sliced.closure T n)).opp a b := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro a b hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hinj hi]
      · obtain ⟨k, hk, -, hk'⟩ := hedge ((toPD (Sliced.closure T n)).opp a)
        rw [hopp] at hk hk'
        have hle : k + 1 ≤ i := by
          by_contra hlt
          have := hk (i - 1) (by omega)
          rw [show Sliced.cross (Sliced.exit _ (closureDartEnd T n a)) =
              Sliced.next (Sliced.closure T n) (closureDartEnd T n a) from rfl,
            ← Function.iterate_succ_apply, show (i - 1).succ = i by omega, hi,
            (hE b).2] at this
          exact Bool.noConfusion this
        refine Setoid.trans' _ ?_
          (ih (i - (k + 1)) (by omega) ((toPD (Sliced.closure T n)).edge
            ((toPD (Sliced.closure T n)).opp a)) b ?_)
        · exact Setoid.trans' _ (StateCircles.circleSetoid_right _ _ a)
            (StateCircles.circleSetoid_left _ _ _)
        · rw [← hk', show Sliced.cross (Sliced.exit _ (closureDartEnd T n a)) =
              Sliced.next (Sliced.closure T n) (closureDartEnd T n a) from rfl,
            ← Function.iterate_succ_apply, ← Function.iterate_add_apply,
            show i - (k + 1) + (k + 1) = i by omega, hi]
  rcases hT.mem_orbit_or_exit_mem_orbit (hE d).1 (hE d').1 h h' with hm | hm
  · obtain ⟨i, hi⟩ := exists_iterate_of_mem_orbit hm
    exact key i d d' hi.symm
  · obtain ⟨i, hi⟩ := exists_iterate_of_mem_orbit hm
    rw [← hopp] at hi
    exact Setoid.trans' _ (key i d ((toPD (Sliced.closure T n)).opp d') hi.symm)
      (Setoid.symm' _ (StateCircles.circleSetoid_right _ _ d'))

/-- The code of the closed word has one component for each component of the tangle. -/
theorem numComponentsB_toPD_closure : (toPD (Sliced.closure T n)).numComponentsB = n := by
  classical
  obtain ⟨-, hE, hsurj, -, -, -⟩ := hT.closureDartEnd_spec
  choose comp hcomp using fun d => hT.exists_onComponent (hE d).1
  have hle : StateCircles.circleSetoid (toPD (Sliced.closure T n)).edge
      (toPD (Sliced.closure T n)).opp ≤ Setoid.ker comp :=
    StateCircles.circleSetoid_le
      (fun x => hT.onComponent_unique (hE _).1 (hT.onComponent_edge x (hcomp x)) (hcomp _))
      (fun x => hT.onComponent_unique (hE _).1 (hT.onComponent_opp x (hcomp x)) (hcomp _))
  let q : Fin n → Prop := fun j => ∀ z, IsEnd (Sliced.closure T n) z → OnComponent T n j z →
    isCrossEnd (Sliced.closure T n) z = false
  have hcross : StateCircles.numCircles (toPD (Sliced.closure T n)).edge
      (toPD (Sliced.closure T n)).opp = Nat.card {j : Fin n // ¬ q j} := by
    let φ : Quotient (StateCircles.circleSetoid (toPD (Sliced.closure T n)).edge
        (toPD (Sliced.closure T n)).opp) → {j : Fin n // ¬ q j} :=
      Quotient.lift (fun d => ⟨comp d, fun h => by
        have := h _ (hE d).1 (hcomp d)
        rw [(hE d).2] at this
        exact Bool.noConfusion this⟩) fun a b h => Subtype.ext (hle h)
    refine Nat.card_eq_of_bijective φ ⟨fun x y h => ?_, ?_⟩
    · induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          have hab : comp a = comp b := congrArg Subtype.val h
          exact Quotient.sound (hT.circleSetoid_of_onComponent (hcomp a) (hab ▸ hcomp b))
    · rintro ⟨j, hj⟩
      simp only [q, not_forall, exists_prop, Bool.not_eq_false] at hj
      obtain ⟨z, hz, hzj, hzc⟩ := hj
      obtain ⟨d, rfl⟩ := hsurj z hz hzc
      exact ⟨Quotient.mk _ d, Subtype.ext (hT.onComponent_unique hz (hcomp d) hzj)⟩
  rw [PD.numComponents_eq, hcross, hT.loops_toPD_closure]
  show Nat.card {j : Fin n // ¬ q j} + Nat.card {j : Fin n // q j} = n
  rw [add_comm, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl q), Nat.card_fin]

end IsBottomTangle

end Sliced

end Diagram
