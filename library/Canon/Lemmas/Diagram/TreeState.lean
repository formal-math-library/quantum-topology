/-
Diagrams in which the circles of a state form a tree.
-/
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.Diagram.BigonSmoothings
import Canon.Lemmas.Khovanov.Resolution
import Canon.Lemmas.Khovanov.Odd.EvenEdge
import Canon.Lemmas.Khovanov.PlanarCube

/-!
# Tree states

A state `s` of a diagram and a set `T` of crossings with the `0`-smoothing in `s` form a tree
state when the circles of `s`, joined along the crossings of `T`, form a tree.  Smoothing a
crossing outside `T` as in `s` keeps a tree state, and when `T` consists of all crossings a leaf of
the tree is a curl, so the diagram is a diagram of the unknot.  Ozsváth and Szabó use this for
the spanning trees of the cube of resolutions.

## Main definitions

* `Diagram.PD.IsTreeState D s T`.

## Main results

* `Diagram.PD.IsTreeState.resolve`: smoothing outside the tree.
* `Diagram.PD.IsTreeState.exists_addsCurl`: a leaf is a curl.
* `Diagram.PD.IsTreeState.reidemeisterEquivalent`: a tree on all crossings gives the unknot.
-/

namespace Diagram

namespace PD

/-- Two circles of a state that meet at a crossing of `T`. -/
def MeetAlong (D : PD) (s : D.State) (T : Finset D.Crossing) (A B : D.Circle s) : Prop :=
  ∃ k ∈ T, A = D.dartCircle s (k, 0) ∧ B = D.dartCircle s (k, 2)

/-- The crossings of `T` have the `0`-smoothing in `s`, and the circles of `s` joined along them
form a tree: they are connected and one more than the crossings. -/
structure IsTreeState (D : PD) (s : D.State) (T : Finset D.Crossing) : Prop where
  /-- The crossings of the tree have the `0`-smoothing. -/
  eq_false : ∀ k ∈ T, s k = false
  /-- There is one circle more than crossings in the tree. -/
  card_eq : Fintype.card (D.Circle s) = T.card + 1
  /-- The tree connects all circles. -/
  connected : ∀ A B : D.Circle s, Relation.EqvGen (D.MeetAlong s T) A B

/-- The crossings of a set that are left when the crossing `c` is smoothed. -/
noncomputable def resolveSet (D : PD) (c : D.Crossing) (b : Bool) (T : Finset D.Crossing) :
    Finset (D.resolve c b).Crossing :=
  T.preimage (skip c) (skip_injective c).injOn

/-- Membership in the crossings that are left. -/
theorem mem_resolveSet {D : PD} {c : D.Crossing} {b : Bool} {T : Finset D.Crossing}
    {j : (D.resolve c b).Crossing} : j ∈ D.resolveSet c b T ↔ skip c j ∈ T :=
  Finset.mem_preimage

/-- Connected circles are equal or each of them meets a crossing of `T`. -/
theorem eq_or_meets_of_eqvGen {D : PD} {s : D.State} {T : Finset D.Crossing} {A B : D.Circle s}
    (h : Relation.EqvGen (D.MeetAlong s T) A B) :
    A = B ∨ ((∃ k ∈ T, A = D.dartCircle s (k, 0) ∨ A = D.dartCircle s (k, 2)) ∧
      ∃ k ∈ T, B = D.dartCircle s (k, 0) ∨ B = D.dartCircle s (k, 2)) := by
  induction h with
  | rel A B h =>
    obtain ⟨k, hk, hA, hB⟩ := h
    exact Or.inr ⟨⟨k, hk, Or.inl hA⟩, k, hk, Or.inr hB⟩
  | refl A => exact Or.inl rfl
  | symm A B _ ih => exact ih.imp Eq.symm And.symm
  | trans A B C _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    rcases ih' with rfl | ih'
    exacts [Or.inr ih, Or.inr ⟨ih.1, ih'.2⟩]

/-- **Smoothing outside the tree keeps a tree state.** -/
theorem IsTreeState.resolve {D : PD} {s : D.State} {T : Finset D.Crossing}
    (h : D.IsTreeState s T) {c : D.Crossing} (hc : c ∉ T) :
    (D.resolve c (s c)).IsTreeState (fun j => s (skip c j)) (D.resolveSet c (s c) T) := by
  classical
  have hcard : (D.resolveSet c (s c) T).card = T.card := by
    refine Finset.card_nbij (skip c) ?_ ?_ ?_
    · exact fun j hj => mem_resolveSet.1 hj
    · exact fun a _ b _ e => skip_injective c e
    · intro k hk
      have hne : k ≠ c := fun e => hc (e ▸ hk)
      exact ⟨unskip c k hne, mem_resolveSet.2 ((skip_unskip c k hne).symm ▸ hk),
        skip_unskip c k hne⟩
  let e : (D.resolve c (s c)).Circle (fun j => s (skip c j)) ≃ D.Circle s :=
    Equiv.ofBijective (KhovanovB.resolveCircle D c (s c) s)
      ⟨KhovanovB.resolveCircle_injective rfl, KhovanovB.resolveCircle_surjective rfl⟩
  refine ⟨fun j hj => h.eq_false _ (mem_resolveSet.1 hj), ?_, fun A B => ?_⟩
  · rw [Fintype.card_congr e, h.card_eq, hcard]
  · have key : ∀ {A B : D.Circle s}, Relation.EqvGen (D.MeetAlong s T) A B →
        Relation.EqvGen ((D.resolve c (s c)).MeetAlong (fun j => s (skip c j))
          (D.resolveSet c (s c) T)) (e.symm A) (e.symm B) := by
      intro A B hAB
      induction hAB with
      | rel A B hAB =>
        obtain ⟨k, hk, rfl, rfl⟩ := hAB
        have hne : k ≠ c := fun h' => hc (h' ▸ hk)
        have hd : ∀ i, e.symm (D.dartCircle s (k, i)) =
            (D.resolve c (s c)).dartCircle (fun j => s (skip c j)) (unskip c k hne, i) :=
          fun i => by
          refine e.symm_apply_eq.2 ((KhovanovB.resolveCircle_dartCircle rfl _).trans ?_).symm
          exact congrArg (fun k' => D.dartCircle s (k', i)) (skip_unskip c k hne)
        exact Relation.EqvGen.rel _ _ ⟨unskip c k hne,
          mem_resolveSet.2 ((skip_unskip c k hne).symm ▸ hk), hd 0, hd 2⟩
      | refl A => exact Relation.EqvGen.refl _
      | symm A B _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'
    have := key (h.connected (e A) (e B))
    rwa [e.symm_apply_apply, e.symm_apply_apply] at this

/-- Every dart of a crossing lies on the circle of its dart `0` or of its dart `2`. -/
theorem dartCircle_eq_zero_or_two (D : PD) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    D.dartCircle s (c, i) = D.dartCircle s (c, 0) ∨
      D.dartCircle s (c, i) = D.dartCircle s (c, 2) := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  · exact Or.inl rfl
  · rw [← D.dartCircle_smooth s (c, 1)]
    unfold smooth
    split
    exacts [Or.inr rfl, Or.inl rfl]
  · exact Or.inr rfl
  · rw [← D.dartCircle_smooth s (c, 3)]
    unfold smooth
    split
    exacts [Or.inl rfl, Or.inr rfl]

/-- **A tree on all crossings has a leaf**: a crossing at which one arc of the `0`-smoothing is a
circle by itself, apart from the other circle of the crossing. -/
theorem IsTreeState.exists_leaf {D : PD} (h : D.IsTreeState (fun _ => false) Finset.univ)
    (hn : 0 < D.numCrossings) :
    ∃ (k : D.Crossing) (j : ZMod 4), D.edge (k, j) = D.smooth (fun _ => false) (k, j) ∧
      D.dartCircle (fun _ => false) (k, 0) ≠ D.dartCircle (fun _ => false) (k, 2) := by
  classical
  let half : D.Crossing × Bool → D.Circle (fun _ => false) := fun x =>
    D.dartCircle _ (x.1, if x.2 = true then 2 else 0)
  have hcard : Fintype.card (D.Crossing × Bool) <
      2 * Fintype.card (D.Circle fun _ => false) := by
    rw [Fintype.card_prod, Fintype.card_bool, h.card_eq, Finset.card_univ]
    omega
  obtain ⟨A, hA⟩ : ∃ A, (Finset.univ.filter fun x => half x = A).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have h1 := Finset.card_eq_sum_card_fiberwise (f := half) (s := Finset.univ) (t := Finset.univ)
      fun x _ => Finset.mem_univ _
    have h2 : (Finset.univ : Finset (D.Circle fun _ => false)).card * 2 ≤
        ∑ A, (Finset.univ.filter fun x => half x = A).card :=
      Finset.card_nsmul_le_sum _ _ 2 fun A _ => hall A
    rw [← h1, Finset.card_univ, Finset.card_univ] at h2
    omega
  have huniq : ∀ {x y}, half x = A → half y = A → x = y := fun hx hy =>
    Finset.card_le_one.1 hA _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩) _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  have hmeet : ∃ x, half x = A := by
    have : 1 < Fintype.card (D.Circle fun _ => false) := by
      rw [h.card_eq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B, hB⟩ := Fintype.exists_ne_of_one_lt_card this A
    rcases eq_or_meets_of_eqvGen (h.connected A B) with e | ⟨⟨k, -, e | e⟩, -⟩
    · exact absurd e.symm hB
    · exact ⟨(k, false), e.symm⟩
    · exact ⟨(k, true), e.symm⟩
  obtain ⟨⟨k, b⟩, hk⟩ := hmeet
  let j : ZMod 4 := if b = true then 2 else 0
  have hne : D.dartCircle (fun _ => false) (k, 0) ≠ D.dartCircle (fun _ => false) (k, 2) :=
    fun e => by
      have h01 : half (k, false) = half (k, true) := e
      have : half (k, !b) = A := by
        cases b
        · exact h01.symm.trans hk
        · exact h01.trans hk
      have := congrArg Prod.snd (huniq this hk)
      revert this
      cases b <;> simp
  refine ⟨k, j, ?_, hne⟩
  have hon : ∀ d : D.Dart, D.dartCircle _ d = A → d.1 = k ∧
      D.dartCircle (fun _ => false) d ≠ half (k, !b) := by
    rintro ⟨k', i⟩ hd
    have hother : half (k, !b) ≠ A := fun e => by
      have := congrArg Prod.snd (huniq e hk)
      revert this
      cases b <;> simp
    refine ⟨?_, hd ▸ hother.symm⟩
    rcases D.dartCircle_eq_zero_or_two (fun _ => false) k' i with e | e
    · exact congrArg Prod.fst (huniq (x := (k', false)) (e.symm.trans hd) hk)
    · exact congrArg Prod.fst (huniq (x := (k', true)) (e.symm.trans hd) hk)
  obtain ⟨hfst, hhalf⟩ := hon (D.edge (k, j)) ((D.dartCircle_edge (fun _ => false) _).trans hk)
  have hsm : ∀ i, D.smooth (fun _ => false) (k, i) =
      (k, if D.isOver (k, i) = false then i + 1 else i - 1) := fun i => by
    show (if D.isOver (k, i) = false then (k, i + 1) else (k, i - 1)) = _
    split <;> rfl
  obtain ⟨i, hi⟩ : ∃ i, D.edge (k, j) = (k, i) := ⟨_, Prod.ext hfst rfl⟩
  have hij : i ≠ j := fun e => D.edge_ne (k, j) (by rw [hi, e])
  rw [hi, hsm]
  rw [hi] at hhalf
  have hcirc : ∀ i', D.dartCircle (fun _ => false) (k, i') =
      D.dartCircle (fun _ => false) (D.smooth (fun _ => false) (k, i')) := fun i' =>
    (D.dartCircle_smooth (fun _ => false) _).symm
  have key : ∀ (v : Bool) (j i : ZMod 4), i ≠ j → i = (if v = false then j + 1 else j - 1) ∨
      i = j + 2 ∨ (if v = false then (j + 2) + 1 else (j + 2) - 1) = i := by decide
  have hov : D.isOver (k, j + 2) = D.isOver (k, j) := by
    rw [show j + 2 = j + 1 + 1 by rw [add_assoc]; rfl, D.isOver_rot, D.isOver_rot, Bool.not_not]
  have htwo : D.dartCircle (fun _ => false) (k, j + 2) = half (k, !b) := by
    show _ = D.dartCircle (fun _ => false) (k, _)
    cases b
    · simp [j]
    · simp [j, show (2 : ZMod 4) + 2 = 0 by decide]
  rcases key (D.isOver (k, j)) j i hij with e | e | e
  · rw [e]
  · exact absurd (by rw [e, htwo]) hhalf
  · refine absurd ?_ hhalf
    rw [← htwo, hcirc (j + 2), hsm, hov, e]

/-- The circles after smoothing all crossings but one as `0`, that one as `1`. -/
theorem IsTreeState.merge {D : PD} (h : D.IsTreeState (fun _ => false) Finset.univ)
    {k : D.Crossing}
    (hne : D.dartCircle (fun _ => false) (k, 0) ≠ D.dartCircle (fun _ => false) (k, 2)) :
    D.IsTreeState (Function.update (fun _ => false) k true) (Finset.univ.erase k) := by
  classical
  obtain ⟨-, f, hf, hfs, hfk, -⟩ :=
    KhovanovOdd.exists_circleMap_merge D.isPlanar (s := fun _ => false) (c := k) rfl hne
  have hd : ∀ d, f (D.dartCircle _ d) = D.dartCircle _ d := fun d => hf (D.edgeOf d)
  refine ⟨fun j hj => Function.update_of_ne (Finset.mem_erase.1 hj).1 _ _, ?_, fun A B => ?_⟩
  · rcases KhovanovB.PlanarCube.card_circle_update D.isPlanar (fun _ => false) k rfl with
      ⟨-, hc⟩ | ⟨e, -⟩
    · have := h.card_eq
      have hp : 0 < D.numCrossings := k.pos
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    · exact absurd e hne
  · obtain ⟨A, rfl⟩ := hfs A
    obtain ⟨B, rfl⟩ := hfs B
    have hAB := h.connected A B
    induction hAB with
    | rel A B hAB =>
      obtain ⟨j, -, rfl, rfl⟩ := hAB
      by_cases hj : j = k
      · subst hj
        rw [hfk]
        exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _
          ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, hd _, hd _⟩
    | refl A => exact Relation.EqvGen.refl _
    | symm A B _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **A leaf of a tree on all crossings is a curl**, and removing it leaves a tree on all
crossings. -/
theorem IsTreeState.exists_addsCurl {D : PD} (h : D.IsTreeState (fun _ => false) Finset.univ)
    (hn : 0 < D.numCrossings) :
    ∃ k : D.Crossing, AddsCurl true (D.resolve k true) D ∧
      (D.resolve k true).IsTreeState (fun _ => false) Finset.univ := by
  classical
  obtain ⟨k, j, hj, hne⟩ := h.exists_leaf hn
  obtain ⟨d, hdk, hd, hover⟩ : ∃ d : D.Dart,
      d.1 = k ∧ D.edge d = D.rot d ∧ D.isOver d = false := by
    by_cases hv : D.isOver (k, j) = false
    · exact ⟨(k, j), rfl, hj.trans (if_pos hv), hv⟩
    · have hp : D.smooth (fun _ => false) (k, j) = (k, j - 1) := if_neg hv
      refine ⟨(k, j - 1), rfl, ?_, ?_⟩
      · show D.edge (k, j - 1) = (k, j - 1 + 1)
        rw [← hp, ← hj, D.edge_edge, sub_add_cancel]
      · have hr := D.isOver_rot k (j - 1)
        rw [sub_add_cancel] at hr
        revert hr hv
        generalize D.isOver (k, j) = v
        generalize D.isOver (k, j - 1) = w
        revert v w
        decide
  subst hdk
  refine ⟨d.1, ⟨d, hd, hover, _, _, D.erasesVia_resolve_of_curl hd (β := true) hover⟩, ?_⟩
  have hm := (h.merge hne).resolve (c := d.1) (Finset.notMem_erase _ _)
  rw [Function.update_self] at hm
  have hs : (fun i => Function.update (fun _ : D.Crossing => false) d.1 true (skip d.1 i)) =
      fun _ => false := funext fun i => Function.update_of_ne (skip_ne d.1 i) _ _
  have hT : D.resolveSet d.1 true (Finset.univ.erase d.1) = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i =>
      mem_resolveSet.2 (Finset.mem_erase.2 ⟨skip_ne d.1 i, Finset.mem_univ _⟩)
  exact Eq.mp (congrArg₂ (D.resolve d.1 true).IsTreeState hs hT) hm

/-- **A diagram whose `0`-smoothings form a tree is a diagram of the unknot**: it can be carried
to the round circle by Reidemeister moves. -/
theorem IsTreeState.reidemeisterEquivalent {D : PD}
    (h : D.IsTreeState (fun _ => false) Finset.univ) {U : PD} (hU : U.numCrossings = 0)
    (hU' : U.loops = 1) : D.ReidemeisterEquivalent U := by
  suffices key : ∀ (n : ℕ) (D : PD), D.numCrossings = n →
      D.IsTreeState (fun _ => false) Finset.univ → D.ReidemeisterEquivalent U from key _ D rfl h
  intro n
  induction n with
  | zero =>
    intro D hD h
    have hl : Fintype.card (Fin D.loops) = Fintype.card (D.Circle fun _ => false) := by
      refine Fintype.card_of_bijective ⟨D.loopCircle_injective _, fun C => ?_⟩
      rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · exact (Fin.cast hD d.1).elim0
      · exact ⟨l, rfl⟩
    have h1 := h.card_eq
    rw [← hl, Fintype.card_fin, Finset.card_univ, Fintype.card_fin, hD] at h1
    refine Relation.ReflTransGen.single (Or.inl ⟨by rw [h1, hU'], finCongr (hD.trans hU.symm),
      fun _ => 0, fun c => (Fin.cast hD c).elim0, fun c => (Fin.cast hD c).elim0⟩)
  | succ n ih =>
    intro D hD h
    obtain ⟨k, hcurl, htree⟩ := h.exists_addsCurl (by omega)
    exact Relation.ReflTransGen.head (Or.inr (Or.inl (Or.inr ⟨true, hcurl⟩)))
      (ih _ (show D.numCrossings - 1 = n by omega) htree)

end PD

end Diagram
