import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Canon.Diagram.Reduced
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.Raw.Relabel

/-!
# Codes of link diagrams in the two parts of the library

The codes `Canon.UnorientedDiagram` fix the over strand of every crossing on the slots `1` and
`3`; the codes `Diagram.PD` carry an alternating labelling `isOver` and Euler's formula. A planar
`Canon.UnorientedDiagram` is read as a `Diagram.PD` by `Diagram.PD.ofUnoriented`, and a code
`Diagram.PD` as a `Canon.UnorientedDiagram` by `Diagram.PD.toUnoriented`, which turns the labels
at the crossings where the strand through the even darts passes over.

## Main results

* `Canon.UnorientedDiagram.isPlanar_iff_isPlanarPairing`: the two conditions of planarity agree.
* `Diagram.PD.isPlanar_toUnoriented`, `Diagram.PD.iso_ofUnoriented_toUnoriented`: the round trip
  gives the code back up to a relabelling.
* `Canon.UnorientedDiagram.IsIso.iso_ofUnoriented`: renumberings go to relabellings.
* `Diagram.PD.IsReduced.toUnoriented`, `Diagram.PD.IsAlternating.toUnoriented`: reduced and
  alternating codes stay so.
-/

namespace Canon.UnorientedDiagram

variable (D : UnorientedDiagram)

/-- The edges of a code as a pairing of darts whose places at a crossing are numbered in
`ZMod 4`. -/
def dartEdge (d : Fin D.numCrossings × ZMod 4) : Fin D.numCrossings × ZMod 4 := D.edge d

/-- The pairing of darts of a code is an involution. -/
theorem dartEdge_dartEdge (d : Fin D.numCrossings × ZMod 4) : D.dartEdge (D.dartEdge d) = d :=
  D.edge_edge d

/-- The faces of a code, counted by classes and by cycles of a permutation. -/
theorem numFaces_eq_faceCount :
    D.numFaces = _root_.Diagram.faceCount D.dartEdge D.dartEdge_dartEdge := by
  classical
  set σ : Equiv.Perm (Fin D.numCrossings × ZMod 4) :=
    _root_.Diagram.quarterTurn D.numCrossings *
      Function.Involutive.toPerm D.dartEdge D.dartEdge_dartEdge
  have hσ : ∀ x, σ x = D.turn (D.edge x) := fun _ => rfl
  refine (numClassesUnder_eq_card_quotient (f := fun x => D.turn (D.edge x)) (g := id)
    (fun a b hab => σ.injective ((hσ a).trans (hab.trans (hσ b).symm)))
    Function.injective_id).trans
      (Eq.trans ?_ (_root_.Diagram.numCycles_eq_natCard_sameCycle σ).symm)
  refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun a b => ?_)
  constructor
  · intro hab
    show σ.SameCycle a b
    induction hab with
    | rel a b h =>
      rcases h with h | h
      · exact ⟨1, by rw [zpow_one]; exact (hσ a).trans h⟩
      · exact h ▸ Equiv.Perm.SameCycle.refl σ a
    | refl a => exact Equiv.Perm.SameCycle.refl σ a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  · intro hab
    obtain ⟨k, -, hk⟩ := Equiv.Perm.SameCycle.exists_pow_eq' (f := σ) hab
    have step : ∀ m : ℕ, Relation.EqvGen
        (fun x y => D.turn (D.edge x) = y ∨ id x = y) a ((σ ^ m) a) := by
      intro m
      induction m with
      | zero => exact .refl _
      | succ m ih =>
        refine .trans _ _ _ ih (.rel _ _ (Or.inl ?_))
        rw [pow_succ']
        exact (hσ ((σ ^ m) a)).symm
    have hs := step k
    exact (congrArg (fun z => Relation.EqvGen
      (fun x y => D.turn (D.edge x) = y ∨ id x = y) a z) hk).mp hs

/-- The crossings reached along arcs, from the point of view of the classes of slots. -/
theorem numClassesUnder_turn_eq_pieceCount :
    numClassesUnder D.edge D.turn = _root_.Diagram.pieceCount D.dartEdge := by
  classical
  have hturn : D.turn.Injective := fun a b hab => by
    simpa [turn, Prod.ext_iff] using hab
  rw [numClassesUnder_eq_card_quotient D.edge.injective hturn]
  let R : Fin D.numCrossings → Fin D.numCrossings → Prop :=
    fun c c' => ∃ i, (D.edge (c, i)).1 = c'
  have hball : ∀ c k x, x ∈ _root_.Diagram.reach D.dartEdge c k →
      Relation.EqvGen R c x := by
    intro c k
    induction k with
    | zero =>
      intro x hx
      rw [_root_.Diagram.reach, Finset.mem_singleton] at hx
      exact hx ▸ .refl _
    | succ k ih =>
      intro x hx
      simp only [_root_.Diagram.reach, dartEdge, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image,
        Finset.mem_univ, true_and] at hx
      rcases hx with hx | ⟨y, hy, i, hi⟩
      · exact ih x hx
      · exact .trans _ _ _ (ih y hy) (.rel _ _ ⟨i, hi⟩)
  have hiff : ∀ x y, generatedSetoid D.edge D.turn x y ↔ Relation.EqvGen R x.1 y.1 := by
    intro x y
    constructor
    · intro h
      induction h with
      | rel a b h =>
        rcases h with rfl | rfl
        · exact .rel _ _ ⟨a.2, rfl⟩
        · exact .refl _
      | refl a => exact .refl _
      | symm a b _ ih => exact .symm _ _ ih
      | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
    · have around : ∀ (c : Fin D.numCrossings) (i j : Fin 4),
          generatedSetoid D.edge D.turn (c, i) (c, j) := by
        intro c i
        have hs : ∀ j : Fin 4, generatedSetoid D.edge D.turn (c, j) (c, j + 1) :=
          fun j => .rel _ _ (Or.inr rfl)
        intro j
        have h0 : ∀ j : Fin 4, generatedSetoid D.edge D.turn (c, 0) (c, j) := by
          intro j
          have h1 : generatedSetoid D.edge D.turn (c, 0) (c, 1) := hs 0
          have h2 : generatedSetoid D.edge D.turn (c, 0) (c, 2) := .trans _ _ _ h1 (hs 1)
          have h3 : generatedSetoid D.edge D.turn (c, 0) (c, 3) := .trans _ _ _ h2 (hs 2)
          fin_cases j
          exacts [.refl _, h1, h2, h3]
        exact .trans _ _ _ (.symm _ _ (h0 i)) (h0 j)
      have lift : ∀ c c', Relation.EqvGen R c c' →
          ∀ i j, generatedSetoid D.edge D.turn (c, i) (c', j) := by
        intro c c' h
        induction h with
        | rel a b h =>
          obtain ⟨k, rfl⟩ := h
          intro i j
          exact .trans _ _ _ (.trans _ _ _ (around a i k) (.rel _ (D.edge (a, k)) (Or.inl rfl)))
            (around (D.edge (a, k)).1 (D.edge (a, k)).2 j)
        | refl a => exact around a
        | symm a b _ ih => exact fun i j => .symm _ _ (ih j i)
        | trans a b c _ _ ih ih' => exact fun i j => .trans _ _ _ (ih i 0) (ih' 0 j)
      exact fun h => lift _ _ h x.2 y.2
  have hsymm : ∀ a b, R a b → R b a := by
    rintro a b ⟨i, rfl⟩
    exact ⟨(D.edge (a, i)).2, by rw [Prod.mk.eta, D.edge_edge]⟩
  have hclosed : ∀ c, ∀ x, Relation.EqvGen R c x →
      x ∈ _root_.Diagram.reach D.dartEdge c D.numCrossings := by
    intro c x h
    have hm : ∀ k y, y ∈ _root_.Diagram.reach D.dartEdge c k →
        ∀ z, R y z → z ∈ _root_.Diagram.reach D.dartEdge c (k + 1) := by
      intro k y hy z hz
      obtain ⟨i, hi⟩ := hz
      simp only [_root_.Diagram.reach, dartEdge, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inr ⟨y, hy, i, hi⟩
    have hstable : ∀ k, (_root_.Diagram.reach D.dartEdge c (k + 1) =
        _root_.Diagram.reach D.dartEdge c k) ∨
        k + 1 ≤ (_root_.Diagram.reach D.dartEdge c k).card := by
      intro k
      induction k with
      | zero => right; simp [_root_.Diagram.reach]
      | succ k ih =>
        rcases ih with h | h
        · left
          conv_lhs => rw [_root_.Diagram.reach, h]
          rfl
        · by_cases he : _root_.Diagram.reach D.dartEdge c (k + 1) =
              _root_.Diagram.reach D.dartEdge c k
          · left
            conv_lhs => rw [_root_.Diagram.reach, he]
            rfl
          · right
            have hlt := Finset.card_lt_card
              ((Finset.subset_union_left (s₁ := _root_.Diagram.reach D.dartEdge c k)
                (s₂ := (_root_.Diagram.reach D.dartEdge c k).biUnion
                  fun c' => Finset.univ.image fun i => (D.edge (c', i)).1)).lt_of_ne (Ne.symm he))
            change _ < (_root_.Diagram.reach D.dartEdge c (k + 1)).card at hlt
            omega
    have hfix : _root_.Diagram.reach D.dartEdge c (D.numCrossings + 1) =
        _root_.Diagram.reach D.dartEdge c D.numCrossings := by
      rcases hstable D.numCrossings with h | h
      · exact h
      · have := Finset.card_le_univ (_root_.Diagram.reach D.dartEdge c D.numCrossings)
        simp at this
        omega
    have hiff2 : ∀ a b, Relation.EqvGen R a b →
        (a ∈ _root_.Diagram.reach D.dartEdge c D.numCrossings ↔
          b ∈ _root_.Diagram.reach D.dartEdge c D.numCrossings) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        exact ⟨fun ha => hfix ▸ hm _ a ha b h, fun hb => hfix ▸ hm _ b hb a (hsymm a b h)⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b d _ _ ih ih' => exact ih.trans ih'
    have hc : c ∈ _root_.Diagram.reach D.dartEdge c D.numCrossings := by
      have : ∀ k, c ∈ _root_.Diagram.reach D.dartEdge c k := fun k => by
        induction k with
        | zero => simp [_root_.Diagram.reach]
        | succ k ih => exact Finset.mem_union_left _ ih
      exact this _
    exact (hiff2 c x h).1 hc
  let F : Quotient (generatedSetoid D.edge D.turn) →
      {s // s ∈ Finset.univ.image fun c =>
        _root_.Diagram.reach D.dartEdge c D.numCrossings} :=
    Quotient.lift (fun x => ⟨_root_.Diagram.reach D.dartEdge x.1 D.numCrossings,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) fun a b hab => Subtype.ext <| by
        have h := (hiff a b).1 hab
        ext z
        exact ⟨fun hz => hclosed _ _ (.trans _ _ _ (.symm _ _ h) (hball _ _ z hz)),
          fun hz => hclosed _ _ (.trans _ _ _ h (hball _ _ z hz))⟩
  rw [_root_.Diagram.pieceCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective F ⟨?_, ?_⟩
  · intro p q hpq
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    refine Quotient.sound ((hiff a b).2 ?_)
    have hb := hclosed b.1 b.1 (.refl _)
    exact hball _ _ _ ((congrArg (b.1 ∈ ·) (Subtype.ext_iff.1 hpq)).mpr hb)
  · rintro ⟨s, hs⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨Quotient.mk _ (c, 0), rfl⟩

/-- A code is planar exactly when its edges pair the slots as on the sphere. -/
theorem isPlanar_iff_isPlanarPairing :
    D.IsPlanar ↔ _root_.Diagram.IsPlanarPairing D.dartEdge := by
  rw [_root_.Diagram.isPlanarPairing_iff D.dartEdge_dartEdge, IsPlanar, D.numFaces_eq_faceCount,
    D.numClassesUnder_turn_eq_pieceCount]

end Canon.UnorientedDiagram

namespace Diagram

namespace PD

/-- A planar code with over strands on the odd slots, as a code with labelled darts. -/
def ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) : PD where
  numCrossings := D.numCrossings
  edge := D.dartEdge
  edge_edge := D.dartEdge_dartEdge
  edge_ne d := D.edge_ne d
  isOver := overOfOdd fun _ => true
  isOver_rot := overOfOdd_rot _
  loops := D.numFreeCircles
  planar := ⟨D.isPlanar_iff_isPlanarPairing.1 h⟩

/-- The turn of the labels at a crossing that puts the over strand on the odd slots. -/
def slotShift (P : PD) (c : P.Crossing) : ZMod 4 := if P.oddOver c then 0 else 1

/-- The darts of a code, named so that the over strand lies on the odd slots. -/
def slotMap (P : PD) : Equiv.Perm P.Dart where
  toFun x := (x.1, x.2 + P.slotShift x.1)
  invFun d := (d.1, d.2 - P.slotShift d.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

/-- A code with labelled darts, as a code with the over strands on the odd slots. -/
def toUnoriented (P : PD) : Canon.UnorientedDiagram where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := P.slotMap.trans (P.edgePerm.trans P.slotMap.symm)
  edge_edge x := by
    show P.slotMap.symm (P.edge (P.slotMap (P.slotMap.symm (P.edge (P.slotMap x))))) = x
    exact (congrArg P.slotMap.symm ((congrArg P.edge (P.slotMap.apply_symm_apply _)).trans
      (P.edge_edge _))).trans (P.slotMap.symm_apply_apply x)
  edge_ne x h := P.edge_ne (P.slotMap x) ((Equiv.symm_apply_eq P.slotMap).1 h)

/-- The slot names carry the arcs to the edges. -/
theorem slotMap_edge_toUnoriented (P : PD) (x : P.Dart) :
    P.slotMap (P.toUnoriented.edge x) = P.edge (P.slotMap x) :=
  P.slotMap.apply_symm_apply _

/-- The odd slots are the over ones. -/
theorem isOver_slotMap (P : PD) (x : P.Dart) :
    P.isOver (P.slotMap x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  have key : ∀ (b : Bool) (s : ZMod 4),
      (decide (s + (if b then 0 else 1) = 1 ∨ s + (if b then 0 else 1) = 3) == b) =
        decide (s = 1 ∨ s = 3) := by decide
  exact (P.isOver_eq _ _).trans (key (P.oddOver x.1) x.2)

/-- The renamed code is planar. -/
theorem isPlanar_toUnoriented (P : PD) : P.toUnoriented.IsPlanar := by
  refine P.toUnoriented.isPlanar_iff_isPlanarPairing.2
    ⟨P.toUnoriented.dartEdge_dartEdge, ?_⟩
  refine planar_of_conj P.edge_edge P.toUnoriented.dartEdge_dartEdge P.slotMap.symm (Equiv.refl _)
    (fun _ => rfl) (fun d => Prod.ext rfl ?_) (fun d => ?_)
    ((isPlanarPairing_iff P.edge_edge).1 P.planar.out)
  · exact add_sub_right_comm _ _ _
  · refine (Equiv.eq_symm_apply P.slotMap).2 ?_
    exact (P.slotMap_edge_toUnoriented _).trans (congrArg P.edge (P.slotMap.apply_symm_apply d))

/-- Reading a code with the over strands on the odd slots and back gives a relabelled code. -/
theorem iso_ofUnoriented_toUnoriented (P : PD) :
    (ofUnoriented P.toUnoriented P.isPlanar_toUnoriented).Iso P := by
  refine ⟨rfl, Equiv.refl _, P.slotShift, fun c i => ?_, fun c i => ?_⟩
  · exact (P.slotMap_edge_toUnoriented (c, i)).symm
  · refine (P.isOver_slotMap (c, i)).trans ?_
    show _ = overOfOdd (fun _ => true) (c, i)
    simp [overOfOdd]

end PD

end Diagram

namespace Canon.UnorientedDiagram

/-- Renumberings of planar codes are relabellings of the codes with labelled darts. -/
theorem IsIso.iso_ofUnoriented {D D' : UnorientedDiagram} (h : D.IsIso D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    (_root_.Diagram.PD.ofUnoriented D hD).Iso (_root_.Diagram.PD.ofUnoriented D' hD') := by
  obtain ⟨hl, e, r, he⟩ := h
  refine ⟨hl, e, fun c => if r c then 2 else 0, fun c i => (he (c, i)).symm, fun c i => ?_⟩
  have key : ∀ (b : Bool) (i : ZMod 4),
      (decide (i + (if b then 2 else 0) = 1 ∨ i + (if b then 2 else 0) = 3) == true) =
        (decide (i = 1 ∨ i = 3) == true) := by decide
  exact key (r c) i

end Canon.UnorientedDiagram

namespace Diagram.PD

variable {P : PD}

/-- A code read with the over strands on the odd slots is alternating together with the code. -/
theorem IsAlternating.toUnoriented (h : P.IsAlternating) : P.toUnoriented.IsAlternating := by
  intro x
  have hx := h (P.slotMap x)
  have hx' := ((P.isOver_slotMap (P.toUnoriented.edge x)).symm.trans
    ((congrArg P.isOver (P.slotMap_edge_toUnoriented x)).trans hx)).trans
      (congrArg (!·) (P.isOver_slotMap x))
  have key : ∀ s t : Fin 4,
      decide (t = 1 ∨ t = 3) = !decide (s = 1 ∨ s = 3) → (s : ℕ) % 2 ≠ (t : ℕ) % 2 := by
    decide
  exact key _ _ hx'

/-- A code without nugatory crossing has none when it is read with the over strands on the odd
slots: the walk round the face at a corner of a crossing leads from one of the two darts at the
corner to the other without passing through the crossing. -/
theorem IsReduced.toUnoriented (h : P.IsReduced) : P.toUnoriented.IsReduced := by
  classical
  set U := P.toUnoriented with hU
  intro c hc
  have hturn : U.turn.Injective := fun a b hab => by
    simpa [Canon.UnorientedDiagram.turn, Prod.ext_iff] using hab
  have hexc : (U.turnExcept c).Injective := fun a b hab => by
    unfold Canon.UnorientedDiagram.turnExcept Canon.UnorientedDiagram.turn at hab
    split_ifs at hab with ha hb hb
    · exact hab
    · exact absurd ((congrArg Prod.fst hab).symm.trans ha) hb
    · exact absurd ((congrArg Prod.fst hab).trans hb) ha
    · simpa [Prod.ext_iff] using hab
  let f : Fin U.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4 := fun x => U.turn (U.edge x)
  set σ := P.rotPerm * P.edgePerm with hσdef
  have hσ : ∀ x, σ (P.slotMap x) = P.slotMap (f x) := by
    intro x
    show P.rot (P.edge (P.slotMap x)) = _
    rw [← slotMap_edge_toUnoriented]
    exact Prod.ext rfl (add_right_comm _ _ _)
  have hpow : ∀ (m : ℕ) x, (σ ^ m) (P.slotMap x) = P.slotMap (f^[m] x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [pow_succ']
      exact ((congrArg σ (ih x)).trans (hσ _)).trans
        (congrArg P.slotMap (Function.iterate_succ_apply' f m x).symm)
  have corner : ∀ i : Fin 4, Canon.generatedSetoid U.edge (U.turnExcept c) (c, i + 1) (c, i) := by
    intro i
    set x : Fin U.numCrossings × Fin 4 := (c, i + 1) with hx
    obtain ⟨N, hN, hNx⟩ : ∃ N, 0 < N ∧ f^[N] x = x := by
      refine ⟨orderOf σ, orderOf_pos σ, P.slotMap.injective ?_⟩
      exact (hpow (orderOf σ) x).symm.trans
        (congrArg (fun τ : Equiv.Perm P.Dart => τ (P.slotMap x)) (pow_orderOf_eq_one σ))
    have hex : ∃ N, (f^[N + 1] x).1 = c := ⟨N - 1, by
      rw [Nat.sub_add_cancel hN, hNx]⟩
    set m := Nat.find hex with hm
    have hm1 : (f^[m + 1] x).1 = c := Nat.find_spec hex
    have hmin : ∀ k, k < m → (f^[k + 1] x).1 ≠ c := fun k hk => Nat.find_min hex hk
    have hsame : f^[m + 1] x = x := by
      by_contra hne
      refine h c ⟨(P.slotMap (f^[m + 1] x)).2, (P.slotMap x).2, fun he => hne ?_, ?_⟩
      · exact P.slotMap.injective (Prod.ext (hm1.trans rfl) he)
      · have h1 : P.slotMap (f^[m + 1] x) = (c, (P.slotMap (f^[m + 1] x)).2) :=
          Prod.ext hm1 rfl
        have h2 : P.slotMap x = (c, (P.slotMap x).2) := rfl
        have hs : σ.SameCycle (P.slotMap (f^[m + 1] x)) (P.slotMap x) :=
          (congrArg (σ.SameCycle · (P.slotMap x)) (hpow (m + 1) x)).mp
            ((Equiv.Perm.sameCycle_pow_left (n := m + 1)).2 (Equiv.Perm.SameCycle.refl σ _))
        exact (congrArg₂ σ.SameCycle h1 h2).mp hs
    have along : ∀ k, k ≤ m → Canon.generatedSetoid U.edge (U.turnExcept c) x (f^[k] x) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih =>
        intro hk
        refine .trans _ _ _ (ih (by omega)) (.trans _ _ _ (.rel _ _ (Or.inl rfl))
          (.rel _ _ (Or.inr ?_)))
        have hne := hmin k (by omega)
        rw [Function.iterate_succ_apply'] at hne ⊢
        exact if_neg hne
    refine .trans _ _ _ (along m le_rfl) (.rel _ _ (Or.inl ?_))
    rw [Function.iterate_succ_apply'] at hsame
    refine hturn (hsame.trans ?_)
    rfl
  have hle : Canon.generatedSetoid U.edge U.turn ≤
      Canon.generatedSetoid U.edge (U.turnExcept c) := by
    refine Setoid.eqvGen_le ?_
    rintro a b (hab | hab)
    · exact .rel _ _ (Or.inl hab)
    · by_cases ha : a.1 = c
      · subst ha hab
        exact .symm _ _ (corner a.2)
      · exact .rel _ _ (Or.inr ((if_neg ha).trans hab))
  refine absurd hc (not_lt.2 ?_)
  rw [Canon.numClassesUnder_eq_card_quotient U.edge.injective hexc,
    Canon.numClassesUnder_eq_card_quotient U.edge.injective hturn]
  exact Setoid.card_quotient_le_of_le_o hle

end Diagram.PD
