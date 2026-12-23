import Canon.Jacobi.MarkedCharacters
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Tests of the graded set of marked diagrams

The empty diagram is in degree `0`, the marked struts in degree `1`, the marked tripods in
degree `2`, and a marked tree with two trivalent vertices in degree `3`.  The two marked struts
differ, a cyclic turn of the slots of a vertex gives the same element, and reversing one vertex
of the tree whose legs at each vertex are labelled `=` and `×` gives another one.
-/

namespace Jacobi

namespace MarkedCharactersTest

open SmallDiagram

/-- The slots of the vertex `v` turned one step. -/
theorem swap_swap_slot {V L : Type} [DecidableEq V] [DecidableEq L] (v u : V) (i : Fin 3) :
    Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (Sum.inl (u, i) : HalfEdge V L)) =
      Sum.inl (u, if u = v then i + 1 else i) := by
  by_cases h : u = v
  · subst h
    fin_cases i <;> simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def, h]

/-- The turn moves no univalent vertex. -/
theorem swap_swap_leg {V L : Type} [DecidableEq V] [DecidableEq L] (v : V) (l : L) :
    Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))
        (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (Sum.inr l : HalfEdge V L)) =
      Sum.inr l := by
  simp [Equiv.swap_apply_def]

/-- An element of degree `0`: the empty marked diagram. -/
theorem nonempty_zero : Nonempty (MarkedCharacters 0) :=
  ⟨MarkedCharacters.mk ⟨⟨TangleDiagram.empty Unit, fun _ => false, fun _ => rfl⟩, by
    show (Fintype.card Empty + Fintype.card Empty) / 2 = 0
    simp⟩⟩

/-- Degree `0` holds nothing but the empty diagram. -/
theorem subsingleton_zero : Subsingleton (MarkedCharacters 0) := by
  constructor
  intro x y
  induction x using Quot.ind with | mk M => ?_
  induction y using Quot.ind with | mk N => ?_
  have key : ∀ A : {A : MarkedDiagram // A.diagram.degree = 0},
      IsEmpty A.1.diagram.V ∧ IsEmpty A.1.diagram.L := by
    rintro ⟨A, hA⟩
    have hV : IsEmpty A.diagram.V := by
      refine ⟨fun v => ?_⟩
      obtain ⟨l, -⟩ := A.diagram.linked_leg v
      have h1 := Fintype.card_pos_iff.2 ⟨v⟩
      have h2 := Fintype.card_pos_iff.2 ⟨l⟩
      change (Fintype.card A.diagram.V + Fintype.card A.diagram.L) / 2 = 0 at hA
      omega
    refine ⟨hV, ⟨fun l => ?_⟩⟩
    have h2 : 1 < Fintype.card A.diagram.L := by
      rcases h : A.diagram.graph.pair (Sum.inr l) with ⟨v, i⟩ | m
      · exact isEmptyElim v
      · exact Fintype.one_lt_card_iff.2
          ⟨m, l, fun e => A.diagram.graph.pair_ne (Sum.inr l) (by rw [h, e])⟩
    change (Fintype.card A.diagram.V + Fintype.card A.diagram.L) / 2 = 0 at hA
    omega
  obtain ⟨hMV, hML⟩ := key M
  obtain ⟨hNV, hNL⟩ := key N
  have : IsEmpty (HalfEdge M.1.diagram.V M.1.diagram.L) := ⟨fun x => Sum.elim
    (fun p => hMV.false p.1) hML.false x⟩
  have : IsEmpty (HalfEdge N.1.diagram.V N.1.diagram.L) := ⟨fun x => Sum.elim
    (fun p => hNV.false p.1) hNL.false x⟩
  refine Quot.sound (Or.inl ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, ?_, ?_⟩)
  · exact Diagram.ext fun x => isEmptyElim x
  · exact fun x => isEmptyElim x

/-- The strut with the label `b` is a marked diagram of degree `1`. -/
def strutMarked (b : Bool) : {M : MarkedDiagram // M.diagram.degree = 1} :=
  ⟨⟨strut, fun _ => b, fun _ => rfl⟩,
    show (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1 by simp⟩

/-- A marked strut is in degree `1`: half the number of its vertices. -/
theorem nonempty_one : Nonempty (MarkedCharacters 1) :=
  ⟨MarkedCharacters.mk (strutMarked false)⟩

/-- The tripod is in degree `2`: its trivalent vertex counts as well as its legs. -/
theorem nonempty_two : Nonempty (MarkedCharacters 2) :=
  ⟨MarkedCharacters.mk ⟨⟨tripod, fun _ => false, fun _ => rfl⟩,
    show (Fintype.card Unit + Fintype.card (Fin 3)) / 2 = 2 by simp⟩⟩

/-- The labels are part of the element: the strut marked `=` and the strut marked `×` differ. -/
theorem strut_ne :
    ∀ (hc : ∀ x, (fun _ : HalfEdge strut.V strut.L => false) (strut.graph.pair x) = false)
      (hc' : ∀ x, (fun _ : HalfEdge strut.V strut.L => true) (strut.graph.pair x) = true)
      (h : TangleDiagram.degree strut = 1),
      (MarkedCharacters.mk ⟨⟨strut, fun _ => false, hc⟩, h⟩ : MarkedCharacters 1) ≠
        MarkedCharacters.mk ⟨⟨strut, fun _ => true, hc'⟩, h⟩ := by
  intro hc hc' h e
  let f : {M : MarkedDiagram // M.diagram.degree = 1} → Prop := fun M =>
    ∀ l, M.1.cross (Sum.inr l) = false
  have hf : ∀ M N : {M : MarkedDiagram // M.diagram.degree = 1},
      (M.1.Iso N.1 ∨ ∃ v, (M.1.swapSlots v 0 1).swapSlots v 1 2 = N.1) → f M = f N := by
    rintro ⟨M, hM⟩ ⟨N, hN⟩ (⟨u, g, -, hc⟩ | ⟨v, hv⟩)
    · have hl : ∀ l, N.cross (Sum.inr (g l)) = M.cross (Sum.inr l) := fun l => hc (Sum.inr l)
      refine propext ⟨fun hl' l => ?_, fun hl' l => ?_⟩
      · rw [← g.apply_symm_apply l, hl]
        exact hl' _
      · rw [← hl]
        exact hl' _
    · subst hv
      refine propext (forall_congr' fun l => ?_)
      show (M.cross (Sum.inr l) = false) ↔
        (M.cross (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))
          (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) (Sum.inr l))) = false)
      rw [swap_swap_leg]
  have h1 : f ⟨⟨strut, fun _ => false, hc⟩, h⟩ = f ⟨⟨strut, fun _ => true, hc'⟩, h⟩ := congrArg (Quot.lift f hf) e
  have h0 : f ⟨⟨strut, fun _ => false, hc⟩, h⟩ := fun _ => rfl
  have h2 : f ⟨⟨strut, fun _ => true, hc'⟩, h⟩ := h1 ▸ h0
  exact Bool.false_ne_true (h2 (0 : Fin 2)).symm

/-- A cyclic turn of the slots at a vertex keeps the element. -/
theorem turn_eq {d : ℕ} (M : {M : MarkedDiagram // M.diagram.degree = d}) (v : M.1.diagram.V) :
    (MarkedCharacters.mk M : MarkedCharacters d) =
      MarkedCharacters.mk ⟨(M.1.swapSlots v 0 1).swapSlots v 1 2, M.2⟩ :=
  Quot.sound (Or.inr ⟨v, rfl⟩)

/-- The tree has such labels, and is in degree `3`. -/
theorem exists_tree :
    TangleDiagram.degree (strandHTree () () () ()) = 3 ∧
      ∃ c : HalfEdge (Fin 2) (Fin 4) → Bool, (∀ x, c (hTreeGraph.pair x) = c x) ∧
        c (Sum.inl (0, 0)) = false ∧ c (Sum.inl (0, 1)) = false ∧ c (Sum.inl (0, 2)) = true ∧
        c (Sum.inl (1, 1)) = false ∧ c (Sum.inl (1, 2)) = true :=
  ⟨show (Fintype.card (Fin 2) + Fintype.card (Fin 4)) / 2 = 3 by simp,
    Sum.elim (fun p => decide (p.2 = 2)) (fun l => decide (l = 1 ∨ l = 3)), by decide⟩

/-- The tree is in degree `3`, and reversing one of its vertices gives another element when each
vertex carries, after the middle arc, a leg marked `=` and a leg marked `×`. -/
theorem tree_ne :
    ∀ (c : HalfEdge (Fin 2) (Fin 4) → Bool) (hc : ∀ x, c (hTreeGraph.pair x) = c x),
      c (Sum.inl (0, 0)) = false → c (Sum.inl (0, 1)) = false → c (Sum.inl (0, 2)) = true →
      c (Sum.inl (1, 1)) = false → c (Sum.inl (1, 2)) = true →
      ∀ h : TangleDiagram.degree (strandHTree () () () ()) = 3,
      (MarkedCharacters.mk ⟨⟨strandHTree () () () (), c, hc⟩, h⟩ : MarkedCharacters 3) ≠
        MarkedCharacters.mk ⟨MarkedDiagram.swapSlots ⟨strandHTree () () () (), c, hc⟩ (0 : Fin 2) 1 2, h⟩ := by
  intro c hc c00 c01 c02 c11 c12 h e
  let P : {M : MarkedDiagram // M.diagram.degree = 3} → Prop := fun M =>
    ∀ v i, (M.1.diagram.graph.pair (Sum.inl (v, i))).isLeft = true →
      M.1.cross (Sum.inl (v, i + 1)) = false
  have hP : ∀ M N : {M : MarkedDiagram // M.diagram.degree = 3},
      (M.1.Iso N.1 ∨ ∃ v, (M.1.swapSlots v 0 1).swapSlots v 1 2 = N.1) → P M = P N := by
    rintro ⟨M, hM⟩ ⟨N, hN⟩ (⟨u, g, hg, hc⟩ | ⟨v, hv⟩)
    · have hp : ∀ w i, (N.diagram.graph.pair (Sum.inl (u w, i))).isLeft =
          (M.diagram.graph.pair (Sum.inl (w, i))).isLeft := by
        intro w i
        rw [hg]
        simp only [Diagram.map, Equiv.trans_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
          Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_apply_apply, Sum.isLeft_map]
      have hl : ∀ w i, N.cross (Sum.inl (u w, i)) = M.cross (Sum.inl (w, i)) :=
        fun w i => hc (Sum.inl (w, i))
      refine propext ⟨fun hs w i => ?_, fun hs w i => ?_⟩
      · rw [← u.apply_symm_apply w, hp, hl]
        exact hs _ i
      · rw [← hp, ← hl]
        exact hs _ i
    · subst hv
      set ρ : Equiv.Perm (HalfEdge M.diagram.V M.diagram.L) :=
        Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) * Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
        with hρ
      have hslot : ∀ w i, ρ (Sum.inl (w, i)) = Sum.inl (w, if w = v then i + 1 else i) :=
        fun w i => swap_swap_slot v w i
      have hleft : ∀ x, (ρ.symm x).isLeft = x.isLeft := by
        intro x
        obtain ⟨y, rfl⟩ := ρ.surjective x
        rw [Equiv.symm_apply_apply]
        rcases y with ⟨w, i⟩ | l
        · rw [hslot]
          rfl
        · rw [show ρ (Sum.inr l) = Sum.inr l from swap_swap_leg v l]
      refine propext (forall_congr' fun w => ?_)
      show (∀ i, (M.diagram.graph.pair (Sum.inl (w, i))).isLeft = true →
          M.cross (Sum.inl (w, i + 1)) = false) ↔
        ∀ i, (ρ.symm (M.diagram.graph.pair (ρ (Sum.inl (w, i))))).isLeft = true →
          M.cross (ρ (Sum.inl (w, i + 1))) = false
      simp only [hleft, hslot]
      by_cases hw : w = v
      · simp only [hw, if_true]
        exact ⟨fun hs i => hs (i + 1), fun hs i => by simpa using hs (i - 1)⟩
      · simp only [hw, if_false]
  have h1 : P ⟨⟨strandHTree () () () (), c, hc⟩, h⟩ =
      P ⟨MarkedDiagram.swapSlots ⟨strandHTree () () () (), c, hc⟩ (0 : Fin 2) 1 2, h⟩ :=
    congrArg (Quot.lift P hP) e
  have h2 : P ⟨⟨strandHTree () () () (), c, hc⟩, h⟩ := by
    intro (v : Fin 2) (i : Fin 3) hi
    fin_cases v <;> fin_cases i <;>
      first | exact c01 | exact c11 | exact absurd hi (by decide : ¬ (false = true))
  have h3 := (h1 ▸ h2 : P ⟨MarkedDiagram.swapSlots
    ⟨strandHTree () () () (), c, hc⟩ (0 : Fin 2) 1 2, h⟩) (0 : Fin 2) 0 rfl
  exact Bool.false_ne_true (h3.symm.trans c02)

/-- Turning the three slots of one vertex of the tree gives the same element, although the middle
arc then sits in another slot: only the cyclic order at the vertex counts. -/
theorem tree_turn :
    ∀ (c : HalfEdge (Fin 2) (Fin 4) → Bool) (hc : ∀ x, c (hTreeGraph.pair x) = c x)
      (h : TangleDiagram.degree (strandHTree () () () ()) = 3),
      (MarkedCharacters.mk ⟨⟨strandHTree () () () (), c, hc⟩, h⟩ : MarkedCharacters 3) =
        MarkedCharacters.mk ⟨MarkedDiagram.swapSlots (MarkedDiagram.swapSlots
          ⟨strandHTree () () () (), c, hc⟩ (0 : Fin 2) 0 1) (0 : Fin 2) 1 2, h⟩ :=
  fun _ _ _ => Quot.sound (Or.inr ⟨(0 : Fin 2), rfl⟩)

/-- The order in which the legs are listed does not matter: the strut listed backwards is the
same element. -/
theorem strut_permLegs_eq :
    ∀ (h : TangleDiagram.degree strut = 1),
      (MarkedCharacters.mk ⟨⟨strut, fun _ => false, fun _ => rfl⟩, h⟩ : MarkedCharacters 1) =
        MarkedCharacters.mk
          ⟨⟨strut.permLegs (Equiv.swap (0 : Fin 2) (1 : Fin 2)), fun _ => false, fun _ => rfl⟩, h⟩ := by
  intro h
  refine Quot.sound (Or.inl ⟨Equiv.refl _, Equiv.refl _, ?_, fun _ => rfl⟩)
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v, _⟩ | l
  · exact (v : Empty).elim
  · rfl

/-- The names of the vertices do not matter: a tripod with one `×` is the same element wherever
the `×` sits. -/
theorem tripod_one_cross_eq :
    ∀ (c c' : HalfEdge tripod.V tripod.L → Bool) (hc : ∀ x, c (tripod.graph.pair x) = c x)
      (hc' : ∀ x, c' (tripod.graph.pair x) = c' x),
      (∀ i : Fin 3, c (Sum.inr i) = decide (i = 0)) →
      (∀ i : Fin 3, c' (Sum.inr i) = decide (i = 2)) →
      ∀ h : TangleDiagram.degree tripod = 2,
      (MarkedCharacters.mk ⟨⟨tripod, c, hc⟩, h⟩ : MarkedCharacters 2) =
        MarkedCharacters.mk ⟨⟨tripod, c', hc'⟩, h⟩ := by
  intro c c' hc hc' h0 h2 h
  have hs : ∀ i : Fin 3, c (Sum.inl ((), i)) = decide (i = 0) := fun i =>
    ((hc (Sum.inr i)).trans (h0 i))
  have hs' : ∀ i : Fin 3, c' (Sum.inl ((), i)) = decide (i = 2) := fun i =>
    ((hc' (Sum.inr i)).trans (h2 i))
  refine (turn_eq ⟨⟨tripod, c, hc⟩, h⟩ ()).trans (Quot.sound (Or.inl
    ⟨Equiv.refl Unit, (Equiv.addRight (2 : Fin 3) : Equiv.Perm (Fin 3)), ?_, ?_⟩))
  · have hg : tripod.graph = ((tripod.swapSlots () 0 1).swapSlots () 1 2).graph.map
        (((Equiv.refl Unit).prodCongr (Equiv.refl (Fin 3))).sumCongr
          (Equiv.addRight (2 : Fin 3) : Equiv.Perm (Fin 3))) := by
      refine Diagram.ext fun x => ?_
      revert x
      decide +kernel
    exact hg
  · rintro (⟨⟨⟩, i⟩ | l)
    · fin_cases i
      · exact (hs' 0).trans (hs 1).symm
      · exact (hs' 1).trans (hs 2).symm
      · exact (hs' 2).trans (hs 0).symm
    · fin_cases l
      · exact (h2 2).trans (h0 0).symm
      · exact (h2 0).trans (h0 1).symm
      · exact (h2 1).trans (h0 2).symm

end MarkedCharactersTest

end Jacobi
