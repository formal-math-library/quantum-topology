import Canon.Jacobi.SupportDiagramClass
import Canon.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportSpace
import Canon.Lemmas.Jacobi.SupportDiagrams
import Canon.Lemmas.Jacobi.CycleDiagrams
import Mathlib.Data.List.Rotate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the chord diagrams with support a 1-manifold

The relation between the presentations of one diagram is an equivalence relation that forgets
exactly the choices made in a presentation: the names of the vertices, the numbering of the
half-edges at a trivalent vertex up to a turn, and the starting point on a circle. The cyclic
orders at the trivalent vertices, the order of the univalent vertices along a component and the
labels of the components are kept. The class of a presentation in the space of chord diagrams
depends on the diagram alone.
-/

namespace Jacobi

namespace SupportDiagramTest

open ListedDiagram SmallDiagram

variable {X : Type}

/-! ### The bijection of the half-edges of two presentations -/

/-- The bijection of the half-edges given by bijections `f` of the trivalent and `g` of the
univalent vertices and a turn `r v` of the three slots of each trivalent vertex `v`. -/
def turnEquiv {V W L M : Type} (f : V ≃ W) (r : V → Fin 3) (g : L ≃ M) :
    HalfEdge V L ≃ HalfEdge W M :=
  Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) g

theorem turnEquiv_apply {V W L M : Type} (f : V ≃ W) (r : V → Fin 3) (g : L ≃ M)
    (a : HalfEdge V L) :
    turnEquiv f r g a = Sum.map (fun p : V × Fin 3 => (f p.1, p.2 + r p.1)) g a := by
  rcases a with ⟨v, i⟩ | l <;> rfl

theorem turnEquiv_refl (V L : Type) :
    turnEquiv (Equiv.refl V) (fun _ => 0) (Equiv.refl L) = Equiv.refl _ := by
  ext a
  rcases a with ⟨v, i⟩ | l
  · simp [turnEquiv]
  · rfl

theorem turnEquiv_symm {V W L M : Type} (f : V ≃ W) (r : V → Fin 3) (g : L ≃ M) :
    (turnEquiv f r g).symm = turnEquiv f.symm (fun w => - r (f.symm w)) g.symm := by
  ext a
  rcases a with ⟨w, i⟩ | l
  · simp [turnEquiv]
  · rfl

theorem turnEquiv_trans {V W U L M N : Type} (f : V ≃ W) (r : V → Fin 3) (g : L ≃ M)
    (f' : W ≃ U) (r' : W → Fin 3) (g' : M ≃ N) :
    (turnEquiv f r g).trans (turnEquiv f' r' g')
      = turnEquiv (f.trans f') (fun v => r v + r' (f v)) (g.trans g') := by
  ext a
  rcases a with ⟨v, i⟩ | l
  · simp [turnEquiv, add_assoc]
  · rfl

/-- The presentations `D` and `E` are presentations of one diagram when a bijection of the
half-edges that turns the slots carries the graph of `D` to that of `E`, and the univalent
vertices on each component correspond, in order. -/
theorem same_iff_exists_map (closed : X → Bool) (D E : ListedDiagram X) :
    Same closed D E ↔ ∃ (f : D.V ≃ E.V) (r : D.V → Fin 3) (g : D.L ≃ E.L),
      E.graph = D.graph.map (turnEquiv f r g) ∧
      ∀ x, if closed x then (E.legs x).IsRotated ((D.legs x).map g)
        else E.legs x = (D.legs x).map g := by
  constructor
  · rintro ⟨f, r, g, hG, hl⟩
    refine ⟨f, r, g, Diagram.ext fun b => ?_, hl⟩
    have h := hG ((turnEquiv f r g).symm b)
    rw [← turnEquiv_apply, ← turnEquiv_apply, Equiv.apply_symm_apply] at h
    rw [h, Diagram.map_pair]
  · rintro ⟨f, r, g, hG, hl⟩
    refine ⟨f, r, g, fun a => ?_, hl⟩
    rw [← turnEquiv_apply, ← turnEquiv_apply, hG, Diagram.map_pair_apply]

/-! ### One diagram, many presentations -/

/-- A presentation presents the same diagram as itself. -/
theorem same_refl (closed : X → Bool) (D : ListedDiagram X) : Same closed D D := by
  rw [same_iff_exists_map]
  refine ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, ?_, fun x => ?_⟩
  · rw [turnEquiv_refl, Diagram.map_refl]
  · have hm : (D.legs x).map (Equiv.refl D.L) = D.legs x := by simp
    rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-- The relation between the presentations of one diagram is symmetric. -/
theorem same_symm {closed : X → Bool} {D E : ListedDiagram X} (h : Same closed D E) :
    Same closed E D := by
  rw [same_iff_exists_map] at h ⊢
  obtain ⟨f, r, g, hG, hl⟩ := h
  refine ⟨f.symm, fun w => - r (f.symm w), g.symm, ?_, fun x => ?_⟩
  · rw [hG, Diagram.map_map, ← turnEquiv_symm, Equiv.self_trans_symm, Diagram.map_refl]
  · have hx := hl x
    have hm : ((D.legs x).map g).map g.symm = D.legs x := by simp
    split_ifs with hc
    · rw [if_pos hc] at hx
      have := (hx.map g.symm).symm
      rwa [hm] at this
    · rw [if_neg hc] at hx
      rw [hx, hm]

/-- The relation between the presentations of one diagram is transitive. -/
theorem same_trans {closed : X → Bool} {D E F : ListedDiagram X} (h : Same closed D E)
    (h' : Same closed E F) : Same closed D F := by
  rw [same_iff_exists_map] at h h' ⊢
  obtain ⟨f, r, g, hG, hl⟩ := h
  obtain ⟨f', r', g', hG', hl'⟩ := h'
  refine ⟨f.trans f', fun v => r v + r' (f v), g.trans g', ?_, fun x => ?_⟩
  · rw [hG', hG, Diagram.map_map, turnEquiv_trans]
  · have hx := hl x
    have hx' := hl' x
    have hm : (D.legs x).map (g.trans g') = ((D.legs x).map g).map g' := by simp
    split_ifs with hc
    · rw [if_pos hc] at hx hx'
      rw [hm]
      exact hx'.trans (hx.map g')
    · rw [if_neg hc] at hx hx'
      rw [hm, hx', hx]

/-- Presenting the same diagram is an equivalence relation. -/
theorem same_equivalence (closed : X → Bool) : Equivalence (Same closed (X := X)) :=
  ⟨same_refl closed, same_symm, same_trans⟩

/-- Two presentations give the same element exactly when they are presentations of one diagram:
nothing more is identified. -/
theorem mk_eq_mk_iff (closed : X → Bool) (D E : ListedDiagram X) :
    SupportDiagram.mk closed D = SupportDiagram.mk closed E ↔ Same closed D E :=
  (same_equivalence closed).quot_mk_eq_iff D E

/-- Every chord diagram has a presentation. -/
theorem exists_mk_eq (closed : X → Bool) (d : SupportDiagram closed) :
    ∃ D : ListedDiagram X, SupportDiagram.mk closed D = d :=
  Quot.exists_rep d

/-! ### The choices that a presentation makes are forgotten -/

/-- Presentations that differ by names of the vertices and starting points on the circles alone,
with the slots of every trivalent vertex kept, are presentations of one diagram. -/
theorem same_of_iso {closed : X → Bool} {D E : ListedDiagram X} (h : Iso closed D E) :
    Same closed D E := by
  obtain ⟨f, g, hG, hl⟩ := h
  rw [same_iff_exists_map]
  refine ⟨f, fun _ => 0, g, ?_, hl⟩
  rw [hG]
  congr 1
  ext a
  rcases a with ⟨v, i⟩ | l
  · simp [turnEquiv]
  · rfl

/-- For diagrams without trivalent vertices there are no slots to turn: two presentations of one
diagram differ by names of the univalent vertices and starting points on the circles alone. -/
theorem iso_of_same_of_isEmpty {closed : X → Bool} {D E : ListedDiagram X} [IsEmpty D.V]
    (h : Same closed D E) : Iso closed D E := by
  rw [same_iff_exists_map] at h
  obtain ⟨f, r, g, hG, hl⟩ := h
  refine ⟨f, g, ?_, hl⟩
  rw [hG]
  congr 1
  ext a
  rcases a with ⟨v, i⟩ | l
  · exact isEmptyElim v
  · rfl

/-- The numbering of the half-edges at a trivalent vertex is a choice up to a turn: moving the
three edges at a vertex round, which keeps the cyclic order, gives a presentation of the same
diagram. -/
theorem same_swapSlots_swapSlots (closed : X → Bool) (D : ListedDiagram X) (v : D.V) :
    Same closed D ((D.swapSlots v 0 1).swapSlots v 1 2) := by
  rw [same_iff_exists_map]
  refine ⟨Equiv.refl _, fun w => if w = v then 2 else 0, Equiv.refl _, ?_, fun x => ?_⟩
  · change (D.graph.conj (Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)))).conj
      (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))) = _
    rw [← Diagram.conj_mul]
    congr 1
    ext a
    rcases a with ⟨w, i⟩ | l
    · by_cases hw : w = v
      · subst hw
        fin_cases i <;> simp [turnEquiv, Equiv.swap_apply_def]
      · simp [turnEquiv, Equiv.swap_apply_def, hw]
    · simp [turnEquiv, Equiv.swap_apply_def]
  · have hm : (D.legs x).map (Equiv.refl D.L) = D.legs x := by simp
    change if closed x then (D.legs x).IsRotated ((D.legs x).map (Equiv.refl D.L))
      else D.legs x = (D.legs x).map (Equiv.refl D.L)
    rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-- Moving the three edges at a trivalent vertex round does not change the diagram. -/
theorem mk_swapSlots_swapSlots (closed : X → Bool) (D : ListedDiagram X) (v : D.V) :
    SupportDiagram.mk closed ((D.swapSlots v 0 1).swapSlots v 1 2) = SupportDiagram.mk closed D :=
  ((mk_eq_mk_iff closed _ _).mpr (same_swapSlots_swapSlots closed D v)).symm

/-- The names of the univalent vertices are not part of a diagram: the chord between two
components with its ends named one way or the other is one diagram. -/
theorem mk_chordBetween (closed : Bool → Bool) :
    SupportDiagram.mk closed (chordBetween 1) = SupportDiagram.mk closed (chordBetween 0) := by
  refine Quot.sound ⟨Equiv.refl _, fun v => v.elim, Equiv.swap (0 : Fin 2) (1 : Fin 2), ?_,
    fun x => ?_⟩
  · rintro (⟨v, i⟩ | l)
    · exact v.elim
    · fin_cases l <;> rfl
  · have h : (chordBetween 0).legs x = ((chordBetween 1).legs x).map
        (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by
      cases x <;> rfl
    split_ifs
    · rw [h]
      exact List.IsRotated.refl _
    · exact h

/-- The starting point on a circle is not part of a diagram: on a circle, two chords side by
side and two nested chords are presentations of one diagram. -/
theorem same_circle_parallelChords_nestedChords :
    Same (fun _ : Unit => true) parallelChords.toSupport nestedChords.toSupport :=
  same_of_iso ⟨Equiv.refl _, finRotate 4,
    Diagram.ext fun a => by
      rcases a with ⟨v, i⟩ | l
      · exact v.elim
      · fin_cases l <;> rfl,
    fun _ => by
      rw [if_pos rfl]
      change List.IsRotated [(0 : Fin 4), 1, 2, 3] ([(0 : Fin 4), 1, 2, 3].map (finRotate 4))
      exact ⟨1, by decide⟩⟩

/-- On a circle, two chords side by side and two nested chords are the same diagram. -/
theorem mk_circle_parallelChords_eq_nestedChords :
    SupportDiagram.mk (fun _ : Unit => true) parallelChords.toSupport
      = SupportDiagram.mk (fun _ : Unit => true) nestedChords.toSupport :=
  Quot.sound same_circle_parallelChords_nestedChords

/-! ### What a diagram keeps -/


/-- Presentations of one diagram have the same number of trivalent and of univalent vertices. -/
theorem card_eq_of_same {closed : X → Bool} {D E : ListedDiagram X} (h : Same closed D E) :
    Fintype.card E.V = Fintype.card D.V ∧ Fintype.card E.L = Fintype.card D.L := by
  obtain ⟨f, -, g, -, -⟩ := h
  exact ⟨(Fintype.card_congr f).symm, (Fintype.card_congr g).symm⟩

/-- The degree, half the number of vertices of the graph, is a function of the diagram. -/
theorem degree_eq_of_mk_eq {closed : X → Bool} {D E : ListedDiagram X}
    (h : SupportDiagram.mk closed D = SupportDiagram.mk closed E) : D.degree = E.degree := by
  obtain ⟨h1, h2⟩ := card_eq_of_same ((mk_eq_mk_iff closed D E).mp h)
  unfold ListedDiagram.degree
  rw [h1, h2]

/-- Presentations of one diagram have the same number of univalent vertices on each component
of the support. -/
theorem length_legs_eq_of_same {closed : X → Bool} {D E : ListedDiagram X} (h : Same closed D E)
    (x : X) : (E.legs x).length = (D.legs x).length := by
  obtain ⟨-, -, g, -, hl⟩ := h
  have hx := hl x
  split_ifs at hx
  · rw [hx.perm.length_eq, List.length_map]
  · rw [hx, List.length_map]

/-- The univalent vertices of a diagram lie at different points of the support, each on one
component: over finitely many components, the numbers of univalent vertices that a presentation
lists on the components add up to the number of univalent vertices of every presentation of the
same diagram. -/
theorem sum_length_legs_of_mk_eq [Fintype X] {closed : X → Bool} {D E : ListedDiagram X}
    (h : SupportDiagram.mk closed D = SupportDiagram.mk closed E) :
    ∑ x, (E.legs x).length = Fintype.card D.L := by
  classical
  have hS := (mk_eq_mk_iff closed D E).mp h
  have h1 : ∀ x, (E.legs x).length = (E.legs x).toFinset.card := fun x =>
    (List.toFinset_card_of_nodup (E.legs_nodup x)).symm
  have h2 : (Finset.univ : Finset E.L) = Finset.univ.biUnion fun x => (E.legs x).toFinset := by
    ext l
    obtain ⟨x, hx⟩ := E.legs_cover l
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_and, true_iff]
    exact ⟨x, hx⟩
  rw [← (card_eq_of_same hS).2, ← Finset.card_univ, h2, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ => h1 x
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl hl'
    exact E.legs_disjoint x y hxy (List.mem_toFinset.mp hl) (List.mem_toFinset.mp hl')

/-- Whatever the set of labels, a diagram meets finitely many components, the same in all its
presentations: it is a diagram on the compact 1-manifold formed by the components that carry a
univalent vertex. -/
theorem setOf_legs_ne_nil_of_mk_eq {closed : X → Bool} {D E : ListedDiagram X}
    (h : SupportDiagram.mk closed D = SupportDiagram.mk closed E) :
    {x | E.legs x ≠ []} = {x | D.legs x ≠ []} ∧ {x | D.legs x ≠ []}.Finite := by
  classical
  have hS := (mk_eq_mk_iff closed D E).mp h
  refine ⟨?_, ?_⟩
  · ext x
    have hx := length_legs_eq_of_same hS x
    simp only [Set.mem_ofPred_eq, ne_eq, ← List.length_eq_zero_iff, hx]
  · refine (Set.finite_range fun l : D.L => (D.legs_cover l).choose).subset ?_
    intro x hx
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hx
    refine ⟨l, ?_⟩
    by_contra hne
    exact D.legs_disjoint _ x hne (D.legs_cover l).choose_spec hl

/-- The cyclic order at a trivalent vertex is part of the diagram: the tripod with its three
ends on one component and the tripod with the other cyclic order at its vertex are not
presentations of one diagram, on an interval and on a circle. -/
theorem not_same_swapSlots_tripod (closed : Unit → Bool) :
    ¬ Same closed tripod.toSupport (tripod.toSupport.swapSlots () 1 2) := by
  rintro ⟨f, r, (g : Fin 3 ≃ Fin 3), hG, hl⟩
  have hrot : [(0 : Fin 3), 1, 2].IsRotated [g 0, g 1, g 2] := by
    have h : if closed () then [(0 : Fin 3), 1, 2].IsRotated [g 0, g 1, g 2]
        else [(0 : Fin 3), 1, 2] = [g 0, g 1, g 2] := hl ()
    split_ifs at h
    · exact h
    · rw [← h]
  have key : ∀ i : Fin 3, Equiv.swap (1 : Fin 3) 2 (i + r ()) = g i := by
    intro i
    have h := hG (Sum.inl ((), i))
    have h1 : (tripod.toSupport.swapSlots () 1 2).graph.pair (Sum.inl ((), i + r ()))
        = Sum.inr (Equiv.swap (1 : Fin 3) 2 (i + r ())) := by
      generalize i + r () = j
      fin_cases j <;> rfl
    exact Sum.inr_injective (h1.symm.trans h)
  have hdec : ∀ c a₀ a₁ a₂ : Fin 3, [(0 : Fin 3), 1, 2].IsRotated [a₀, a₁, a₂] →
      Equiv.swap (1 : Fin 3) 2 (0 + c) = a₀ → Equiv.swap (1 : Fin 3) 2 (1 + c) = a₁ →
      Equiv.swap (1 : Fin 3) 2 (2 + c) = a₂ → False := by
    decide
  exact hdec (r ()) (g 0) (g 1) (g 2) hrot (key 0) (key 1) (key 2)

/-- The tripod and the tripod with the other cyclic order at its vertex are different
diagrams. -/
theorem mk_swapSlots_tripod_ne (closed : Unit → Bool) :
    SupportDiagram.mk closed (tripod.toSupport.swapSlots () 1 2)
      ≠ SupportDiagram.mk closed tripod.toSupport :=
  fun h => not_same_swapSlots_tripod closed ((mk_eq_mk_iff closed _ _).mp h.symm)

/-- The orientation of the support is part of the diagram: the tripod whose three ends are met
in the opposite order along the component is a different diagram, on an interval and on a
circle. -/
theorem mk_withLegs_reverse_tripod_ne (closed : Unit → Bool) :
    SupportDiagram.mk closed (tripod.toSupport.withLegs
        (fun x => (tripod.toSupport.legs x).reverse) (fun _ => List.reverse_perm _))
      ≠ SupportDiagram.mk closed tripod.toSupport := by
  intro h
  obtain ⟨f, r, (g : Fin 3 ≃ Fin 3), hG, hl⟩ := (mk_eq_mk_iff _ _ _).mp h
  have hrot : [(0 : Fin 3), 1, 2].IsRotated [g 2, g 1, g 0] := by
    have h : if closed () then [(0 : Fin 3), 1, 2].IsRotated [g 2, g 1, g 0]
        else [(0 : Fin 3), 1, 2] = [g 2, g 1, g 0] := hl ()
    split_ifs at h
    · exact h
    · rw [← h]
  have key : ∀ i : Fin 3, i + r () = g i := by
    intro i
    have h := hG (Sum.inl ((), i))
    have h1 : tripod.toSupport.graph.pair (Sum.inl ((), i + r ())) = Sum.inr (i + r ()) := by
      generalize i + r () = j
      fin_cases j <;> rfl
    exact Sum.inr_injective (h1.symm.trans h)
  have hdec : ∀ c a₀ a₁ a₂ : Fin 3, [(0 : Fin 3), 1, 2].IsRotated [a₂, a₁, a₀] →
      0 + c = a₀ → 1 + c = a₁ → 2 + c = a₂ → False := by
    decide
  exact hdec (r ()) (g 0) (g 1) (g 2) hrot (key 0) (key 1) (key 2)

/-- On an interval the order of the univalent vertices is part of the diagram: two chords side
by side and two nested chords are different diagrams. -/
theorem mk_interval_parallelChords_ne_nestedChords :
    SupportDiagram.mk (fun _ : Unit => false) parallelChords.toSupport
      ≠ SupportDiagram.mk (fun _ : Unit => false) nestedChords.toSupport := by
  intro h
  obtain ⟨f, r, (g : Fin 4 ≃ Fin 4), hG, hl⟩ := (mk_eq_mk_iff _ _ _).mp h
  have h1 : [(0 : Fin 4), 1, 2, 3] = [g 0, g 1, g 2, g 3] := by
    have := hl ()
    rwa [if_neg (by simp)] at this
  have h2 : (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (g 0) = g 1 :=
    Sum.inr_injective (hG (Sum.inr (0 : Fin 4)))
  have hdec : ∀ a₀ a₁ a₂ a₃ : Fin 4, [(0 : Fin 4), 1, 2, 3] = [a₀, a₁, a₂, a₃] →
      (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) a₀ = a₁ → False := by
    decide
  exact hdec _ _ _ _ h1 h2

/-- On one component, an interval or a circle, two crossing chords and two chords side by side
are different diagrams: the order of the univalent vertices along a component matters. -/
theorem mk_crossedChords_ne_parallelChords (closed : Unit → Bool) :
    SupportDiagram.mk closed crossedChords.toSupport
      ≠ SupportDiagram.mk closed parallelChords.toSupport := by
  intro h
  obtain ⟨f, r, (g : Fin 4 ≃ Fin 4), hG, hl⟩ := (mk_eq_mk_iff _ _ _).mp h
  have h1 : [(0 : Fin 4), 1, 2, 3].IsRotated [g 0, g 1, g 2, g 3] := by
    have h : if closed () then [(0 : Fin 4), 1, 2, 3].IsRotated [g 0, g 1, g 2, g 3]
        else [(0 : Fin 4), 1, 2, 3] = [g 0, g 1, g 2, g 3] := hl ()
    split_ifs at h
    · exact h
    · rw [← h]
  have h2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) (g 0) = g 2 :=
    Sum.inr_injective (hG (Sum.inr (0 : Fin 4)))
  have hdec : ∀ a₀ a₁ a₂ a₃ : Fin 4, [(0 : Fin 4), 1, 2, 3].IsRotated [a₀, a₁, a₂, a₃] →
      (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) a₀ = a₂ → False := by
    decide
  exact hdec _ _ _ _ h1 h2

/-- The labels of the components are kept: the chord on one component and the chord on the
other component are different diagrams. -/
theorem mk_chordOn_ne (closed : Bool → Bool) :
    SupportDiagram.mk closed (chordOn false) ≠ SupportDiagram.mk closed (chordOn true) := by
  intro h
  have h1 := length_legs_eq_of_same ((mk_eq_mk_iff _ _ _).mp h) false
  exact absurd h1 (by decide)

/-- A graph without univalent vertices is a chord diagram, different from the empty one. -/
theorem mk_theta_ne_empty (closed : X → Bool) :
    SupportDiagram.mk closed (ofClosed X Diagram.theta)
      ≠ SupportDiagram.mk closed (ListedDiagram.empty X) := by
  intro h
  have h1 : Fintype.card Empty = Fintype.card (Fin 2) :=
    (card_eq_of_same ((mk_eq_mk_iff _ _ _).mp h)).1
  exact absurd h1 (by decide)

/-- There is one diagram with the empty graph: a presentation presents it exactly when it has no
vertices. -/
theorem mk_eq_mk_empty_iff (closed : X → Bool) (D : ListedDiagram X) :
    SupportDiagram.mk closed D = SupportDiagram.mk closed (ListedDiagram.empty X)
      ↔ IsEmpty D.V ∧ IsEmpty D.L := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨f, -, g, -, -⟩
    exact ⟨f.isEmpty_congr.mpr (inferInstanceAs (IsEmpty Empty)),
      g.isEmpty_congr.mpr (inferInstanceAs (IsEmpty Empty))⟩
  · rintro ⟨hV, hL⟩
    refine ⟨Equiv.equivEmpty _, fun _ => 0, Equiv.equivEmpty _, ?_, fun x => ?_⟩
    · rintro (⟨v, i⟩ | l)
      · exact isEmptyElim v
      · exact isEmptyElim l
    · have hD : D.legs x = [] := List.eq_nil_iff_forall_not_mem.mpr fun l => isEmptyElim l
      have hE : (ListedDiagram.empty X).legs x = [] := rfl
      rw [hD, hE]
      split_ifs
      exacts [List.IsRotated.refl _, rfl]

/-- On one component there is one diagram with a single chord: every presentation without
trivalent vertices and with two univalent vertices presents it. -/
theorem mk_eq_mk_strut (closed : Unit → Bool) (D : ListedDiagram Unit) [IsEmpty D.V]
    (h : Fintype.card D.L = 2) :
    SupportDiagram.mk closed D = SupportDiagram.mk closed strut.toSupport := by
  have hmem : ∀ l : D.L, l ∈ D.legs () := fun l => by
    obtain ⟨x, hx⟩ := D.legs_cover l
    exact hx
  have hlen : (D.legs ()).length = 2 := by
    rw [← h, ← List.toFinset_card_of_nodup (D.legs_nodup ()), ← Finset.card_univ]
    congr 1
    exact Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (hmem l)
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have hne : a ≠ b := by
    have := D.legs_nodup ()
    rw [hab] at this
    simpa using this
  have hall : ∀ l : D.L, l = a ∨ l = b := fun l => by
    have := hmem l
    rw [hab] at this
    simpa using this
  have hpair : D.graph.pair (Sum.inr a) = Sum.inr b := by
    rcases hp : D.graph.pair (Sum.inr a) with ⟨v, i⟩ | l
    · exact isEmptyElim v
    · rcases hall l with rfl | rfl
      · exact absurd hp (D.graph.pair_ne _)
      · rfl
  have hpair' : D.graph.pair (Sum.inr b) = Sum.inr a := by
    rw [← hpair, D.graph.pair_pair]
  let g : D.L ≃ Fin 2 :=
    { toFun := fun l => if l = a then 0 else 1
      invFun := fun i => if i = 0 then a else b
      left_inv := fun l => by
        rcases hall l with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun i => by
        fin_cases i
        · simp
        · simp [hne.symm] }
  have ga : g a = 0 := if_pos rfl
  have gb : g b = 1 := if_neg hne.symm
  refine Quot.sound ⟨Equiv.equivEmpty _, fun _ => 0, g, ?_, fun x => ?_⟩
  · rintro (⟨v, i⟩ | l)
    · exact isEmptyElim v
    · rcases hall l with rfl | rfl
      · rw [hpair]
        change strut.graph.pair (Sum.inr (g l)) = Sum.inr (g b)
        rw [ga, gb]
        rfl
      · rw [hpair']
        change strut.graph.pair (Sum.inr (g l)) = Sum.inr (g a)
        rw [ga, gb]
        rfl
  · have hm : (D.legs ()).map g = [(0 : Fin 2), 1] := by
      rw [hab, List.map_cons, List.map_cons, List.map_nil, ga, gb]
    change if closed x then [(0 : Fin 2), 1].IsRotated ((D.legs ()).map g)
      else [(0 : Fin 2), 1] = (D.legs ()).map g
    rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-- Loops are permitted, and a loop can be turned over: the lollipop, a loop at a trivalent
vertex that is joined to the component, is the same diagram as the lollipop with the other
cyclic order at its vertex, unlike the tripod. -/
theorem mk_swapSlots_lollipop (closed : Unit → Bool) :
    SupportDiagram.mk closed ((lollipop ()).toSupport.swapSlots () 0 1)
      = SupportDiagram.mk closed (lollipop ()).toSupport := by
  refine Quot.sound ⟨Equiv.refl _, fun _ => 0, Equiv.refl _, ?_, fun x => ?_⟩
  · rintro (⟨v, i⟩ | l)
    · fin_cases i <;> rfl
    · rfl
  · have hm : ((lollipop ()).toSupport.legs x).map (Equiv.refl Unit)
        = (lollipop ()).toSupport.legs x := List.map_id _
    change if closed x then ((lollipop ()).toSupport.legs x).IsRotated
        (((lollipop ()).toSupport.legs x).map (Equiv.refl Unit))
      else (lollipop ()).toSupport.legs x
        = ((lollipop ()).toSupport.legs x).map (Equiv.refl Unit)
    rw [hm]
    split_ifs
    exacts [List.IsRotated.refl _, rfl]

/-! ### The space spanned by the diagrams -/

/-- Equal graphs on the vertices of a presentation give equal presentations. -/
theorem ofNames_congr (D : ListedDiagram X) {G G' : Diagram D.V D.L} (h : G = G') :
    ListedDiagram.ofNames D.names G D.legs D.legs_nodup D.legs_disjoint D.legs_cover
      = ListedDiagram.ofNames D.names G' D.legs D.legs_nodup D.legs_disjoint D.legs_cover := by
  rw [h]

/-- Turning no slot leaves a presentation as it is. -/
theorem conj_turn_zero (D : ListedDiagram X) :
    D.conj (turnEquiv (Equiv.refl _) (fun _ => 0) (Equiv.refl _)) = D := by
  refine ofNames_congr D ?_
  rw [turnEquiv_refl]
  exact Diagram.map_refl _

/-- Turning the slots by `r v + r' v` is turning them by `r v` and then by `r' v`. -/
theorem conj_turn_add (D : ListedDiagram X) (r r' : D.V → Fin 3) :
    D.conj (turnEquiv (Equiv.refl _) (fun v => r v + r' v) (Equiv.refl _))
      = (D.conj (turnEquiv (Equiv.refl _) r (Equiv.refl _))).conj
          (turnEquiv (Equiv.refl _) r' (Equiv.refl _)) := by
  refine ofNames_congr D ?_
  change D.graph.map _ = (D.graph.map _).map _
  rw [Diagram.map_map, turnEquiv_trans]
  rfl

/-- Turning the slots of one trivalent vertex does not change the class in the space `A(X)` of
chord diagrams: a turn reverses the cyclic order twice, and AS gives two signs. -/
theorem of_conj_turn_update (k : Type*) [CommRing k] (closed : X → Bool) (D : ListedDiagram X)
    (v : D.V) (c : Fin 3) :
    SupportSpace.of k closed
        (D.conj (turnEquiv (Equiv.refl _) (Function.update (fun _ => 0) v c) (Equiv.refl _)))
      = SupportSpace.of k closed D := by
  have h01 : turnEquiv (Equiv.refl D.V) (Function.update (fun _ => 0) v 1) (Equiv.refl D.L)
      = Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1))
        * Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) := by
    ext a
    rcases a with ⟨w, i⟩ | l
    · by_cases hw : w = v
      · subst hw
        fin_cases i <;> simp [turnEquiv, Equiv.swap_apply_def]
      · simp [turnEquiv, Equiv.swap_apply_def, hw]
    · simp [turnEquiv, Equiv.swap_apply_def]
  have h12 : turnEquiv (Equiv.refl D.V) (Function.update (fun _ => 0) v 2) (Equiv.refl D.L)
      = Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))
        * Equiv.swap (Sum.inl (v, 0)) (Sum.inl (v, 1)) := by
    ext a
    rcases a with ⟨w, i⟩ | l
    · by_cases hw : w = v
      · subst hw
        fin_cases i <;> simp [turnEquiv, Equiv.swap_apply_def]
      · simp [turnEquiv, Equiv.swap_apply_def, hw]
    · simp [turnEquiv, Equiv.swap_apply_def]
  fin_cases c
  · have h0 : D.conj (turnEquiv (Equiv.refl _) (Function.update (fun _ => 0) v 0) (Equiv.refl _))
        = D := by
      rw [Function.update_eq_self v (fun _ : D.V => (0 : Fin 3))]
      exact conj_turn_zero D
    exact congrArg (SupportSpace.of k closed) h0
  · have h1 : D.conj (turnEquiv (Equiv.refl _) (Function.update (fun _ => 0) v 1) (Equiv.refl _))
        = (D.swapSlots v 1 2).swapSlots v 0 1 := by
      refine ofNames_congr D ?_
      rw [h01]
      exact Diagram.conj_mul _ _ _
    have h := SupportSpace.of_swapSlots (k := k) (closed := closed) (D.swapSlots v 1 2) v
      (i := 0) (j := 1) (by decide)
    exact (congrArg (SupportSpace.of k closed) h1).trans
      (by rw [h, SupportSpace.of_swapSlots D v (by decide), neg_neg])
  · have h2 : D.conj (turnEquiv (Equiv.refl _) (Function.update (fun _ => 0) v 2) (Equiv.refl _))
        = (D.swapSlots v 0 1).swapSlots v 1 2 := by
      refine ofNames_congr D ?_
      rw [h12]
      exact Diagram.conj_mul _ _ _
    have h := SupportSpace.of_swapSlots (k := k) (closed := closed) (D.swapSlots v 0 1) v
      (i := 1) (j := 2) (by decide)
    exact (congrArg (SupportSpace.of k closed) h2).trans
      (by rw [h, SupportSpace.of_swapSlots D v (by decide), neg_neg])

/-- Turning the slots of the trivalent vertices does not change the class in the space `A(X)`. -/
theorem of_conj_turn (k : Type*) [CommRing k] (closed : X → Bool) (D : ListedDiagram X)
    (r : D.V → Fin 3) :
    SupportSpace.of k closed (D.conj (turnEquiv (Equiv.refl _) r (Equiv.refl _)))
      = SupportSpace.of k closed D := by
  have key : ∀ s : Finset D.V, SupportSpace.of k closed
      (D.conj (turnEquiv (Equiv.refl _) (fun v => if v ∈ s then r v else 0) (Equiv.refl _)))
        = SupportSpace.of k closed D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : (fun v : D.V => if v ∈ (∅ : Finset D.V) then r v else 0) = fun _ => 0 := by
        funext v
        simp
      rw [h, conj_turn_zero]
    | insert v s hv ih =>
      have h : (fun w : D.V => if w ∈ insert v s then r w else 0)
          = fun w => (if w ∈ s then r w else 0)
            + Function.update (fun _ : D.V => (0 : Fin 3)) v (r v) w := by
        funext w
        by_cases hw : w = v
        · subst hw
          simp [hv]
        · simp [hw]
      rw [h, conj_turn_add]
      exact (of_conj_turn_update k closed
        (D.conj (turnEquiv (Equiv.refl _) (fun w => if w ∈ s then r w else 0) (Equiv.refl _)))
        v (r v)).trans ih
  have h : (fun v : D.V => if v ∈ (Finset.univ : Finset D.V) then r v else 0) = r := by
    funext v
    simp
  have h' := key Finset.univ
  rwa [h] at h'

/-- The class in the space `A(X)` of chord diagrams depends on the diagram alone, not on its
presentation: presentations of one diagram have one class. -/
theorem of_eq_of_same (k : Type*) [CommRing k] {closed : X → Bool} {D E : ListedDiagram X}
    (h : Same closed D E) : SupportSpace.of k closed E = SupportSpace.of k closed D := by
  rw [same_iff_exists_map] at h
  obtain ⟨f, r, g, hG, hl⟩ := h
  have hiso : Iso closed (D.conj (turnEquiv (Equiv.refl _) r (Equiv.refl _))) E := by
    refine ⟨f, g, ?_, hl⟩
    rw [hG]
    change D.graph.map _ = (D.graph.map _).map _
    rw [Diagram.map_map]
    congr 1
    ext a
    rcases a with ⟨v, i⟩ | l <;> rfl
  rw [SupportSpace.of_iso hiso, of_conj_turn]

/-- The space `A(X)` is spanned by the diagrams: sending a presentation to its class is a map
from the chord diagrams whose values span the space. -/
theorem exists_map_of (k : Type*) [CommRing k] (closed : X → Bool) :
    ∃ φ : SupportDiagram closed → SupportSpace k closed,
      (∀ D, φ (SupportDiagram.mk closed D) = SupportSpace.of k closed D) ∧
      Submodule.span k (Set.range φ) = ⊤ := by
  refine ⟨Quot.lift (SupportSpace.of k closed) fun D E h => (of_eq_of_same k h).symm,
    fun D => rfl, ?_⟩
  rw [eq_top_iff, ← SupportSpace.span_range_of (k := k) (closed := closed)]
  refine Submodule.span_mono ?_
  rintro _ ⟨D, rfl⟩
  exact ⟨SupportDiagram.mk closed D, rfl⟩

end SupportDiagramTest

end Jacobi
