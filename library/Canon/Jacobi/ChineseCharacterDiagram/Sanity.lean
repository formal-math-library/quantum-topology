import Canon.Jacobi.ChineseCharacterDiagram
import Canon.Jacobi.DiagramEquivalence
import Canon.Lemmas.Jacobi.CircleGraphs
import Canon.Lemmas.Jacobi.Turn
import Mathlib.Tactic.Abel
import Mathlib.Data.List.NodupEquivFin

/-!
# Tests for Chinese character diagrams

A Chinese character diagram is the class of its drawings. Showing the same diagram is an
equivalence relation, so two drawings give the same element of `Jacobi.ChineseCharacterDiagram`
exactly when one is carried to the other by a renaming of the internal vertices, a turn of the
half-edges at each of them and a renumbering of the external vertices that keeps their cyclic
order; the numbers of internal and of external vertices are functions of the diagram, and their
sum is even.

Examples: the circle without dashed lines, which is the only diagram without external vertices;
the chord diagrams, which are the diagrams without internal vertices; the tripod on the circle,
with one internal and three external vertices; the lollipop. What is part of a diagram and what
is not: two chords side by side and two nested chords are one diagram (the starting point on the
circle is not part of it), two chords side by side and two crossing chords are not (the cyclic
order along the circle is); the tripod and its mirror image are different diagrams (the
orientation of an internal vertex is part of a diagram), and every tripod is one of the two; the
lollipop is the same from whichever half-edge its vertex is read. A graph with a component off
the circle is not a diagram, and for a graph with an external vertex the condition asked of a
drawing is connectedness of the graph made of the circle and the dashed lines.

The drawings correspond to the Jacobi diagrams on the skeleton made of one circle
(`Jacobi.TangleDiagram`), two drawings showing the same diagram exactly when these are equivalent
(`Jacobi.TangleDiagram.EquivalentAt`), and every such diagram is equivalent to one given by a
drawing.
-/

namespace Jacobi

namespace ChineseCharacterDiagramSanity

open ChineseCharacterDiagram Diagram TangleDiagram

/-! ### Drawings of one diagram -/

/-- A drawing shows the same diagram as itself. -/
theorem same_refl {m n : ℕ} (D : Drawing m n) : D.Same D :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => 0, fun _ => rfl,
    fun x => (congrArg D.1.pair (turnMap_refl_zero x)).trans (turnMap_refl_zero (D.1.pair x)).symm⟩

/-- Showing the same diagram is symmetric. -/
theorem same_symm {m n m' n' : ℕ} {D : Drawing m n} {E : Drawing m' n'} (h : D.Same E) :
    E.Same D := by
  obtain ⟨f, g, r, hg, hpair⟩ := h
  have hpair' : ∀ x, E.1.pair (turnMap f g r x) = turnMap f g r (D.1.pair x) := hpair
  refine ⟨f.symm, g.symm, fun w => -r (f.symm w), fun l => ?_, fun y => ?_⟩
  · rw [Equiv.symm_apply_eq, hg, Equiv.apply_symm_apply]
  · obtain ⟨x, rfl⟩ : ∃ x, turnMap f g r x = y := ⟨_, turnMap_turnMap_symm f g r y⟩
    have key : D.1.pair (turnMap f.symm g.symm (fun w => -r (f.symm w)) (turnMap f g r x))
        = turnMap f.symm g.symm (fun w => -r (f.symm w)) (E.1.pair (turnMap f g r x)) := by
      rw [hpair', turnMap_symm_turnMap, turnMap_symm_turnMap]
    exact key

/-- Showing the same diagram is transitive. -/
theorem same_trans {m n m' n' m'' n'' : ℕ} {D : Drawing m n} {E : Drawing m' n'}
    {F : Drawing m'' n''} (h : D.Same E) (h' : E.Same F) : D.Same F := by
  obtain ⟨f, g, r, hg, hpair⟩ := h
  obtain ⟨f', g', r', hg', hpair'⟩ := h'
  have h₁ : ∀ x, E.1.pair (turnMap f g r x) = turnMap f g r (D.1.pair x) := hpair
  have h₂ : ∀ x, F.1.pair (turnMap f' g' r' x) = turnMap f' g' r' (E.1.pair x) := hpair'
  refine ⟨f.trans f', g.trans g', fun v => r v + r' (f v), fun l => ?_, fun x => ?_⟩
  · rw [Equiv.trans_apply, Equiv.trans_apply, hg, hg']
  · have key : F.1.pair (turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) x)
        = turnMap (f.trans f') (g.trans g') (fun v => r v + r' (f v)) (D.1.pair x) := by
      rw [← turnMap_turnMap, ← turnMap_turnMap, h₂, h₁]
    exact key

/-- The diagram shown by a drawing. -/
def mk {m n : ℕ} (D : Drawing m n) : ChineseCharacterDiagram :=
  Quot.mk _ ⟨m, n, D⟩

/-- Every Chinese character diagram is shown by a drawing. -/
theorem exists_mk_eq (x : ChineseCharacterDiagram) :
    ∃ (m n : ℕ) (D : Drawing m n), mk D = x := by
  induction x using Quot.ind with
  | mk a => exact ⟨a.1, a.2.1, a.2.2, rfl⟩

/-- Two drawings give the same element of the set of Chinese character diagrams exactly when they
show the same diagram: the set is the set of drawings up to renaming the internal vertices,
turning the half-edges at them and moving the starting point on the circle. -/
theorem mk_eq_mk_iff {m n m' n' : ℕ} (D : Drawing m n) (E : Drawing m' n') :
    mk D = mk E ↔ D.Same E := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have heq : Equivalence fun D E : Σ m n : ℕ, Drawing m n => D.2.2.Same E.2.2 :=
    ⟨fun D => same_refl D.2.2, same_symm, same_trans⟩
  exact heq.eqvGen_iff.mp (Quot.eqvGen_exact h)

/-! ### The numbers of vertices -/

/-- Drawings of one diagram have as many internal vertices and as many external vertices. -/
theorem eq_of_same {m n m' n' : ℕ} {D : Drawing m n} {E : Drawing m' n'} (h : D.Same E) :
    m = m' ∧ n = n' := by
  obtain ⟨f, g, -, -, -⟩ := h
  exact ⟨Fin.equiv_iff_eq.mp ⟨f⟩, Fin.equiv_iff_eq.mp ⟨g⟩⟩

/-- The number of internal vertices of a Chinese character diagram. -/
def numInternal : ChineseCharacterDiagram → ℕ :=
  Quot.lift (fun D => D.1) fun _ _ h => (eq_of_same h).1

/-- The number of external vertices of a Chinese character diagram. -/
def numExternal : ChineseCharacterDiagram → ℕ :=
  Quot.lift (fun D => D.2.1) fun _ _ h => (eq_of_same h).2

theorem numInternal_mk {m n : ℕ} (D : Drawing m n) : numInternal (mk D) = m := rfl

theorem numExternal_mk {m n : ℕ} (D : Drawing m n) : numExternal (mk D) = n := rfl

/-- A Chinese character diagram has an even number of vertices. -/
theorem even_card_vertices {m n : ℕ} (D : Drawing m n) : Even (m + n) := by
  have h := Equiv.Perm.two_dvd_card_support (σ := D.1.pair) (by ext x; simp [sq])
  have hs : D.1.pair.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, D.1.pair_ne]
  rw [hs, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin] at h
  rw [Nat.even_iff]
  omega

/-- A Chinese character diagram has an even number of vertices. -/
theorem even_numInternal_add_numExternal (x : ChineseCharacterDiagram) :
    Even (numInternal x + numExternal x) := by
  obtain ⟨m, n, D, rfl⟩ := exists_mk_eq x
  exact even_card_vertices D

/-! ### The circle and the chord diagrams -/

/-- The circle without dashed lines. -/
def circle : Drawing 0 0 :=
  ⟨CircleGraph.empty, fun v => v.elim0⟩

/-- The circle without dashed lines is the only drawing without vertices. -/
theorem drawing_zero_zero_eq (D E : Drawing 0 0) : D = E :=
  Subtype.ext (Diagram.ext fun x => by
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · exact l.elim0)

/-- A diagram with an internal vertex has an external vertex: a graph that does not meet the
circle is not connected to it. -/
theorem isEmpty_drawing_succ_zero : ∀ m : ℕ, IsEmpty (Drawing (m + 1) 0) := fun _ =>
  ⟨fun D => (D.2 0).elim fun l _ => l.elim0⟩

/-- The only Chinese character diagram without external vertices is the circle. -/
theorem eq_mk_circle_of_numExternal_eq_zero (x : ChineseCharacterDiagram)
    (h : numExternal x = 0) : x = mk circle := by
  obtain ⟨m, n, D, rfl⟩ := exists_mk_eq x
  obtain rfl : n = 0 := h
  cases m with
  | zero => exact congrArg mk (drawing_zero_zero_eq D circle)
  | succ k => exact ((isEmpty_drawing_succ_zero k).false D).elim

/-- A chord diagram is a Chinese character diagram: chords between the points of the circle
paired by an involution `σ` without fixed points, and no internal vertex. -/
def chordDrawing {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l) :
    Drawing 0 n :=
  ⟨CircleGraph.chords σ h h', fun v => v.elim0⟩

/-- The Chinese character diagrams without internal vertices are the chord diagrams. -/
theorem exists_eq_chords {n : ℕ} (D : Drawing 0 n) :
    ∃ (σ : Equiv.Perm (Fin n)) (h : ∀ l, σ (σ l) = l) (h' : ∀ l, σ l ≠ l),
      D = chordDrawing σ h h' := by
  have key : ∀ l : Fin n, ∃ k : Fin n, D.1.pair (Sum.inr l) = Sum.inr k := fun l => by
    rcases hx : D.1.pair (Sum.inr l) with ⟨v, _⟩ | k
    · exact v.elim0
    · exact ⟨k, rfl⟩
  choose s hs using key
  have hss : ∀ l, s (s l) = l := fun l => by
    have h := D.1.pair_pair (Sum.inr l)
    rw [hs, hs] at h
    exact Sum.inr_injective h
  refine ⟨⟨s, s, hss, hss⟩, hss, fun l hl => D.1.pair_ne (Sum.inr l) ?_, ?_⟩
  · rw [hs]
    exact congrArg Sum.inr hl
  · refine Subtype.ext (Diagram.ext fun x => ?_)
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · exact hs l

/-- The chord diagram with one chord has no internal vertex and two external vertices. -/
theorem numInternal_numExternal_chord :
    numInternal (mk (chordDrawing (Equiv.swap (0 : Fin 2) 1) (by decide) (by decide))) = 0 ∧
      numExternal (mk (chordDrawing (Equiv.swap (0 : Fin 2) 1) (by decide) (by decide))) = 2 :=
  ⟨rfl, rfl⟩

/-- Two chords side by side and two nested chords are one diagram: the numbering of the points
on the circle starts one step later. -/
theorem same_parallelChords_nestedChords :
    Drawing.Same (⟨CircleGraph.parallelChords, fun v => v.elim0⟩ : Drawing 0 4)
      (⟨CircleGraph.nestedChords, fun v => v.elim0⟩ : Drawing 0 4) := by
  refine ⟨Equiv.refl _, finRotate 4, fun v => v.elim0, fun l => rfl, ?_⟩
  rintro (⟨v, _⟩ | l)
  · exact v.elim0
  · fin_cases l <;> rfl

/-- Two chords side by side and two crossing chords are different diagrams: the cyclic order of
the external vertices along the circle is part of a diagram. -/
theorem not_same_parallelChords_crossedChords :
    ¬ Drawing.Same (⟨CircleGraph.parallelChords, fun v => v.elim0⟩ : Drawing 0 4)
      (⟨CircleGraph.crossedChords, fun v => v.elim0⟩ : Drawing 0 4) := by
  rintro ⟨f, g, r, hg, hpair⟩
  have h1 : g 1 = finRotate 4 (g 0) := hg 0
  have h2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) (g 0) = g 1 :=
    Sum.inr_injective (hpair (Sum.inr 0))
  rw [h1] at h2
  revert h2
  generalize g 0 = a
  revert a
  decide

/-! ### The tripod -/

/-- The tripod on the circle: one internal vertex, joined to three external vertices; the
half-edge in slot `i` ends at the external vertex `τ i`. -/
def tripodDrawing (τ : Equiv.Perm (Fin 3)) : Drawing 1 3 :=
  ⟨CircleGraph.tripodOf τ, CircleGraph.tripodOf_linked τ⟩

/-- The tripod has one internal vertex and three external vertices. -/
theorem numInternal_numExternal_tripod :
    numInternal (mk (tripodDrawing 1)) = 1 ∧ numExternal (mk (tripodDrawing 1)) = 3 :=
  ⟨rfl, rfl⟩

/-- The orientation of an internal vertex is part of a diagram: the tripod on the circle and its
mirror image, in which the cyclic order at the internal vertex is reversed, are different
diagrams. -/
theorem not_same_tripod_mirrorTripod :
    ¬ Drawing.Same (⟨CircleGraph.tripod, CircleGraph.tripodOf_linked 1⟩ : Drawing 1 3)
      (⟨CircleGraph.mirrorTripod, CircleGraph.tripodOf_linked (Equiv.swap 1 2)⟩ : Drawing 1 3) := by
  rintro ⟨f, g, r, hg, hpair⟩
  have key : ∀ i : Fin 3, Equiv.swap (1 : Fin 3) 2 (i + r 0) = g i := fun i =>
    Sum.inr_injective (hpair (Sum.inl (0, i)))
  have h : ∀ l : Fin 3, Equiv.swap (1 : Fin 3) 2 (finRotate 3 l + r 0)
      = finRotate 3 (Equiv.swap (1 : Fin 3) 2 (l + r 0)) := fun l => by
    rw [key, key]
    exact hg l
  revert h
  generalize r 0 = c
  revert c
  decide

/-- The tripod and its mirror image are different elements of the set of diagrams. -/
theorem mk_tripod_ne_mk_mirrorTripod :
    mk (tripodDrawing 1) ≠ mk (tripodDrawing (Equiv.swap 1 2)) := fun h =>
  not_same_tripod_mirrorTripod ((mk_eq_mk_iff _ _).mp h)

/-- A permutation of three letters is a rotation or a reflection. -/
theorem perm_three (τ : Equiv.Perm (Fin 3)) :
    (∀ i, τ i = i + τ 0) ∨ ∀ i, τ i = τ 0 - i := by
  have key : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = 1 + a ∧ c = 2 + a) ∨ (b = a - 1 ∧ c = a - 2) := by decide
  rcases key (τ 0) (τ 1) (τ 2) (by simp) (by simp) (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    intro i
    fin_cases i
    · simp
    · exact h1
    · exact h2
  · right
    intro i
    fin_cases i
    · simp
    · exact h1
    · exact h2

/-- There are exactly two tripods on the circle: whatever the external vertices at which its
three half-edges end, a tripod is the tripod or its mirror image. -/
theorem same_tripodDrawing (τ : Equiv.Perm (Fin 3)) :
    (tripodDrawing τ).Same (tripodDrawing 1) ∨
      (tripodDrawing τ).Same (tripodDrawing (Equiv.swap 1 2)) := by
  rcases perm_three τ with h | h
  · refine Or.inl ⟨Equiv.refl _, Equiv.refl _, fun _ => τ 0, fun l => rfl, ?_⟩
    rintro (⟨v, i⟩ | l)
    · exact congrArg Sum.inr (h i).symm
    · have hl : τ.symm l + τ 0 = l := by
        have := h (τ.symm l)
        rwa [Equiv.apply_symm_apply, eq_comm] at this
      exact congrArg (fun j => (Sum.inl (0, j) : HalfEdge (Fin 1) (Fin 3))) hl.symm
  · have hswap : ∀ i : Fin 3, Equiv.swap (1 : Fin 3) 2 i = -i := by decide
    refine Or.inr ⟨Equiv.refl _, Equiv.refl _, fun _ => -τ 0, fun l => rfl, ?_⟩
    rintro (⟨v, i⟩ | l)
    · refine congrArg Sum.inr ?_
      change Equiv.swap (1 : Fin 3) 2 (i + -τ 0) = τ i
      rw [hswap, h i]
      abel
    · have hl : τ.symm l + -τ 0 = -l := by
        have h' := h (τ.symm l)
        rw [Equiv.apply_symm_apply] at h'
        calc τ.symm l + -τ 0 = -(τ 0 - τ.symm l) := by abel
          _ = -l := by rw [← h']
      refine congrArg (fun j => (Sum.inl (0, j) : HalfEdge (Fin 1) (Fin 3))) ?_
      change (Equiv.swap (1 : Fin 3) 2).symm l = τ.symm l + -τ 0
      rw [hl, Equiv.symm_swap, hswap]

/-! ### The half-edge from which the cyclic order at a vertex is listed -/

/-- The lollipop on the circle, one internal vertex with a loop joined to one external vertex, is
one diagram, from whichever of its three half-edges the cyclic order at the internal vertex is
listed. -/
theorem same_lollipop_zero_one :
    Drawing.Same (⟨CircleGraph.lollipop 0, CircleGraph.lollipop_linked 0⟩ : Drawing 1 1)
      (⟨CircleGraph.lollipop 1, CircleGraph.lollipop_linked 1⟩ : Drawing 1 1) := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 1, fun l => rfl, ?_⟩
  decide

/-! ### Graphs that are not diagrams -/

/-- A chord together with a theta graph that floats off the circle is not a Chinese character
diagram: it is not connected. -/
theorem not_exists_drawing_thetaChord : ¬ ∃ D : Drawing 2 2, D.1 = CircleGraph.thetaChord := by
  rintro ⟨D, hD⟩
  obtain ⟨l, hl⟩ := D.2 0
  rw [hD] at hl
  exact CircleGraph.thetaChord_not_linked 0 l hl

/-! ### The choices made in a drawing -/

/-- The bijection of the half-edges given by a permutation `f` of the internal vertices, a
permutation `g` of the external vertices and a turn `r v` of the half-edges at each internal
vertex `v`. -/
def turnEquiv {m n : ℕ} (f : Equiv.Perm (Fin m)) (g : Equiv.Perm (Fin n)) (r : Fin m → Fin 3) :
    HalfEdge (Fin m) (Fin n) ≃ HalfEdge (Fin m) (Fin n) :=
  Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) g

/-- The choices made in a drawing do not change the diagram: renaming the internal vertices by
`f`, listing the half-edges at each internal vertex `v` from another one (a turn `r v`) and
renumbering the external vertices by a `g` that keeps their cyclic order, such as a move of the
starting point along the circle, give a drawing of the same diagram. -/
theorem exists_same_map {m n : ℕ} (D : Drawing m n) (f : Equiv.Perm (Fin m))
    (g : Equiv.Perm (Fin n)) (hg : ∀ l, g (finRotate n l) = finRotate n (g l))
    (r : Fin m → Fin 3) :
    ∃ E : Drawing m n, E.1 = D.1.map (turnEquiv f g r) ∧ D.Same E := by
  have hpair : ∀ x, (D.1.map (turnEquiv f g r)).pair (turnEquiv f g r x)
      = turnEquiv f g r (D.1.pair x) := fun x => Diagram.map_pair_apply _ D.1 x
  have hl : ∀ v : Fin m, ∃ l : Fin n,
      (D.1.map (turnEquiv f g r)).Linked (Sum.inl v) (Sum.inr l) := by
    intro v
    obtain ⟨l, hl⟩ := D.2 (f.symm v)
    refine ⟨g l, ?_⟩
    have key := Linked.map (turnEquiv f g r) hpair
      (fun x y hxy => Linked.of_eq (by
        rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | k <;>
          simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
        · subst hxy; rfl
        · subst hxy; rfl))
      hl (Sum.inl (f.symm v, 0)) (Sum.inr l) rfl rfl
    have e : vertexOf (turnEquiv f g r (Sum.inl (f.symm v, 0))) = Sum.inl v :=
      congrArg Sum.inl (f.apply_symm_apply v)
    rwa [e] at key
  exact ⟨⟨_, hl⟩, rfl, f, g, r, hg, hpair⟩

/-- Moving the starting point of the numbering one step along the circle gives a drawing of the
same diagram. -/
theorem exists_same_map_finRotate {m n : ℕ} (D : Drawing m n) :
    ∃ E : Drawing m n, E.1 = D.1.map (turnEquiv 1 (finRotate n) fun _ => 0) ∧ D.Same E :=
  exists_same_map D 1 (finRotate n) (fun _ => rfl) fun _ => 0

/-! ### Connectedness -/

/-- Two vertices of the graph made of the circle and the dashed lines are neighbours when a
dashed line joins them, or when they are external vertices that follow each other on the circle,
so that an arc of the circle joins them. -/
def Neighbours {m n : ℕ} (G : Diagram (Fin m) (Fin n)) (a b : Fin m ⊕ Fin n) : Prop :=
  G.Adj a b ∨ ∃ l : Fin n, (a = Sum.inr l ∧ b = Sum.inr (finRotate n l)) ∨
    (b = Sum.inr l ∧ a = Sum.inr (finRotate n l))

/-- Being neighbours is symmetric. -/
theorem neighbours_symm {m n : ℕ} (G : Diagram (Fin m) (Fin n)) {a b : Fin m ⊕ Fin n}
    (h : Neighbours G a b) : Neighbours G b a := by
  rcases h with h | ⟨l, h | h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨l, Or.inr h⟩
  · exact Or.inr ⟨l, Or.inl h⟩

/-- Being joined by a chain of dashed lines and arcs of the circle is symmetric. -/
theorem reflTransGen_neighbours_symm {m n : ℕ} (G : Diagram (Fin m) (Fin n))
    {a b : Fin m ⊕ Fin n} (h : Relation.ReflTransGen (Neighbours G) a b) :
    Relation.ReflTransGen (Neighbours G) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (neighbours_symm G hbc) ih

/-- The arcs of the circle join the first external vertex to every external vertex. -/
theorem reflTransGen_neighbours_inr {m n : ℕ} (G : Diagram (Fin m) (Fin (n + 1)))
    (l : Fin (n + 1)) : Relation.ReflTransGen (Neighbours G) (Sum.inr 0) (Sum.inr l) := by
  induction l using Fin.induction with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih =>
    refine ih.tail (Or.inr ⟨i.castSucc, Or.inl ⟨rfl, ?_⟩⟩)
    rw [finRotate_apply, Fin.coeSucc_eq_succ]

/-- The condition asked of a drawing is connectedness of the graph made of the circle and the
dashed lines: when there is an external vertex, every internal vertex is joined to an external
one by a chain of dashed lines exactly when any two vertices are joined by a chain of dashed
lines and arcs of the circle. -/
theorem linked_iff_connected {m n : ℕ} (G : Diagram (Fin m) (Fin (n + 1))) :
    (∀ v : Fin m, ∃ l : Fin (n + 1), G.Linked (Sum.inl v) (Sum.inr l)) ↔
      ∀ a b : Fin m ⊕ Fin (n + 1), Relation.ReflTransGen (Neighbours G) a b := by
  have hsymm : ∀ {a b}, Relation.ReflTransGen (Neighbours G) a b →
      Relation.ReflTransGen (Neighbours G) b a := reflTransGen_neighbours_symm G
  have hmono : ∀ a b, G.Linked a b → Relation.ReflTransGen (Neighbours G) a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (Or.inl hbc)
  constructor
  · intro h
    have h0 : ∀ a, Relation.ReflTransGen (Neighbours G) a (Sum.inr 0) := by
      rintro (v | l)
      · obtain ⟨l, hl⟩ := h v
        exact (hmono _ _ hl).trans (hsymm (reflTransGen_neighbours_inr G l))
      · exact hsymm (reflTransGen_neighbours_inr G l)
    exact fun a b => (h0 a).trans (hsymm (h0 b))
  · intro h v
    have key : ∀ a, Relation.ReflTransGen (Neighbours G) a (Sum.inr 0) →
        ∃ l, G.Linked a (Sum.inr l) := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, Linked.refl G _⟩
      | head hac _ ih =>
        rcases hac with hadj | ⟨l, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
        · obtain ⟨l, hl⟩ := ih
          exact ⟨l, hadj.linked.trans hl⟩
        · exact ⟨l, Linked.refl G _⟩
        · exact ⟨_, Linked.refl G _⟩
    exact key _ (h _ _)

/-! ### Diagrams on the skeleton made of one circle -/

/-- A drawing as a Jacobi diagram on the skeleton made of one circle, cut at the starting point
of the numbering: the external vertices are the legs, listed in their order along the circle. -/
def toTangleDiagram {m n : ℕ} (D : Drawing m n) : TangleDiagram Unit where
  V := Fin m
  L := Fin n
  graph := D.1
  legs := fun _ => List.finRange n
  legs_nodup := fun _ => List.nodup_finRange n
  legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
  legs_cover := fun l => ⟨(), List.mem_finRange l⟩
  linked_leg := D.2

/-- A permutation of `0, …, k` that commutes with the cyclic successor is a shift. -/
theorem apply_eq_add_of_commute {k : ℕ} (g : Equiv.Perm (Fin (k + 1)))
    (hg : ∀ l, g (finRotate (k + 1) l) = finRotate (k + 1) (g l)) (l : Fin (k + 1)) :
    g l = l + g 0 := by
  induction l using Fin.induction with
  | zero => rw [zero_add]
  | succ i ih =>
    have h := hg i.castSucc
    rw [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ] at h
    rw [h, ih, ← Fin.coeSucc_eq_succ, add_right_comm]

/-- A renumbering of the points `0, …, n - 1` keeps their cyclic order exactly when it turns the
list `0, …, n - 1` into a rotation of itself. -/
theorem isRotated_finRange_map_iff {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (List.finRange n).IsRotated ((List.finRange n).map g) ↔
      ∀ l, g (finRotate n l) = finRotate n (g l) := by
  cases n with
  | zero => exact ⟨fun _ l => l.elim0, fun _ => by simp⟩
  | succ k =>
    constructor
    · rintro ⟨j, hj⟩ l
      have key : ∀ l : Fin (k + 1), g l = l + Fin.ofNat (k + 1) j := by
        intro l
        have h1 : ((List.finRange (k + 1)).rotate j)[(l : ℕ)]'(by simp; omega)
            = ((List.finRange (k + 1)).map g)[(l : ℕ)]'(by simp; omega) := by
          simp only [hj]
        rw [List.getElem_rotate, List.getElem_map, List.getElem_finRange,
          List.getElem_finRange] at h1
        have h2 : g l = Fin.cast List.length_finRange
            ⟨((l : ℕ) + j) % (List.finRange (k + 1)).length, Nat.mod_lt _ (by simp)⟩ := h1.symm
        rw [h2]
        apply Fin.ext
        simp [Fin.val_add]
      rw [finRotate_apply, finRotate_apply, key, key, add_right_comm]
    · intro hg
      refine ⟨(g 0 : ℕ), List.ext_getElem (by simp) fun i h1 h2 => ?_⟩
      have hi : i < k + 1 := by simpa using h2
      have e : g ⟨i, hi⟩ = ⟨i, hi⟩ + g 0 := apply_eq_add_of_commute g hg ⟨i, hi⟩
      rw [List.getElem_rotate, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
      refine Eq.trans ?_ e.symm
      apply Fin.ext
      simp [Fin.val_add]

/-- Two drawings show the same diagram exactly when the Jacobi diagrams that they give on the
skeleton made of one circle are equivalent. -/
theorem equivalent_toTangleDiagram_iff {m n m' n' : ℕ} (D : Drawing m n) (E : Drawing m' n') :
    EquivalentAt (fun _ : Unit => SiteKind.circle) (toTangleDiagram D) (toTangleDiagram E)
      ↔ D.Same E := by
  constructor
  · rintro ⟨f, g, r, hpair, hlegs⟩
    have hlegs' : (List.finRange n').IsRotated ((List.finRange n).map g) := hlegs ()
    obtain rfl : n = n' := Fin.equiv_iff_eq.mp ⟨g⟩
    exact ⟨f, g, r, (isRotated_finRange_map_iff g).mp hlegs', hpair⟩
  · rintro ⟨f, g, r, hg, hpair⟩
    obtain rfl : n = n' := Fin.equiv_iff_eq.mp ⟨g⟩
    exact ⟨f, g, r, hpair, fun _ => (isRotated_finRange_map_iff g).mpr hg⟩

/-- Every Jacobi diagram on the skeleton made of one circle is equivalent to the diagram given by
a drawing: name its trivalent vertices by numbers and number its legs along the circle. -/
theorem exists_equivalent_toTangleDiagram (T : TangleDiagram Unit) :
    ∃ (m n : ℕ) (D : Drawing m n),
      EquivalentAt (fun _ : Unit => SiteKind.circle) T (toTangleDiagram D) := by
  obtain ⟨eV⟩ : Nonempty (T.V ≃ Fin (Fintype.card T.V)) := ⟨Fintype.equivFin T.V⟩
  have hcover : ∀ l : T.L, l ∈ T.legs () := fun l => by
    obtain ⟨s, hs⟩ := T.legs_cover l
    exact hs
  let eL : T.L ≃ Fin (T.legs ()).length :=
    (List.Nodup.getEquivOfForallMemList (T.legs ()) (T.legs_nodup ()) hcover).symm
  have hpair : ∀ x, (T.graph.map (halfEdgeEquiv eV eL)).pair (halfEdgeEquiv eV eL x)
      = halfEdgeEquiv eV eL (T.graph.pair x) := fun x => Diagram.map_pair_apply _ T.graph x
  have hl : ∀ v : Fin (Fintype.card T.V), ∃ l : Fin (T.legs ()).length,
      (T.graph.map (halfEdgeEquiv eV eL)).Linked (Sum.inl v) (Sum.inr l) := by
    intro v
    obtain ⟨l, hl⟩ := T.linked_leg (eV.symm v)
    refine ⟨eL l, ?_⟩
    have key := Linked.map (halfEdgeEquiv eV eL) hpair
      (fun x y hxy => Linked.of_eq (by
        rcases x with ⟨v, i⟩ | l <;> rcases y with ⟨w, j⟩ | k <;>
          simp only [vertexOf, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hxy
        · subst hxy; rfl
        · subst hxy; rfl))
      hl (Sum.inl (eV.symm v, 0)) (Sum.inr l) rfl rfl
    have e : vertexOf (halfEdgeEquiv eV eL (Sum.inl (eV.symm v, 0))) = Sum.inl v :=
      congrArg Sum.inl (eV.apply_symm_apply v)
    rwa [e] at key
  refine ⟨_, _, ⟨_, hl⟩, eV, eL, fun _ => 0, fun x => ?_, fun _ => ?_⟩
  · have key : (T.graph.map (halfEdgeEquiv eV eL)).pair (turnMap eV eL (fun _ => 0) x)
        = turnMap eV eL (fun _ => 0) (T.graph.pair x) := by
      rw [turnMap_zero, turnMap_zero]
      exact hpair x
    exact key
  · have hmap : (T.legs ()).map eL = List.finRange (T.legs ()).length := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_finRange]
      exact (Equiv.symm_apply_eq _).mpr rfl
    have key : (List.finRange (T.legs ()).length).IsRotated ((T.legs ()).map eL) := by
      rw [hmap]
    exact key

/-- The degree of the diagram on a circle given by a drawing is half the number of its vertices,
internal and external. -/
theorem degree_toTangleDiagram {m n : ℕ} (D : Drawing m n) :
    (toTangleDiagram D).degree = (m + n) / 2 := by
  change (Fintype.card (Fin m) + Fintype.card (Fin n)) / 2 = (m + n) / 2
  rw [Fintype.card_fin, Fintype.card_fin]

end ChineseCharacterDiagramSanity

end Jacobi
