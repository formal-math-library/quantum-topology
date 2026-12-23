/-
Tests for the equivalence of marked diagrams under a chosen set of moves.
-/
import Canon.Diagram.MoveEquivalence
import Canon.Diagram.SurfaceMoves.Sanity

/-!
# Tests: move-equivalence for a chosen set of moves

* All four kinds of moves coincide off a disc, and the full set gives back
  `MoveEquivalentVia`.
* The relation is an equivalence which records the bijection of components, contains isotopy
  and the moves, is the least such relation, and with no move is isotopy.
* Whatever the moves, it keeps components in their connected components of the surface, so two
  circles on two planes are not equivalent to two circles on one plane.
* The kink, the two opposite kinks, the finger and the strand moved across a crossing tell the
  three named sets apart, member by member.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' n'' : ℕ} {M M' : ∀ m, MarkedDiagram J F m → MarkedDiagram J F m → Prop}

/-! ### The moves are local -/

/-- Coinciding off a disc is symmetric. -/
theorem AgreeOutsideDisc.symm {D D' : MarkedDiagram J F n} (h : D.AgreeOutsideDisc D') :
    D'.AgreeOutsideDisc D := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, fun i u hu => ⟨(h i u hu.symm).1.symm, (h i u hu.symm).2.symm⟩⟩

/-- A first move happens inside a disc. -/
theorem IsMove1.agreeOutsideDisc {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    D.AgreeOutsideDisc D' := by
  have key : ∀ {D D' : MarkedDiagram J F n} {e i a b s t}, D.AddsKink D' e i a b s t →
      D.AgreeOutsideDisc D' := fun {D D' e i a b s t} h => by
    refine ⟨e, h.1, fun j u hu => h.2.1 j u fun hin => ?_⟩
    exact hu.elim (fun hu => hu ((h.2.2.1 j u).2 hin.onArc))
      fun hu => hu ((h.2.2.2.1 j u).2 hin.onArc)
  rcases h with ⟨_, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
  · exact key h
  · exact (key h).symm

/-- A framed first move happens inside a disc. -/
theorem IsFramedMove1.agreeOutsideDisc {D D' : MarkedDiagram J F n} (h : D.IsFramedMove1 D') :
    D.AgreeOutsideDisc D' := by
  have key : ∀ {D D' : MarkedDiagram J F n} {e i a b s t s' t'},
      D.AddsTwoKinks D' e i a b s t s' t' → D.AgreeOutsideDisc D' :=
    fun {D D' e i a b s t s' t'} h => by
      refine ⟨e, h.1, fun j u hu => h.2.1 j u fun hin => ?_⟩
      exact hu.elim (fun hu => hu ((h.2.2.1 j u).2 hin.onArc))
        fun hu => hu ((h.2.2.2.1 j u).2 hin.onArc)
  rcases h with ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h⟩
  · exact key h
  · exact (key h).symm

/-- A second move happens inside a disc. -/
theorem IsMove2.agreeOutsideDisc {D D' : MarkedDiagram J F n} (h : D.IsMove2 D') :
    D.AgreeOutsideDisc D' := by
  have key : ∀ {D D' : MarkedDiagram J F n} {e i j a b a' b' p q},
      D.AddsBigon D' e i j a b a' b' p q → D.AgreeOutsideDisc D' :=
    fun {D D' e i j a b a' b' p q} h => by
      refine ⟨e, h.1, fun k u hu => h.2.1 k u ?_ ?_⟩ <;> intro hin
      · exact hu.elim (fun hu => hu ((h.2.2.1 k u).2 (Or.inl hin.onArc)))
          fun hu => hu ((h.2.2.2.1 k u).2 (Or.inl hin.onArc))
      · exact hu.elim (fun hu => hu ((h.2.2.1 k u).2 (Or.inr hin.onArc)))
          fun hu => hu ((h.2.2.2.1 k u).2 (Or.inr hin.onArc))
  rcases h with ⟨_, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩
  · exact key h
  · exact (key h).symm

/-- A third move happens inside a disc. -/
theorem IsMove3.agreeOutsideDisc {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    D.AgreeOutsideDisc D' := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hout, hT, hT', -⟩ := h
  refine ⟨e, he, fun l u hu => hout l u ?_ ?_ ?_⟩ <;> intro hin <;>
    refine hu.elim (fun hu => hu ((hT.1 l u).2 ?_)) fun hu => hu ((hT'.1 l u).2 ?_)
  · exact Or.inl hin.onArc
  · exact Or.inl hin.onArc
  · exact Or.inr (Or.inl hin.onArc)
  · exact Or.inr (Or.inl hin.onArc)
  · exact Or.inr (Or.inr hin.onArc)
  · exact Or.inr (Or.inr hin.onArc)

/-! ### An equivalence relation -/

/-- An isotopy alone gives the relation, with its bijection of components, for every set of
moves. -/
theorem MoveEquiv.of_isotopicVia {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') : D.MoveEquiv M e D' := by
  simpa using MoveEquiv.isotopy (MoveEquiv.refl (M := M) (D := D)) h

/-- A single move of the set gives the relation, components staying in place. -/
theorem MoveEquiv.of_move {D D' : MarkedDiagram J F n} (h : D.AgreeOutsideDisc D')
    (hM : M n D D') : D.MoveEquiv M (Equiv.refl (Fin n)) D' :=
  MoveEquiv.move MoveEquiv.refl h (Or.inl hM)

/-- Sequences compose, and so do their bijections. -/
theorem MoveEquiv.trans {D : MarkedDiagram J F n} {X : MarkedDiagram J F n'}
    {Y : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {f : Fin n' ≃ Fin n''}
    (h : D.MoveEquiv M e X) (h' : X.MoveEquiv M f Y) : D.MoveEquiv M (e.trans f) Y := by
  induction h' with
  | refl => simpa using h
  | isotopy _ hiso ih =>
    rw [← Equiv.trans_assoc]
    exact MoveEquiv.isotopy ih hiso
  | move _ hag hm ih => exact MoveEquiv.move ih hag hm

/-- Sequences reverse, a move backwards undoing a move, and the bijection is inverted. -/
theorem MoveEquiv.symm {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.MoveEquiv M e D') : D'.MoveEquiv M e.symm D := by
  induction h with
  | refl => exact MoveEquiv.refl
  | isotopy _ hiso ih => exact (MoveEquiv.of_isotopicVia hiso.symm).trans ih
  | move _ hag hm ih =>
    simpa using (MoveEquiv.move MoveEquiv.refl hag.symm hm.symm).trans ih

/-- More moves give a coarser relation. -/
theorem MoveEquiv.mono (hM : ∀ m X Y, M m X Y → M' m X Y) {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.MoveEquiv M e D') :
    D.MoveEquiv M' e D' := by
  induction h with
  | refl => exact MoveEquiv.refl
  | isotopy _ hiso ih => exact MoveEquiv.isotopy ih hiso
  | move _ hag hm ih => exact MoveEquiv.move ih hag (hm.imp (hM _ _ _) (hM _ _ _))

/-- It is the least equivalence with isotopies and moves: any reflexive, symmetric and transitive
family of relations which holds along isotopies and for the local pairs of the set holds along
it. -/
theorem MoveEquiv.least
    {R : ∀ m m', (Fin m ≃ Fin m') → MarkedDiagram J F m → MarkedDiagram J F m' → Prop}
    (hrefl : ∀ {m} X, R m m (Equiv.refl _) X X)
    (hsymm : ∀ {m m' f X Y}, R m m' f X Y → R m' m f.symm Y X)
    (htrans : ∀ {a b c f g X Y Z}, R a b f X Y → R b c g Y Z → R a c (f.trans g) X Z)
    (hiso : ∀ {m m' f} {X : MarkedDiagram J F m} {Y : MarkedDiagram J F m'},
      X.IsotopicVia f Y → R m m' f X Y)
    (hmove : ∀ {m} {X Y : MarkedDiagram J F m}, X.AgreeOutsideDisc Y → M m X Y →
      R m m (Equiv.refl _) X Y)
    {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'}
    (h : D.MoveEquiv M e D') : R n n' e D D' := by
  induction h with
  | refl => exact hrefl D
  | isotopy _ h' ih => exact htrans ih (hiso h')
  | move _ hag hm ih =>
    have hr := hm.elim (fun hm => hmove hag hm) fun hm => by
      simpa using hsymm (hmove hag.symm hm)
    simpa using htrans ih hr

/-- With no move, two diagrams are equivalent exactly when an isotopy carries one onto the
other, with the same bijection of components. -/
theorem moveEquiv_empty_iff [IsManifold J ∞ F] [T2Space F] {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} :
    D.MoveEquiv (fun _ _ _ => False) e D' ↔ D.IsotopicVia e D' := by
  refine ⟨fun h => ?_, MoveEquiv.of_isotopicVia⟩
  induction h with
  | refl => exact IsotopicVia.refl D
  | isotopy _ h' ih => exact ih.trans h'
  | move _ _ hm _ => exact hm.elim id id |>.elim

/-- Full move-equivalence is the relation generated by isotopy and the moves `R̄₁`, `R̄₂`,
`R̄₃`, with the same bijection of components. -/
theorem moveEquiv_fullMoves_iff {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} : D.MoveEquiv fullMoveSet e D' ↔ D.MoveEquivalentVia e D' := by
  constructor <;> intro h
  · induction h with
    | refl => exact MoveEquivalentVia.refl
    | isotopy _ h' ih => exact MoveEquivalentVia.isotopy ih h'
    | move _ _ hm ih =>
      rcases hm with (hm | hm | hm) | (hm | hm | hm)
      · exact MoveEquivalentVia.move1 ih hm
      · exact MoveEquivalentVia.move2 ih hm
      · exact MoveEquivalentVia.move3 ih hm
      · exact MoveEquivalentVia.move1 ih hm.symm
      · exact MoveEquivalentVia.move2 ih hm.symm
      · exact MoveEquivalentVia.move3 ih hm.symm
  · induction h with
    | refl => exact MoveEquiv.refl
    | isotopy _ h' ih => exact MoveEquiv.isotopy ih h'
    | move1 _ hm ih => exact MoveEquiv.move ih hm.agreeOutsideDisc (Or.inl (Or.inl hm))
    | move2 _ hm ih =>
      exact MoveEquiv.move ih hm.agreeOutsideDisc (Or.inl (Or.inr (Or.inl hm)))
    | move3 _ hm ih =>
      exact MoveEquiv.move ih hm.agreeOutsideDisc (Or.inl (Or.inr (Or.inr hm)))

/-- Regularly equivalent diagrams are fully and framed equivalent. -/
theorem MoveEquiv.of_regular {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.MoveEquiv regularMoveSet e D') :
    D.MoveEquiv fullMoveSet e D' ∧ D.MoveEquiv framedMoveSet e D' :=
  ⟨h.mono fun _ _ _ => Or.inr, h.mono fun _ _ _ => Or.inr⟩

/-- One move of a named set gives its equivalence. -/
theorem MoveEquiv.of_named {D D' : MarkedDiagram J F n} :
    (regularMoveSet n D D' → D.MoveEquiv regularMoveSet (Equiv.refl _) D') ∧
    (fullMoveSet n D D' → D.MoveEquiv fullMoveSet (Equiv.refl _) D') ∧
    (framedMoveSet n D D' → D.MoveEquiv framedMoveSet (Equiv.refl _) D') := by
  have hreg : regularMoveSet n D D' → D.AgreeOutsideDisc D' :=
    fun h => h.elim IsMove2.agreeOutsideDisc IsMove3.agreeOutsideDisc
  refine ⟨fun h => .of_move (hreg h) h,
    fun h => .of_move (h.elim IsMove1.agreeOutsideDisc hreg) h,
    fun h => .of_move (h.elim IsFramedMove1.agreeOutsideDisc hreg) h⟩

/-! ### What no set of moves changes -/

/-- Whatever the moves, corresponding components lie in one connected component of the
surface. -/
theorem MoveEquiv.connectedComponent_apply_eq {D : MarkedDiagram J F n}
    {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'} (h : D.MoveEquiv M e D') (i : Fin n)
    (s t : ℝ) : connectedComponent (D' (e i) t) = connectedComponent (D i s) := by
  induction h generalizing t with
  | refl => exact D.connectedComponent_apply_eq i t s
  | isotopy _ hiso ih => exact (hiso.connectedComponent_apply_eq _ t t).trans (ih t)
  | @move m f X Y _ hag _ ih =>
    obtain ⟨c, hc, hout⟩ := hag
    refine Eq.trans ?_ (ih t)
    by_cases hex : ∃ u, X (f i) u ∉ disc c ∨ Y (f i) u ∉ disc c
    · obtain ⟨u, hu⟩ := hex
      rw [Y.connectedComponent_apply_eq _ t u, (hout _ u hu).1,
        X.connectedComponent_apply_eq _ u t]
    · push Not at hex
      exact hc.connectedComponent_eq (hex t).2 (hex t).1

/-- Non-example for every set of moves: a circle on each of two planes is not equivalent to two
circles on the same plane. -/
theorem not_moveEquiv_twoSheets
    (M : ∀ m, MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) m →
      MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2) ⊕ EuclideanSpace ℝ (Fin 2)) m → Prop)
    (e : Fin 2 ≃ Fin 2) :
    ¬ (sheetCircles ![false, true]).MoveEquiv M e (sheetCircles ![false, false]) := by
  intro h
  have h1 := h.connectedComponent_apply_eq 1 0 0
  generalize e 1 = j at h1
  rw [sheetCircles_apply, sheetCircles_apply, connectedComponent_sheetIncl_eq_iff] at h1
  fin_cases j <;> simp at h1

/-! ### Knots in the plane -/

/-- For knot diagrams in the plane, a move of any set can be undone. -/
theorem moveEquiv_symm_plane :
    ∀ (M : ∀ m, MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) m →
        MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) m → Prop)
      (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
      (e : Fin 1 ≃ Fin 1), D.MoveEquiv M e D' → D'.MoveEquiv M e.symm D :=
  fun _ _ _ _ h => h.symm

/-- For knot diagrams in the plane, isotopic diagrams are equivalent under any set of moves. -/
theorem moveEquiv_of_isotopicVia_plane :
    ∀ (M : ∀ m, MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) m →
        MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) m → Prop)
      (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
      (e : Fin 1 ≃ Fin 1), D.IsotopicVia e D' → D.MoveEquiv M e D' :=
  fun _ _ _ _ h => MoveEquiv.of_isotopicVia h

/-! ### The kinds of moves exclude one another -/

/-- A diagram without vertices which becomes another by a first or a framed first move gives it
vertices of one component with itself only. -/
theorem not_isMove1_and_not_isFramedMove1_of_meet {D D' : MarkedDiagram J F n} {k l : Fin n}
    {u w : ℝ} (hkl : k ≠ l) (hmeet : D' k u = D' l w)
    (hD : ∀ i j s t, D i s = D j t → SameParam i j s t) :
    ¬ D.IsMove1 D' ∧ ¬ D.IsFramedMove1 D' := by
  have key : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (a b : ℝ),
      (∀ j v, ¬ PlaneDiagram.InArc i a b j v → D' j v = D j v) →
      (∀ j v, D' j v ∈ disc e ↔ PlaneDiagram.OnArc i a b j v) → False := by
    intro e i a b hout hdisc
    refine hkl (hD k l u w ?_).1
    rw [← hout k u fun hin => ?_, ← hout l w fun hin => ?_]
    · exact hmeet
    · have hw := (hdisc l w).2 hin.onArc
      rw [← hmeet] at hw
      exact hkl (((hdisc k u).1 hw).1.trans hin.1.symm)
    · have hu := (hdisc k u).2 hin.onArc
      rw [hmeet] at hu
      exact hkl (hin.1.trans ((hdisc l w).1 hu).1.symm)
  constructor
  · rintro (⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩)
    · exact key e i a b (fun j v hv => (h.2.1 j v hv).1) h.2.2.2.1
    · exact h.vertex.2.1 (hD i i s t h.vertex.1)
  · rintro (⟨e, i, a, b, s, t, s', t', h⟩ | ⟨e, i, a, b, s, t, s', t', h⟩)
    · exact key e i a b (fun j v hv => (h.2.1 j v hv).1) h.2.2.2.1
    · exact h.vertices.2.2.1 (hD i i s t h.vertices.1)

/-- The framed first move keeps every vertex of the diagram to which the kinks are added. -/
theorem AddsTwoKinks.eq_of_vertex {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') {k l : Fin n} {u w : ℝ} (hv : D k u = D l w)
    (hne : ¬ SameParam k l u w) : D' k u = D k u := by
  refine (h.2.1 k u fun hin => ?_).1
  obtain ⟨hk, m, hm⟩ := hin.onArc
  have hw := (h.2.2.1 k u).2 hin.onArc
  rw [hv] at hw
  obtain ⟨hl, m', hm'⟩ := (h.2.2.1 l w).1 hw
  subst hk hl
  refine h.vertices.2.2.2.2.2.2.2 _ hm _ hm' (ne_of_not_sameParam hne rfl m m') ?_
  rw [(D.periodic l).int_mul m u, (D.periodic l).int_mul m' w, hv]

/-- A third move is none of the other three: it keeps the vertices neither of the first diagram
nor of the second. -/
theorem IsMove3.not_other_move {D D' : MarkedDiagram J F n} (h : D.IsMove3 D') :
    ¬ D.IsMove1 D' ∧ ¬ D.IsFramedMove1 D' ∧ ¬ D.IsMove2 D' := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, -, hT, hT', hord, -⟩ := h
  have key : ∀ (X Y : MarkedDiagram J F n) (p q p' q' : ℝ × ℝ) (w w' : ℝ × ℝ),
      X.IsTriangle e i j k a b a' b' a'' b'' p q w →
      Y.IsTriangle e i j k a b a' b' a'' b'' p' q' w' →
      (∀ c d u v, X c u = X d v → ¬ SameParam c d u v → Y c u = X c u) → p = p' ∧ q = q' := by
    intro X Y p q p' q' w w' hX hY hkeep
    obtain ⟨-, -, -, -, hp, hq, -, op, oq, -⟩ := hX
    obtain ⟨-, -, -, -, hp', hq', -⟩ := hY
    obtain ⟨p1, p2, ep⟩ : p ∈ X.arcMeet i a b j a' b' := hp ▸ Set.mem_singleton p
    obtain ⟨q1, q2, eq⟩ : q ∈ X.arcMeet i a b k a'' b'' := hq ▸ Set.mem_singleton q
    have hY1 : p ∈ Y.arcMeet i a b j a' b' := ⟨p1, p2, by
      rw [hkeep _ _ _ _ ep op.not_sameParam,
        hkeep _ _ _ _ ep.symm fun hs => op.not_sameParam hs.symm, ep]⟩
    have hY2 : q ∈ Y.arcMeet i a b k a'' b'' := ⟨q1, q2, by
      rw [hkeep _ _ _ _ eq oq.not_sameParam,
        hkeep _ _ _ _ eq.symm fun hs => oq.not_sameParam hs.symm, eq]⟩
    rw [hp'] at hY1
    rw [hq'] at hY2
    exact ⟨hY1, hY2⟩
  have no : ¬ ((∀ c d u v, D c u = D d v → ¬ SameParam c d u v → D' c u = D c u) ∨
      ∀ c d u v, D' c u = D' d v → ¬ SameParam c d u v → D c u = D' c u) := by
    intro hor
    obtain ⟨hx, hy⟩ : x = x' ∧ y = y' := hor.elim (key D D' x y x' y' z z' hT hT')
      fun hor => (key D' D x' y' x y z' z hT' hT hor).imp Eq.symm Eq.symm
    subst hx hy
    exact not_oppositeOrder_self _ _ hord
  refine ⟨fun hm => no ?_, fun hm => no ?_, fun hm => no ?_⟩
  · exact hm.vertex_eq.imp (fun h c d u v e1 e2 => (h c d u v e1 e2).1)
      fun h c d u v e1 e2 => (h c d u v e1 e2).1
  · rcases hm with ⟨_, _, _, _, _, _, _, _, hk⟩ | ⟨_, _, _, _, _, _, _, _, hk⟩
    · exact Or.inl fun c d u v e1 e2 => hk.eq_of_vertex e1 e2
    · exact Or.inr fun c d u v e1 e2 => hk.eq_of_vertex e1 e2
  · exact hm.vertex_eq.imp (fun h c d u v e1 e2 => (h c d u v e1 e2).1)
      fun h c d u v e1 e2 => (h c d u v e1 e2).1

/-- Two opposite kinks added to the round circle are not a second move: each of the two loops of
the bottom kink would have to lie inside one of two disjoint arcs, and an arc has no double
point. -/
theorem not_isMove2_two_kinks (r : Bool) :
    ¬ (ofPlane (Witness.kinkDiagram false false r r)).IsMove2
      (ofPlane (Witness.kinkDiagram true true r r)) := by
  have hpi := Real.pi_pos
  set P := ofPlane (Witness.kinkDiagram false false r r) with hP
  set Q := ofPlane (Witness.kinkDiagram true true r r) with hQ
  have hround : ∀ (i : Fin 1) t, P i t = markedRound 0 t := fun i t => by
    rw [markedRound_apply]
    exact Witness.kinkDiagram_false_false_apply r r i t
  have hnov : ∀ i j s t, P i s = P j t → SameParam i j s t := fun i j s t h => by
    obtain ⟨-, hk⟩ := markedRound_sameParam ((hround i s).symm.trans (h.trans (hround j t)))
    exact ⟨Subsingleton.elim _ _, hk⟩
  rintro (⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩)
  swap
  · exact h.vertices.2.2.1 (hnov i j p.1 p.2 h.vertices.1)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain ⟨-, hout, -, -, -, -, hdis, hs1, hs2, -⟩ := h
  -- the parameters of each closed arc, up to whole turns, form a closed set
  let A : ℝ → ℝ → Set ℝ := fun c d => (fun u : ℝ => (u : Real.Angle)) ⁻¹'
    ((fun u : ℝ => (u : Real.Angle)) '' Set.Icc c d)
  have hA : ∀ c d u, u ∈ A c d ↔ ∃ m : ℤ, u + m * (2 * Real.pi) ∈ Set.Icc c d := by
    intro c d u
    constructor
    · rintro ⟨v, hv, hvu⟩
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hvu
      refine ⟨m, ?_⟩
      rwa [show u + (m : ℝ) * (2 * Real.pi) = v by linarith]
    · rintro ⟨m, hm⟩
      exact ⟨_, hm, Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨m, by ring⟩⟩
  have hclosed : ∀ c d, IsClosed (A c d) := fun c d =>
    (isCompact_Icc.image Real.Angle.continuous_coe).isClosed.preimage Real.Angle.continuous_coe
  have hdiff : ∀ t ∈ Set.Ioo (-(5 * Real.pi / 6)) (-(Real.pi / 6)), t ≠ -(Real.pi / 2) →
      Q 0 t ≠ P 0 t := by
    intro t ht hne heq
    have h0 := congrFun (congrArg WithLp.ofLp (show Witness.kinkDiagram true true r r 0 t =
      Witness.kinkDiagram false false r r 0 t from heq)) 0
    rw [Witness.kinkDiagram_apply, Witness.kinkDiagram_false_false_apply] at h0
    simp only [Matrix.cons_val_zero] at h0
    have hcos : Real.cos t ≠ 0 := by
      intro hc
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : Real.cos (t + Real.pi) = 0 := by rw [Real.cos_add_pi, hc, neg_zero]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith⟩).ne' this
      · exact (Real.cos_pos_of_mem_Ioo ⟨hlt, by linarith [ht.2]⟩).ne' hc
    have hsin : Real.sin t ≤ -(2 / 5) := by
      have h1 : 1 / 2 ≤ Real.sin (-t) := by
        rcases le_or_gt (-t) (Real.pi / 2) with hle | hle
        · rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle (by linarith [ht.2])
        · rw [← Real.sin_pi_sub (-t), ← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
            (by linarith [ht.1])
      rw [Real.sin_neg] at h1
      linarith
    have hprof : Witness.kinkProfile true true (Real.sin t) = 1 :=
      mul_left_cancel₀ hcos (h0.trans (mul_one _).symm)
    rw [Witness.kinkProfile, cond_true, cond_true, Witness.kinkFactor_of_le (by linarith),
      Witness.kinkFactor_of_ge (by linarith), one_mul] at hprof
    linarith
  have hsub : Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) ⊆ A a b ∪ A a' b' := by
    have hin : ∀ t ∈ Set.Ioo (-(5 * Real.pi / 6)) (-(Real.pi / 6)), t ≠ -(Real.pi / 2) →
        t ∈ A a b ∪ A a' b' := by
      intro t ht hne
      by_contra hn
      refine hdiff t ht hne (hout 0 t ?_ ?_).1 <;> intro hi
      · exact hn (Or.inl ((hA a b t).2 hi.onArc.2))
      · exact hn (Or.inr ((hA a' b' t).2 hi.onArc.2))
    have hcl := (hclosed a b).union (hclosed a' b')
    intro t ht
    have h2 : t ∈ Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 2)) ∪
        Set.Icc (-(Real.pi / 2)) (-(Real.pi / 6)) :=
      (le_total t (-(Real.pi / 2))).imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩
    rcases h2 with h2 | h2
    · rw [← closure_Ioo (by linarith : (-(5 * Real.pi / 6)) ≠ -(Real.pi / 2))] at h2
      exact hcl.closure_subset_iff.2
        (fun v hv => hin v ⟨hv.1, by linarith [hv.2]⟩ hv.2.ne) h2
    · rw [← closure_Ioo (by linarith : (-(Real.pi / 2)) ≠ -(Real.pi / 6))] at h2
      exact hcl.closure_subset_iff.2
        (fun v hv => hin v ⟨by linarith [hv.1], hv.2⟩ hv.1.ne') h2
  have hne2 : A a b ∩ A a' b' = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, hA, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro ⟨m, hm⟩ m' hm'
    have hmem : (t + (m : ℝ) * (2 * Real.pi), t + (m' : ℝ) * (2 * Real.pi)) ∈
        P.arcMeet 0 a b 0 a' b' :=
      ⟨hm, hm', by rw [(P.periodic 0).int_mul m t, (P.periodic 0).int_mul m' t]⟩
    rw [hdis] at hmem
    exact hmem
  have hone : Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) ⊆ A a b ∨
      Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) ⊆ A a' b' := by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc _ _ (hclosed a b)
      (hclosed a' b') hsub ?_
    rw [hne2, Set.inter_empty]
  have heq : Q 0 (-(5 * Real.pi / 6)) = Q 0 (-(Real.pi / 6)) :=
    (Witness.kinkDiagram_neg_five_pi_div_six true r r 0).trans
      (Witness.kinkDiagram_neg_pi_div_six true r r 0).symm
  have hns : ¬ SameParam (0 : Fin 1) 0 (-(5 * Real.pi / 6)) (-(Real.pi / 6)) := by
    rintro ⟨-, m, hm⟩
    have h1 : (m : ℝ) = -1 / 3 := by
      field_simp at hm
      nlinarith
    have h3 : (3 * m : ℤ) = -1 := by exact_mod_cast (by linarith : (3 * m : ℝ) = -1)
    omega
  have hmem5 : -(5 * Real.pi / 6) ∈ Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) :=
    ⟨le_refl _, by linarith⟩
  have hmem1 : -(Real.pi / 6) ∈ Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) :=
    ⟨by linarith, le_refl _⟩
  have close : ∀ c d, Set.Icc (-(5 * Real.pi / 6)) (-(Real.pi / 6)) ⊆ A c d →
      Q.arcSelfMeet 0 c d = ∅ → False := by
    intro c d hcd hs
    obtain ⟨m, hm⟩ := (hA c d _).1 (hcd hmem5)
    obtain ⟨m', hm'⟩ := (hA c d _).1 (hcd hmem1)
    have hmem : (-(5 * Real.pi / 6) + (m : ℝ) * (2 * Real.pi),
        -(Real.pi / 6) + (m' : ℝ) * (2 * Real.pi)) ∈ Q.arcSelfMeet 0 c d :=
      ⟨hm, hm', ne_of_not_sameParam hns rfl m m', by
        rw [(Q.periodic 0).int_mul m _, (Q.periodic 0).int_mul m' _, heq]⟩
    rw [hs] at hmem
    exact hmem
  exact hone.elim (fun h => close a b h hs1) fun h => close a' b' h hs2

/-! ### The named sets on examples -/

/-- The round circle with a kink, of either sign: one move of the full set, and of neither the
framed nor the regular set. -/
theorem kink_named_moves (m₁ m₂ : Bool) :
    fullMoveSet 1 markedRound (markedKink m₁ m₂) ∧
      ¬ framedMoveSet 1 markedRound (markedKink m₁ m₂) ∧
      ¬ regularMoveSet 1 markedRound (markedKink m₁ m₂) ∧
      markedRound.MoveEquiv fullMoveSet (Equiv.refl _) (markedKink m₁ m₂) := by
  have hk : markedRound.IsMove1 (markedKink m₁ m₂) :=
    Or.inl ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink m₁ m₂⟩
  have hno : ¬ framedMoveSet 1 markedRound (markedKink m₁ m₂) := by
    intro h
    rcases exists_vertices_of_framed_move h with ⟨i, j, s, t, hv, hne⟩ |
      ⟨i, j, s, t, k, l, u, v, h1, n1, h2, n2, hne⟩
    · exact hne (markedRound_sameParam hv)
    · exact hne ((markedKink_vertex m₁ m₂ h1 n1).trans (markedKink_vertex m₁ m₂ h2 n2).symm)
  exact ⟨Or.inl hk, hno, fun h => hno (Or.inr h), MoveEquiv.of_named.2.1 (Or.inl hk)⟩

/-- The round circle with two opposite kinks: one move of the framed set, and of neither the
regular nor the full set. -/
theorem two_kinks_named_moves (r : Bool) :
    framedMoveSet 1 (ofPlane (Witness.kinkDiagram false false r r))
        (ofPlane (Witness.kinkDiagram true true r r)) ∧
      ¬ regularMoveSet 1 (ofPlane (Witness.kinkDiagram false false r r))
        (ofPlane (Witness.kinkDiagram true true r r)) ∧
      ¬ fullMoveSet 1 (ofPlane (Witness.kinkDiagram false false r r))
        (ofPlane (Witness.kinkDiagram true true r r)) ∧
      (ofPlane (Witness.kinkDiagram false false r r)).MoveEquiv framedMoveSet (Equiv.refl _)
        (ofPlane (Witness.kinkDiagram true true r r)) := by
  have hk : (ofPlane (Witness.kinkDiagram false false r r)).IsFramedMove1
      (ofPlane (Witness.kinkDiagram true true r r)) :=
    Or.inl ⟨_, _, _, _, _, _, _, _,
      addsTwoKinks_ofPlane (PlaneDiagram.addsTwoCurls_kinkDiagram r) (by norm_num)⟩
  have hno : ¬ regularMoveSet 1 (ofPlane (Witness.kinkDiagram false false r r))
      (ofPlane (Witness.kinkDiagram true true r r)) := by
    rintro (h | ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, -, hT, -⟩)
    · exact not_isMove2_two_kinks r h
    · obtain ⟨hv, hne⟩ := hT.vertex
      have hr : ∀ (c : Fin 1) u, ofPlane (Witness.kinkDiagram false false r r) c u =
          markedRound 0 u := fun c u => by
        rw [markedRound_apply]
        exact Witness.kinkDiagram_false_false_apply r r c u
      obtain ⟨-, hk'⟩ := markedRound_sameParam ((hr i x.1).symm.trans (hv.trans (hr j x.2)))
      exact hne ⟨Subsingleton.elim _ _, hk'⟩
  exact ⟨Or.inl hk, hno, fun h => h.elim hk.not_isMove1 hno,
    MoveEquiv.of_named.2.2 (Or.inl hk)⟩

/-- A finger pushed over a circle: one move of each of the three sets, and neither a first, a
framed first, nor a third move. -/
theorem finger_named_moves :
    let D := ofPlane (Witness.bigonDiagram false true true)
    let D' := ofPlane (Witness.bigonDiagram true true true)
    regularMoveSet 2 D D' ∧ fullMoveSet 2 D D' ∧ framedMoveSet 2 D D' ∧
      ¬ D.IsMove1 D' ∧ ¬ D.IsFramedMove1 D' ∧ ¬ D.IsMove3 D' ∧
      D.MoveEquiv regularMoveSet (Equiv.refl _) D' := by
  intro D D'
  have hk := addsBigon_ofPlane (PlaneDiagram.addsBigon_bigonDiagram true true)
  have hm : D.IsMove2 D' := Or.inl ⟨_, _, _, _, _, _, _, _, _, hk⟩
  have hnov : ∀ i j s t, D i s = D j t → SameParam i j s t := fun i j s t h => by
    by_contra hne
    have hmem : D i s ∈ (Witness.bigonDiagram false true true).crossings :=
      ⟨i, j, s, t, rfl, h.symm, hne⟩
    rw [Witness.crossings_bigonDiagram_false] at hmem
    exact hmem
  obtain ⟨h1, hF⟩ := not_isMove1_and_not_isFramedMove1_of_meet (D := D) (D' := D')
    (by decide : (1 : Fin 2) ≠ 0) hk.vertices.1 hnov
  refine ⟨Or.inl hm, Or.inr (Or.inl hm), Or.inr (Or.inl hm), h1, hF, ?_,
    MoveEquiv.of_named.1 (Or.inl hm)⟩
  rintro ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, -, hT, -⟩
  exact hT.vertex.2 (hnov _ _ _ _ hT.vertex.1)

/-- A strand moved across a crossing: one move of each of the three sets, and none of the other
three kinds of move. -/
theorem strand_named_moves :
    let D := ofPlane (Witness.triDiagram false (Equiv.refl _))
    let D' := ofPlane (Witness.triDiagram true (Equiv.refl _))
    regularMoveSet 3 D D' ∧ fullMoveSet 3 D D' ∧ framedMoveSet 3 D D' ∧
      ¬ D.IsMove1 D' ∧ ¬ D.IsFramedMove1 D' ∧ ¬ D.IsMove2 D' ∧
      D.MoveEquiv regularMoveSet (Equiv.refl _) D' := by
  intro D D'
  have hm : D.IsMove3 D' := isMove3_ofPlane PlaneDiagram.isOmega3_triDiagram
  obtain ⟨h1, hF, h2⟩ := hm.not_other_move
  exact ⟨Or.inr hm, Or.inr (Or.inr hm), Or.inr (Or.inr hm), h1, hF, h2,
    MoveEquiv.of_named.1 (Or.inr hm)⟩

end MarkedDiagram

end Diagram
