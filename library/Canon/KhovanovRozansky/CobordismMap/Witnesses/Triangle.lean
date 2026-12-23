import Canon.Lemmas.KhovanovRozansky.KinkDiscUnique

/-!
# A step across a triangle

A trefoil drawn around a triangle, the matching with the triangle inside the disc, and two steps,
one that moves the strands across it and one that does not, for the tests of the maps assigned to
movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

variable (n : ℕ)

/-- The trefoil drawn around a triangle: the darts `0`, `1` of its three crossings are the ends of
the sides of the triangle, the darts `2`, `3` those of the three arcs around it. -/
abbrev trefoilTriangle : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 3 (fun d => (if d.2 = 0 ∨ d.2 = 3 then d.1 + 1 else d.1 - 1, ![1, 0, 3, 2] d.2))
      (by decide) (by decide) (Diagram.PD.overOfOdd (fun _ => true))
      (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide +kernel⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

/-- Its marking with one mark on each side of the triangle and two on each arc around it. -/
def triangleMarking : LinkMarking trefoilTriangle where
  marks d := Sum.elim (fun d => if d.2 = 0 ∨ d.2 = 1 then 1 else 2) (fun _ => 0) d
  marks_edge := by
    rintro (⟨c, i⟩ | p)
    · revert c i; decide +kernel
    · exact isEmptyElim p
  marks_pos x y _ := by
    simp only [Sum.elim_inl]
    split <;> omega
  loopMarks l := l.elim0

/-- The marks on the arcs around the triangle, those on the boundary of the disc. -/
def isOuterMark (x : triangleMarking.MarkVar) : Bool :=
  match triangleMarking.markLocation x with
  | .inl d => d.2 == 2 || d.2 == 3
  | .inr _ => false

/-- The triangle with its three crossings inside a disc, the arcs around it outside, matched with
itself. -/
def triangleMatching : DiscMatching trefoilTriangle trefoilTriangle :=
  ⟨triangleMarking, triangleMarking, PEquiv.ofSet {r | r.isRight = true},
    PEquiv.ofSet {x | isOuterMark x = true}⟩

/-- The step that takes each side of the triangle to the outer end of its strand. -/
def acrossStep : Knot.MovieStep trefoilTriangle trefoilTriangle :=
  (Knot.MoveKind.reidemeister, fun a a' => a' = trefoilTriangle.1.opp (trefoilTriangle.1.edge a),
    fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- The step that leaves every dart where it is. -/
def keepStep : Knot.MovieStep trefoilTriangle trefoilTriangle :=
  (Knot.MoveKind.reidemeister, fun a a' => a' = a,
    fun _ _ => False, fun _ _ => False, fun _ _ => False)

/-- The mark on a side of the triangle. -/
def sideMark (c : Fin 3) : triangleMarking.MarkVar :=
  triangleMarking.arcMark _ ⟨.inl (c, 0), by revert c; decide +kernel⟩ ⟨0, by decide +revert⟩

/-- The two marks on an arc around the triangle. -/
def aroundMark (c : Fin 3) (r : Fin 2) : triangleMarking.MarkVar :=
  triangleMarking.arcMark _ ⟨.inl (c, 3), by revert c; decide +kernel⟩
    ⟨r, by revert c r; decide +kernel⟩

/-- The dart at which the segment of a mark starts, and the number of the mark there. -/
def markCode : triangleMarking.MarkVar → (Fin 3 × ZMod 4) × ℕ
  | .inr (.inl ⟨⟨.inl d, _⟩, r⟩) => (d, r)
  | _ => ((0, 0), 0)

/-- The marks are these nine. -/
theorem triangle_mark_cases : ∀ x : triangleMarking.MarkVar,
    (∃ c, x = sideMark c) ∨ ∃ c r, x = aroundMark c r := by
  rintro (p | ⟨⟨⟨c, j⟩ | p, hd⟩, r⟩ | ⟨l, r⟩)
  · exact isEmptyElim p
  · have hj : j = 0 ∨ j = 3 := by
      revert hd; revert c j; decide +kernel
    rcases hj with rfl | rfl
    · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inl ⟨c, rfl⟩
    · exact .inr ⟨c, r, rfl⟩
  · exact isEmptyElim p
  · exact l.elim0

/-- The pieces outside are the arcs. -/
theorem triangle_positions : ∀ r, triangleMatching.positions r =
    if r.isRight = true then some r else none := fun r => by
  change PEquiv.ofSet {r : triangleMarking.Position | r.isRight = true} r = _
  simp [PEquiv.ofSet]
  rfl

/-- The marks outside and on the boundary are those on the arcs. -/
theorem triangle_marks : ∀ x, triangleMatching.marks x =
    if isOuterMark x = true then some x else none := fun x => by
  change PEquiv.ofSet {x | isOuterMark x = true} x = _
  simp [PEquiv.ofSet]
  rfl

/-- The number of crossings, arcs and marks inside. -/
theorem hasInside_triangleMatching : triangleMatching.HasInside 3 0 3 := by
  have hpos : ∀ r, triangleMatching.positions r = none ↔ ∃ c, r = .inl c := by
    intro r
    rw [triangle_positions]
    rcases r with c | a <;> first | (simp; rfl) | simp
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun c => (hpos _).2 ⟨c, rfl⟩)).trans ?_
    exact Nat.card_fin _
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun x => ?_⟩)
    obtain ⟨c, hc⟩ := (hpos _).1 x.2
    exact Sum.inr_ne_inl hc
  · have hmk : ∀ x, triangleMatching.marks x = none ↔ isOuterMark x = false := by
      intro x
      rw [triangle_marks]
      cases isOuterMark x <;> first | (simp; rfl) | simp
    have hmem : ∀ c, isOuterMark (sideMark c) = false := by decide +kernel
    have hout : ∀ c r, isOuterMark (aroundMark c r) = true := by decide +kernel
    refine (Nat.card_congr (Equiv.subtypeEquivRight hmk)).trans ?_
    refine (Nat.card_congr (Equiv.ofBijective (fun c : Fin 3 => ⟨sideMark c, hmem c⟩)
      ⟨fun c c' h => ?_, fun ⟨x, hx⟩ => ?_⟩)).symm.trans (Nat.card_fin 3)
    · exact congrArg (fun x => (markCode x).1.1) (congrArg Subtype.val h)
    · rcases triangle_mark_cases x with ⟨c, rfl⟩ | ⟨c, r, rfl⟩
      · exact ⟨c, rfl⟩
      · rw [hout] at hx
        exact absurd hx (by decide)

/-- What is inside is a face with three corners. -/
theorem boundsFace_triangleMatching : triangleMatching.BoundsFace 3 := by
  refine ⟨hasInside_triangleMatching, ((0 : Fin 3), 1), by decide +kernel, fun i hi => ?_, ?_⟩
  · interval_cases i <;> exact ⟨by decide +kernel, by decide +kernel⟩
  · intro i hi j hj h
    simp only [Set.mem_Iio] at hi hj
    interval_cases i <;> interval_cases j <;> first | rfl | exact absurd h (by decide +kernel)

/-- Each mark on the boundary is the end of one crossing inside. -/
theorem hasDistinctBoundary_triangleMatching : triangleMatching.HasDistinctBoundary := by
  have key : ∀ (a : Fin 3) (r : Fin 2) (c c' : Fin 3) (i i' : Fin 4),
      ((triangleMarking.ends (.inl c)).map markCode)[(i : ℕ)]? = some (markCode (aroundMark a r)) →
      ((triangleMarking.ends (.inl c')).map markCode)[(i' : ℕ)]? =
        some (markCode (aroundMark a r)) →
      c = c' ∧ i = i' := by
    decide +kernel
  have hmem : ∀ c, isOuterMark (sideMark c) = false := by decide +kernel
  intro x hx r r' hr hr' i i' hi hi'
  have hpos : ∀ r, triangleMatching.positions r = none → ∃ c, r = .inl c := by
    intro r hr
    rw [triangle_positions] at hr
    rcases r with c | a
    · exact ⟨c, rfl⟩
    · simp at hr
  obtain ⟨c, rfl⟩ := hpos r hr
  obtain ⟨c', rfl⟩ := hpos r' hr'
  have h4 : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
  have h4' : i' < 4 := (List.getElem?_eq_some_iff.1 hi').1
  have hx' : isOuterMark x = true := by
    by_contra h
    exact hx ((triangle_marks x).trans (if_neg h))
  rcases triangle_mark_cases x with ⟨a, rfl⟩ | ⟨a, q, rfl⟩
  · rw [hmem] at hx'
    exact absurd hx' (by decide)
  obtain ⟨h1, h2⟩ := key a q c c' ⟨i, h4⟩ ⟨i', h4'⟩
    (List.getElem?_map.trans (congrArg (Option.map markCode) hi))
    (List.getElem?_map.trans (congrArg (Option.map markCode) hi'))
  exact ⟨congrArg Sum.inl h1, congrArg Fin.val h2⟩

end KhovanovRozansky.Test

end
