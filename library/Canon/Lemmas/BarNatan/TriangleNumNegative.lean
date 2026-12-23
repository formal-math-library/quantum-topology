/-
The two sides of the third Reidemeister move have the same numbers of negative crossings.
-/
import Canon.BarNatan.OrientedTangle

/-!
# The signs of the crossings of the third Reidemeister move

However the three strands around a triangle are directed, the directions at the three crossings
are forced by the directions at the ends `0`, `1` and `2`, in the same way before and after the
move.  So corresponding crossings have the same sign.

## Main results

* `BarNatan.triangle_start`, `BarNatan.triangle'_start`: the directions at the crossings;
* `BarNatan.OrientedTangleDiagram.numNegative_triangle_eq`: as many negative crossings.
-/

namespace BarNatan

open TangleDiagram

/-- Two oriented tangle diagrams whose crossings correspond with the same signs have the same
number of negative crossings. -/
theorem OrientedTangleDiagram.numNegative_eq_of_sign_eq {s : List Bool}
    (T T' : OrientedTangleDiagram s) (e : Fin T.numCrossings ≃ Fin T'.numCrossings)
    (h : ∀ c, T.sign c = T'.sign (e c)) : T.numNegative = T'.numNegative := by
  unfold OrientedTangleDiagram.numNegative
  refine Finset.card_equiv e fun c => ?_
  rw [Finset.mem_filter, Finset.mem_filter, h c]
  exact and_congr_left fun _ => by simp

/-- The arcs of the diagram of three strands around a triangle, read from the darts at which the
three crossings are entered. -/
theorem triangle_pair_darts (h : Equiv.Perm (Fin 3)) :
    (triangle h).arcs.pair (Sum.inl 0) = Sum.inr ⟨(1 : Fin 3), 0⟩ ∧
    (triangle h).arcs.pair (Sum.inl 1) = Sum.inr ⟨(2 : Fin 3), 0⟩ ∧
    (triangle h).arcs.pair (Sum.inl 2) = Sum.inr ⟨(2 : Fin 3), 1⟩ ∧
    (triangle h).arcs.pair (Sum.inr ⟨(1 : Fin 3), 2⟩) = Sum.inr ⟨(0 : Fin 3), 0⟩ ∧
    (triangle h).arcs.pair (Sum.inr ⟨(2 : Fin 3), 2⟩) = Sum.inr ⟨(0 : Fin 3), 1⟩ ∧
    (triangle h).arcs.pair (Sum.inr ⟨(2 : Fin 3), 3⟩) = Sum.inr ⟨(1 : Fin 3), 1⟩ := by
  have h1 : (triangle 1).arcs.pair (Sum.inl 0) = Sum.inr ⟨(1 : Fin 3), 0⟩ ∧
      (triangle 1).arcs.pair (Sum.inl 1) = Sum.inr ⟨(2 : Fin 3), 0⟩ ∧
      (triangle 1).arcs.pair (Sum.inl 2) = Sum.inr ⟨(2 : Fin 3), 1⟩ ∧
      (triangle 1).arcs.pair (Sum.inr ⟨(1 : Fin 3), 2⟩) = Sum.inr ⟨(0 : Fin 3), 0⟩ ∧
      (triangle 1).arcs.pair (Sum.inr ⟨(2 : Fin 3), 2⟩) = Sum.inr ⟨(0 : Fin 3), 1⟩ ∧
      (triangle 1).arcs.pair (Sum.inr ⟨(2 : Fin 3), 3⟩) = Sum.inr ⟨(1 : Fin 3), 1⟩ := by
    decide +kernel
  exact h1

/-- The arcs of the diagram of three strands around a triangle after the third move, read from
the darts at which the three crossings are entered. -/
theorem triangle'_pair_darts (h : Equiv.Perm (Fin 3)) :
    (triangle' h).arcs.pair (Sum.inl 0) = Sum.inr ⟨(0 : Fin 3), 0⟩ ∧
    (triangle' h).arcs.pair (Sum.inl 1) = Sum.inr ⟨(0 : Fin 3), 1⟩ ∧
    (triangle' h).arcs.pair (Sum.inl 2) = Sum.inr ⟨(1 : Fin 3), 1⟩ ∧
    (triangle' h).arcs.pair (Sum.inr ⟨(0 : Fin 3), 2⟩) = Sum.inr ⟨(1 : Fin 3), 0⟩ ∧
    (triangle' h).arcs.pair (Sum.inr ⟨(0 : Fin 3), 3⟩) = Sum.inr ⟨(2 : Fin 3), 0⟩ ∧
    (triangle' h).arcs.pair (Sum.inr ⟨(1 : Fin 3), 3⟩) = Sum.inr ⟨(2 : Fin 3), 1⟩ := by
  have h1 : (triangle' 1).arcs.pair (Sum.inl 0) = Sum.inr ⟨(0 : Fin 3), 0⟩ ∧
      (triangle' 1).arcs.pair (Sum.inl 1) = Sum.inr ⟨(0 : Fin 3), 1⟩ ∧
      (triangle' 1).arcs.pair (Sum.inl 2) = Sum.inr ⟨(1 : Fin 3), 1⟩ ∧
      (triangle' 1).arcs.pair (Sum.inr ⟨(0 : Fin 3), 2⟩) = Sum.inr ⟨(1 : Fin 3), 0⟩ ∧
      (triangle' 1).arcs.pair (Sum.inr ⟨(0 : Fin 3), 3⟩) = Sum.inr ⟨(2 : Fin 3), 0⟩ ∧
      (triangle' 1).arcs.pair (Sum.inr ⟨(1 : Fin 3), 3⟩) = Sum.inr ⟨(2 : Fin 3), 1⟩ := by
    decide +kernel
  exact h1

/-- The directions of the strands at the darts `0` and `1` of the three crossings of the
diagram of three strands around a triangle, in terms of the directions at the ends `0`, `1`
and `2`. -/
theorem triangle_start (h : Equiv.Perm (Fin 3)) (st : ArcEnd (Fin 3) (fun _ => 4) 6 → Bool)
    {s₀ s₁ s₂ : Bool} (h1 : ∀ x, st ((triangle h).arcs.pair x) = !st x)
    (h2 : ∀ (c : Fin 3) (p : Fin 4), st (Sum.inr ⟨c, p + 2⟩) = !st (Sum.inr ⟨c, p⟩))
    (e0 : st (Sum.inl 0) = s₀) (e1 : st (Sum.inl 1) = s₁) (e2 : st (Sum.inl 2) = s₂) :
    (st (Sum.inr ⟨0, 0⟩) = !s₀ ∧ st (Sum.inr ⟨0, 1⟩) = !s₁) ∧
      (st (Sum.inr ⟨1, 0⟩) = !s₀ ∧ st (Sum.inr ⟨1, 1⟩) = !s₂) ∧
      (st (Sum.inr ⟨2, 0⟩) = !s₁ ∧ st (Sum.inr ⟨2, 1⟩) = !s₂) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := triangle_pair_darts h
  have aux : ∀ x y, (triangle h).arcs.pair x = y → ∀ b, st x = b → st y = !b := by
    intro x y hxy b hb
    rw [← hxy, h1, hb]
  have c10 : st (Sum.inr ⟨1, 0⟩) = !s₀ := aux _ _ p0 _ e0
  have c20 : st (Sum.inr ⟨2, 0⟩) = !s₁ := aux _ _ p1 _ e1
  have c21 : st (Sum.inr ⟨2, 1⟩) = !s₂ := aux _ _ p2 _ e2
  have c12 : st (Sum.inr ⟨1, 2⟩) = s₀ := by
    have h' : st (Sum.inr ⟨1, 2⟩) = !st (Sum.inr ⟨1, 0⟩) := h2 1 0
    rw [h', c10, Bool.not_not]
  have c22 : st (Sum.inr ⟨2, 2⟩) = s₁ := by
    have h' : st (Sum.inr ⟨2, 2⟩) = !st (Sum.inr ⟨2, 0⟩) := h2 2 0
    rw [h', c20, Bool.not_not]
  have c23 : st (Sum.inr ⟨2, 3⟩) = s₂ := by
    have h' : st (Sum.inr ⟨2, 3⟩) = !st (Sum.inr ⟨2, 1⟩) := h2 2 1
    rw [h', c21, Bool.not_not]
  have c00 : st (Sum.inr ⟨0, 0⟩) = !s₀ := aux _ _ p3 _ c12
  have c01 : st (Sum.inr ⟨0, 1⟩) = !s₁ := aux _ _ p4 _ c22
  have c11 : st (Sum.inr ⟨1, 1⟩) = !s₂ := aux _ _ p5 _ c23
  exact ⟨⟨c00, c01⟩, ⟨c10, c11⟩, ⟨c20, c21⟩⟩

/-- The directions of the strands at the darts `0` and `1` of the three crossings of the
diagram of three strands around a triangle after the third move, in terms of the directions at
the ends `0`, `1` and `2`. -/
theorem triangle'_start (h : Equiv.Perm (Fin 3)) (st : ArcEnd (Fin 3) (fun _ => 4) 6 → Bool)
    {s₀ s₁ s₂ : Bool} (h1 : ∀ x, st ((triangle' h).arcs.pair x) = !st x)
    (h2 : ∀ (c : Fin 3) (p : Fin 4), st (Sum.inr ⟨c, p + 2⟩) = !st (Sum.inr ⟨c, p⟩))
    (e0 : st (Sum.inl 0) = s₀) (e1 : st (Sum.inl 1) = s₁) (e2 : st (Sum.inl 2) = s₂) :
    (st (Sum.inr ⟨0, 0⟩) = !s₀ ∧ st (Sum.inr ⟨0, 1⟩) = !s₁) ∧
      (st (Sum.inr ⟨1, 0⟩) = !s₀ ∧ st (Sum.inr ⟨1, 1⟩) = !s₂) ∧
      (st (Sum.inr ⟨2, 0⟩) = !s₁ ∧ st (Sum.inr ⟨2, 1⟩) = !s₂) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := triangle'_pair_darts h
  have aux : ∀ x y, (triangle' h).arcs.pair x = y → ∀ b, st x = b → st y = !b := by
    intro x y hxy b hb
    rw [← hxy, h1, hb]
  have c00 : st (Sum.inr ⟨0, 0⟩) = !s₀ := aux _ _ p0 _ e0
  have c01 : st (Sum.inr ⟨0, 1⟩) = !s₁ := aux _ _ p1 _ e1
  have c11 : st (Sum.inr ⟨1, 1⟩) = !s₂ := aux _ _ p2 _ e2
  have c02 : st (Sum.inr ⟨0, 2⟩) = s₀ := by
    have h' : st (Sum.inr ⟨0, 2⟩) = !st (Sum.inr ⟨0, 0⟩) := h2 0 0
    rw [h', c00, Bool.not_not]
  have c03 : st (Sum.inr ⟨0, 3⟩) = s₁ := by
    have h' : st (Sum.inr ⟨0, 3⟩) = !st (Sum.inr ⟨0, 1⟩) := h2 0 1
    rw [h', c01, Bool.not_not]
  have c13 : st (Sum.inr ⟨1, 3⟩) = s₂ := by
    have h' : st (Sum.inr ⟨1, 3⟩) = !st (Sum.inr ⟨1, 1⟩) := h2 1 1
    rw [h', c11, Bool.not_not]
  have c10 : st (Sum.inr ⟨1, 0⟩) = !s₀ := aux _ _ p3 _ c02
  have c20 : st (Sum.inr ⟨2, 0⟩) = !s₁ := aux _ _ p4 _ c03
  have c21 : st (Sum.inr ⟨2, 1⟩) = !s₂ := aux _ _ p5 _ c13
  exact ⟨⟨c00, c01⟩, ⟨c10, c11⟩, ⟨c20, c21⟩⟩

/-- **The third Reidemeister move keeps the signs of the crossings**: however the three strands
are directed, the diagram of three strands around a triangle and the diagram obtained from it by
the third move, with the same directions at their ends, have the same number of negative
crossings. -/
theorem OrientedTangleDiagram.numNegative_triangle_eq {a b c d e f : Bool}
    (h : Equiv.Perm (Fin 3)) (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
    (hL : L.toTangleDiagram = TangleDiagram.triangle h)
    (hL' : L'.toTangleDiagram = TangleDiagram.triangle' h) :
    L.numNegative = L'.numNegative := by
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  obtain ⟨T', st', h1', h2', h3', lf', hlf'⟩ := L'
  subst hL hL'
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨c0, c1⟩⟩ := triangle_start h st h1 h2 (h3 0) (h3 1) (h3 2)
  obtain ⟨⟨a0', a1'⟩, ⟨b0', b1'⟩, ⟨c0', c1'⟩⟩ :=
    triangle'_start h st' h1' h2' (h3' 0) (h3' 1) (h3' 2)
  have key : ∀ x : Fin 3, (st (Sum.inr ⟨x, 0⟩) == st (Sum.inr ⟨x, 1⟩)) =
      (st' (Sum.inr ⟨x, 0⟩) == st' (Sum.inr ⟨x, 1⟩)) := by
    intro x
    match x with
    | 0 => exact (congrArg₂ (· == ·) a0 a1).trans (congrArg₂ (· == ·) a0' a1').symm
    | 1 => exact (congrArg₂ (· == ·) b0 b1).trans (congrArg₂ (· == ·) b0' b1').symm
    | 2 => exact (congrArg₂ (· == ·) c0 c1).trans (congrArg₂ (· == ·) c0' c1').symm
  have hs : ∀ x : Fin 3,
      OrientedTangleDiagram.sign
        (⟨TangleDiagram.triangle h, st, h1, h2, h3, lf, hlf⟩ :
          OrientedTangleDiagram [a, b, c, d, e, f]) x =
      OrientedTangleDiagram.sign
        (⟨TangleDiagram.triangle' h, st', h1', h2', h3', lf', hlf'⟩ :
          OrientedTangleDiagram [a, b, c, d, e, f]) x := by
    intro x
    change (if (st (Sum.inr ⟨x, 0⟩) == st (Sum.inr ⟨x, 1⟩)) != (TangleDiagram.triangle h).oddOver x
      then (1 : ℤ) else -1) =
      (if (st' (Sum.inr ⟨x, 0⟩) == st' (Sum.inr ⟨x, 1⟩)) != (TangleDiagram.triangle' h).oddOver x
        then (1 : ℤ) else -1)
    rw [key x]
    rfl
  exact OrientedTangleDiagram.numNegative_eq_of_sign_eq _ _ (Equiv.refl (Fin 3)) hs

end BarNatan
