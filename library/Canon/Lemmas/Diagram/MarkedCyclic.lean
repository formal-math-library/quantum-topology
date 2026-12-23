/-
Cyclically stacked plane diagrams admit no third move of marked diagrams.
-/
import Canon.Lemmas.Diagram.MarkedBridge
import Canon.Lemmas.Diagram.MarkedMoveFrame
import Canon.Lemmas.Diagram.WitnessTriangle

/-!
# Cyclically stacked diagrams and the third move

A third move of marked diagrams asks for a triangle of three layered arcs: a top arc which passes
over the other two, and a middle arc which passes over the bottom one.  A plane diagram with
three components is stacked cyclically when at every crossing the curve `i` passes over exactly
if the other curve is the curve `i + 1`: the first curve over the second, the second over the
third and the third over the first.  Such a diagram has no layered triangle, so its marked
diagram admits no third move at all.

* `Diagram.Witness.cycDiagram`: the two circles and the strand of
  `Diagram.Witness.triDiagram`, stacked cyclically.
* `Diagram.MarkedDiagram.OverIn.not_sameParam`: a branch does not pass over itself.
* `Diagram.MarkedDiagram.not_isMove3_ofPlane_of_cyclic`: the marked diagram of a cyclically
  stacked plane diagram is not related to any marked diagram by a third move.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace Witness

/-! ### Two circles and a strand, stacked cyclically -/

/-- Heights for the cyclic stacking of the three curves: at the common points of the first two
curves the first is higher, at the common points of the last two the second is higher, and at
the common points of the third and the first the third is higher. -/
def cycHeight (e : Bool) (i : Fin 3) (s : ℝ) : ℝ :=
  open Classical in
  if i = 0 then (if triA s ∈ Set.range triB then 2 else 0)
  else if i = 1 then (if triB s ∈ Set.range triA then 1 else 3)
  else (if triC e s ∈ Set.range triA then 1 else 2)

/-- The heights are periodic. -/
theorem periodic_cycHeight (e : Bool) (i : Fin 3) :
    Function.Periodic (cycHeight e i) (2 * Real.pi) := by
  intro s
  have hA : triA (s + 2 * Real.pi) = triA s := periodic_triCurve e 0 s
  have hB : triB (s + 2 * Real.pi) = triB s := periodic_triCurve e 1 s
  have hC : triC e (s + 2 * Real.pi) = triC e s := periodic_triCurve e 2 s
  unfold cycHeight
  rw [hA, hB, hC]

/-- At a common point of the curve `i` and the curve `i + 1` the curve `i` is higher. -/
theorem cycHeight_lt (e : Bool) {i : Fin 3} {s t : ℝ}
    (h : triCurve e i s = triCurve e (i + 1) t) : cycHeight e (i + 1) t < cycHeight e i s := by
  fin_cases i
  · have h' : triA s = triB t := h
    have e0 : cycHeight e 0 s = 2 := by
      unfold cycHeight
      rw [if_pos rfl, if_pos ⟨t, h'.symm⟩]
    have e1 : cycHeight e 1 t = 1 := by
      unfold cycHeight
      rw [if_neg (by decide), if_pos rfl, if_pos ⟨s, h'⟩]
    show cycHeight e 1 t < cycHeight e 0 s
    rw [e0, e1]
    norm_num
  · have h' : triB s = triC e t := h
    have e1 : cycHeight e 1 s = 3 := by
      unfold cycHeight
      rw [if_neg (by decide), if_pos rfl, if_neg]
      rintro ⟨s', hs'⟩
      exact triCurve_no_common e s' s t hs' h'
    have e2 : cycHeight e 2 t = 2 := by
      unfold cycHeight
      rw [if_neg (by decide), if_neg (by decide), if_neg]
      rintro ⟨s', hs'⟩
      exact triCurve_no_common e s' s t (hs'.trans h'.symm) h'
    show cycHeight e 2 t < cycHeight e 1 s
    rw [e1, e2]
    norm_num
  · have h' : triC e s = triA t := h
    have e2 : cycHeight e 2 s = 1 := by
      unfold cycHeight
      rw [if_neg (by decide), if_neg (by decide), if_pos ⟨t, h'.symm⟩]
    have e0 : cycHeight e 0 t = 0 := by
      unfold cycHeight
      rw [if_pos rfl, if_neg]
      rintro ⟨t', ht'⟩
      exact triCurve_no_common e t t' s ht'.symm (ht'.trans h'.symm)
    show cycHeight e 0 t < cycHeight e 2 s
    rw [e0, e2]
    norm_num

/-- Two different curves are the curves `i` and `i + 1` in one of the two orders. -/
theorem eq_add_one_or_of_ne {i j : Fin 3} (h : i ≠ j) : j = i + 1 ∨ i = j + 1 := by
  revert i j
  decide

/-- At a common point of two curves, the heights are different. -/
theorem cycHeight_ne (e : Bool) (i j : Fin 3) (s t : ℝ)
    (h : triCurve e i s = triCurve e j t) (hne : ¬ SameParam i j s t) :
    cycHeight e i s ≠ cycHeight e j t := by
  rcases eq_add_one_or_of_ne (triCurve_ne_of_crossing h hne) with rfl | rfl
  · exact (cycHeight_lt e h).ne'
  · exact (cycHeight_lt e h.symm).ne

/-- The three-component diagram made of the two circles and the strand of
`Diagram.Witness.triDiagram`, stacked cyclically: the first circle passes over the second, the
second circle over the strand and the strand over the first circle. -/
def cycDiagram (e : Bool) : PlaneDiagram 3 :=
  ofHeight (triCurve e) (cycHeight e) (contDiff_triCurve e) (periodic_triCurve e)
    (deriv_triCurve_ne_zero e) (triCurve_transversal e) (triCurve_no_triple e)
    (periodic_cycHeight e) (cycHeight_ne e)

/-- **The stacking is cyclic**: at every crossing of the diagram the curve `i` passes over
exactly if the other curve is the curve `i + 1`. -/
theorem cycDiagram_isOver_iff (e : Bool) {i j : Fin 3} {s t : ℝ}
    (h : cycDiagram e i s = cycDiagram e j t) (hne : ¬ SameParam i j s t) :
    (cycDiagram e).IsOver i s ↔ j = i + 1 := by
  have h' : triCurve e i s = triCurve e j t := h
  unfold cycDiagram
  rw [ofHeight_isOver_iff_lt _ _ _ _ _ _ _ _ _ h' hne]
  constructor
  · intro hlt
    rcases eq_add_one_or_of_ne (triCurve_ne_of_crossing h' hne) with h1 | h1
    · exact h1
    · subst h1
      exact absurd (cycHeight_lt e h'.symm) (not_lt.2 hlt.le)
  · rintro rfl
    exact cycHeight_lt e h'

end Witness

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-! ### Layered triangles -/

/-- A branch does not pass over itself: if, read in a chart, the branch at `(i, s)` passes over
the branch at `(j, t)`, then these are two different points of the circles. -/
theorem OverIn.not_sameParam {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {s t : ℝ}
    (h : D.OverIn e i s j t) : ¬ SameParam i j s t :=
  not_sameParam_of_planeDet_pos h

/-- **No third move on a cyclically stacked diagram.**  Let `P` be a plane diagram with three
components in which, at every crossing, the curve `i` passes over exactly if the other curve is
the curve `i + 1`.  Then the marked diagram of `P` is not related to any marked diagram by a
third move: the move needs a top arc which passes over the other two. -/
theorem not_isMove3_ofPlane_of_cyclic {P : PlaneDiagram 3}
    (hP : ∀ (i j : Fin 3) (s t : ℝ), P i s = P j t → ¬ SameParam i j s t →
      (P.IsOver i s ↔ j = i + 1))
    (Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3) :
    ¬ (ofPlane P).IsMove3 Y := by
  rintro ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, -, hT, -⟩
  obtain ⟨hdisc, -, -, -, hx, hy, hz, ox, oy, oz⟩ := hT
  obtain ⟨x1, -, ex⟩ : x ∈ (ofPlane P).arcMeet i a b j a' b' := hx ▸ Set.mem_singleton x
  obtain ⟨y1, -, ey⟩ : y ∈ (ofPlane P).arcMeet i a b k a'' b'' := hy ▸ Set.mem_singleton y
  obtain ⟨z1, -, ez⟩ : z ∈ (ofPlane P).arcMeet j a' b' k a'' b'' := hz ▸ Set.mem_singleton z
  have dx : P i x.1 ∈ disc e :=
    (hdisc i x.1).2 (Or.inl ⟨rfl, 0, by simpa using x1⟩)
  have dy : P i y.1 ∈ disc e :=
    (hdisc i y.1).2 (Or.inl ⟨rfl, 0, by simpa using y1⟩)
  have dz : P j z.1 ∈ disc e :=
    (hdisc j z.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using z1⟩))
  have nx := ox.not_sameParam
  have ny := oy.not_sameParam
  have nz := oz.not_sameParam
  have nx' : ¬ SameParam j i x.2 x.1 := fun hs => nx hs.symm
  have ny' : ¬ SameParam k i y.2 y.1 := fun hs => ny hs.symm
  have nz' : ¬ SameParam k j z.2 z.1 := fun hs => nz hs.symm
  have key : ∀ p q r : Fin 3, q = p + 1 → r = p + 1 → r = q + 1 → False := by decide
  rcases he.overIn_ofPlane_iff_isOver with hO | hO
  · exact key i j k ((hP i j x.1 x.2 ex nx).1 ((hO 3 P i j x.1 x.2 ex nx dx).1 ox))
      ((hP i k y.1 y.2 ey ny).1 ((hO 3 P i k y.1 y.2 ey ny dy).1 oy))
      ((hP j k z.1 z.2 ez nz).1 ((hO 3 P j k z.1 z.2 ez nz dz).1 oz))
  · exact key k j i ((hP k j z.2 z.1 ez.symm nz').1 ((hO 3 P j k z.1 z.2 ez nz dz).1 oz))
      ((hP k i y.2 y.1 ey.symm ny').1 ((hO 3 P i k y.1 y.2 ey ny dy).1 oy))
      ((hP j i x.2 x.1 ex.symm nx').1 ((hO 3 P i j x.1 x.2 ex nx dx).1 ox))

end MarkedDiagram

end Diagram
