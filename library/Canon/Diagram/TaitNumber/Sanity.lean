/-
Tests for the Tait number of a knot diagram on a surface.
-/
import Canon.Diagram.TaitNumber
import Canon.Diagram.Marked.Sanity

/-!
# Tests for the Tait number of a knot diagram

* The link with `Diagram.MarkedDiagram.tait`, and the Tait number as a finite sum of signs over
  the crossings on a Hausdorff surface.
* Values: `0` for a diagram without crossings, such as the round circle; `1` or `-1` for the
  figure-eight curve, according to the marked corner at its crossing, and both values occur.
* The Tait number does not depend on the direction of the knot, nor on which of two opposite
  corners is marked at a crossing.
* The sign against the frame `(t_o, t_u, n)` of the source, for a knot diagram in the plane with
  `n` pointing at the reader: the strand passing over is read off from the marked corner, and the
  Tait number is the writhe `Diagram.PlaneDiagram.writhe` of the resulting plane diagram, in
  which a crossing counts `1` when `det (t_o, t_u) > 0`.  On the figure-eight the writhe is
  computed from the velocities `(1, 2)` and `(-1, 2)` of the two strands.
-/

namespace Diagram

namespace MarkedDiagram

namespace TaitNumberSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The Tait number of a knot diagram is the Tait number of its only component. -/
theorem taitNumber_eq_tait (D : MarkedDiagram J F 1) : D.taitNumber = D.tait 0 :=
  rfl

/-- On a Hausdorff surface the Tait number is a finite sum: the sum of the signs of the finitely
many crossings of the diagram. -/
theorem taitNumber_eq_sum [T2Space F] (D : MarkedDiagram J F 1) :
    D.taitNumber = ∑ x ∈ (finite_support_selfSign D 0).toFinset, D.selfSign 0 x :=
  tait_eq_sum D 0

/-- A knot diagram without crossings has Tait number zero. -/
theorem taitNumber_eq_zero (D : MarkedDiagram J F 1)
    (h : ∀ s t, D 0 s = D 0 t → SameParam (0 : Fin 1) 0 s t) : D.taitNumber = 0 :=
  tait_eq_zero D 0 h

/-- A knot diagram whose curve is the round circle has Tait number zero. -/
theorem taitNumber_of_circle
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = circleCurve) : D.taitNumber = 0 :=
  tait_of_circle D hD

open Classical in
/-- A knot diagram on the figure-eight curve, whose only crossing is passed at the parameters `0`
and `π`, has Tait number `1` if its marked corner lies between the two half-branches ahead of the
crossing or between the two behind it, and `-1` if it lies between one ahead and one behind. -/
theorem taitNumber_of_eight
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (hD : D 0 = eightCurve) :
    D.taitNumber = if (D.IsAhead 0 0 ↔ D.IsAhead 0 Real.pi) then 1 else -1 :=
  tait_of_eight D hD

/-- The four markings of the figure-eight: two have Tait number `1` and two have `-1`. -/
theorem taitNumber_eight_values :
    (eight true true).taitNumber = 1 ∧ (eight false false).taitNumber = 1 ∧
      (eight true false).taitNumber = -1 ∧ (eight false true).taitNumber = -1 :=
  tait_eight_values

/-- The Tait number is not the number of crossings, and it is not determined by the curve: two
markings of the figure-eight curve have different Tait numbers. -/
theorem taitNumber_eight_ne : (eight true true).taitNumber ≠ (eight true false).taitNumber := by
  rw [taitNumber_eight_values.1, taitNumber_eight_values.2.2.1]
  decide

/-- The Tait number does not depend on the direction of the knot. Let `D'` be `D` run through
backwards with the same corners marked: along the reversed curve the half-branch ahead of a
crossing is the one that was behind it, so the marks at the parameters of crossings are negated.
Then `D'` and `D` have the same Tait number. -/
theorem taitNumber_eq_of_reversed (D D' : MarkedDiagram J F 1)
    (hcurve : ∀ t, D' 0 t = D 0 (-t))
    (hmark : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      (D'.IsAhead 0 (-s) ↔ ¬ D.IsAhead 0 s)) :
    D'.taitNumber = D.taitNumber :=
  tait_eq_of_reversed D D' 0 hcurve hmark

/-- The Tait number does not depend on which of two opposite corners is marked. Let `D'` have
the curve of `D`, and let its marks at the two parameters of each crossing be both the marks of
`D` or both the other ones. Then `D'` and `D` have the same Tait number. -/
theorem taitNumber_eq_of_opposite (D D' : MarkedDiagram J F 1) (hcurve : ∀ i t, D' i t = D i t)
    (hmark : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ((D'.IsAhead i s ↔ D.IsAhead i s) ↔ (D'.IsAhead j t ↔ D.IsAhead j t))) :
    D'.taitNumber = D.taitNumber :=
  tait_eq_of_opposite D D' hcurve hmark 0

/-! ### The sign against the frame `(t_o, t_u, n)` -/

/-- **The Tait number is the writhe for the right-hand rule.**  Take a knot diagram `D` in the
plane, seen from the tip of the fibre vector `n`, so that a frame `(t_o, t_u, n)` is positive
exactly when `det (t_o, t_u) > 0`.  At a crossing passed at the parameters `s` and `t` the marked
corner lies between the half-branches `u = ± D'(s)` and `v = ± D'(t)`, the sign being `+` for a
half-branch ahead of the crossing; the strand through `s` passes over when `det (u, v) > 0`, that
is when `u` turns counterclockwise through the marked corner onto `v`.  Let `P` be the plane
diagram on the curve of `D` with these over-strands.  Then the Tait number of `D` is the writhe
of `P`: the number of crossings with `det (t_o, t_u) > 0` minus the number of those with
`det (t_o, t_u) < 0`, for the velocities `t_o` of the over-strand and `t_u` of the under-strand.
The right-hand side does not mention the marks. -/
theorem taitNumber_eq_writhe
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
    (P : PlaneDiagram 1) (hP : ∀ t, P 0 t = D 0 t)
    (hover : ∀ s t, D 0 s = D 0 t → ¬ SameParam (0 : Fin 1) 0 s t →
      (P.IsOver 0 s ↔ 0 < planeDet (D.aheadSign 0 s • deriv (D 0) s)
        (D.aheadSign 0 t • deriv (D 0) t))) :
    D.taitNumber = P.writhe :=
  tait_eq_writhe D P hP hover

/-- The four markings of the figure-eight against the right-hand rule.  The plane diagram
`eightPlane a b` has the over-strand which the marked corner of `eight a b` stands for, and the
Tait number of `eight a b` is its writhe. -/
theorem taitNumber_eight_eq_writhe (a b : Bool) :
    (eight a b).taitNumber = (eightPlane a b).writhe :=
  taitNumber_eq_writhe (eight a b) (eightPlane a b) (fun _ => rfl) fun _ _ h hne =>
    isOver_eightPlane_iff a b h hne

/-- A positive curl, from the velocities alone.  In the plane diagram of `eight true true` the
strand through the parameter `0`, with velocity `t_o = (1, 2)`, passes over the strand through
`π`, with velocity `t_u = (-1, 2)`, and `det (t_o, t_u) = 4 > 0`: the frame `(t_o, t_u, n)` is
positive, and the Tait number is `1`. -/
theorem taitNumber_eight_pos :
    (eightPlane true true).IsOver 0 0 ∧
      planeDet (deriv (eightPlane true true 0) 0) (deriv (eightPlane true true 0) Real.pi) = 4 ∧
      (eight true true).taitNumber = 1 :=
  ⟨(writhe_eightPlane_of_eq true).1, (deriv_eightPlane true true).2.2, by
    rw [taitNumber_eight_eq_writhe, (writhe_eightPlane_of_eq true).2.2.2]⟩

/-- A negative curl, from the velocities alone.  In the plane diagram of `eight true false` the
strand through the parameter `π`, with velocity `t_o = (-1, 2)`, passes over the strand through
`0`, with velocity `t_u = (1, 2)`, and `det (t_o, t_u) = -4 < 0`: the frame `(t_o, t_u, n)` is
negative, and the Tait number is `-1`. -/
theorem taitNumber_eight_neg :
    (eightPlane true false).IsOver 0 Real.pi ∧
      planeDet (deriv (eightPlane true false 0) Real.pi) (deriv (eightPlane true false 0) 0) =
        -4 ∧
      (eight true false).taitNumber = -1 := by
  have hne : true ≠ false := by decide
  refine ⟨(writhe_eightPlane_of_ne hne).1, ?_, by
    rw [taitNumber_eight_eq_writhe, (writhe_eightPlane_of_ne hne).2.2.2]⟩
  rw [planeDet_swap, (deriv_eightPlane true false).2.2]

end TaitNumberSanity

end MarkedDiagram

end Diagram
