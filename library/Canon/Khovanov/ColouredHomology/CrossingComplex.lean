/-
The formal complex of a crossing, over shifted smoothings and dotted cobordisms of degree zero.
-/
import Canon.BarNatan.BoundedAboveOperation
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.PlanarComposition
import Canon.Lemmas.BarNatan.GradedCube
import Mathlib.Algebra.Homology.Double

/-!
# The formal complex of a crossing

The bracket of a single crossing has its `0`-smoothing in degree `0`, its `1`-smoothing in degree
`1` shifted up by one, and the saddle between them as differential.

## Main definitions

* `BarNatan.bracketSaddle`: the saddle, of degree `0` between the shifted smoothings.
* `BarNatan.crossingBracket`: the two-term complex.
-/

open CategoryTheory

namespace BarNatan

variable (R : Type) [CommRing R]

/-- The saddle from the `0`-smoothing of a crossing to its `1`-smoothing shifted up by one, as a
morphism of degree `0`. -/
noncomputable def bracketSaddle (oddOver : Bool) :
    ShiftedDotted.of R (crossingSmoothing oddOver false) 0 ⟶
      ShiftedDotted.of R (crossingSmoothing oddOver true) 1 :=
  ShiftedDotted.homMk R
    (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob oddOver false true)))
    (by
      have h : (DottedCobordism.ofCobordism (crossingCob oddOver false true)).deg = -1 := by
        rw [DottedCobordism.deg_eq_degree, DottedCobordism.degree_ofCobordism, degree_crossingCob]
        rfl
      have hm := Cob3Dotl.homMk_mem_homogeneous (R := R)
        (DottedCobordism.ofCobordism (crossingCob oddOver false true))
      rw [h] at hm
      exact hm)

/-- The complex of a crossing, its `0`-smoothing in degree `0` and its `1`-smoothing, shifted up
by one, in the degree `d` next to it in the direction of the differentials. -/
noncomputable def crossingHole {c : ComplexShape ℤ} {d : ℤ} (hd : c.Rel 0 d) (oddOver : Bool) :
    HomologicalComplex (Mat_ (ShiftedDotted R 4)) c :=
  HomologicalComplex.double ((Mat_.embedding (ShiftedDotted R 4)).map (bracketSaddle R oddOver)) hd

/-- It is bounded above. -/
theorem boundedAbove_crossingHole {c : ComplexShape ℤ} {d : ℤ} (hd : c.Rel 0 d) (oddOver : Bool) :
    boundedAbove (crossingHole R hd oddOver) :=
  ⟨max 0 d, fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)⟩

/-- Where differentials step by one, every degree has a degree after it. -/
theorem rel_next_of_stepsByOne {c : ComplexShape ℤ} (hc : StepsByOne c) (i : ℤ) :
    c.Rel i (c.next i) := by
  rcases hc with rfl | rfl <;> simp

/-- The **formal complex of a crossing**, before the shifts that depend on its sign: the
`0`-smoothing in degree `0`, the `1`-smoothing with its grading shifted up by `1` in degree `1`,
and the saddle between them, over dotted cobordisms modulo their local relations; the strand
through the points `1` and `3` passes over when `oddOver` holds.  For either orientation it is
the Khovanov complex of the one-crossing tangle, re-indexed by `n₋` and with the grading of every
term shifted back by `n₊ - 2 n₋`, so one complex serves both signs: the complex of a diagram is
composed from those of its crossings, and Definition 6.4 then moves the composite once, by the
numbers of its positive and of its negative crossings.

Convention: Def. 6.4 for one crossing without either shift by sign, as in Bar-Natan 2002 §1.1: the term in height `r - n₋` moves to `r` (drops `[-n₋]`), keeps `{r}`, drops `{n₊ - 2 n₋}`; not §5's unshifted bracket (saddle degree -1); §11.2's dotted `Cob³•/l`, any commutative ring, degree-0 maps, not `Cob³/l`.

See more: bar-natan-tangles-cobordisms p.10
See more: bar-natan-tangles-cobordisms p.26
See more: bar-natan-tangles-cobordisms p.8 -/
noncomputable def crossingBracket (oddOver : Bool) :
    CochainComplex (Mat_ (ShiftedDotted R 4)) ℤ :=
  HomologicalComplex.double ((Mat_.embedding (ShiftedDotted R 4)).map (bracketSaddle R oddOver))
    (show (ComplexShape.up ℤ).Rel 0 1 by simp)

/-- The complex of a crossing is bounded above. -/
theorem boundedAbove_crossingBracket (oddOver : Bool) :
    boundedAbove (crossingBracket R oddOver) :=
  ⟨1, fun p hp => HomologicalComplex.isZero_double_X _ _ p (by omega) (by omega)⟩

end BarNatan
