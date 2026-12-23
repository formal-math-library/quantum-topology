/-
The complexity of the arcs and loops of the plane with two marks and with three marks.
-/
import Canon.Lemmas.CurveDiagram.BentArc
import Canon.Lemmas.CurveDiagram.CirclePicture
import Canon.Lemmas.CurveDiagram.LassoArc
import Canon.Lemmas.CurveDiagram.MarkedPlanes
import Canon.Lemmas.CurveDiagram.RimLoop

/-!
# Irreducible arcs and loops in the plane with marks

A straight arc between two marks of the real line is irreducible: it has no crossing, and no
reduction disc shows a small loop or a monogon, since the arc lies on the real line and a circle
does not embed in a line. A round circle about `0` with two marks inside is irreducible: a disc
bounded by it holds both marks, so neither the move (U) nor the move (P) applies. A round circle
whose disc holds one mark, at the centre, is a loop round a puncture and is reducible. The
unit circle, run as an arc from the mark `1` back to it round the mark `0`, is irreducible too:
the disc which it bounds holds a mark, so the arc is not a monogon.

* `CurveDiagram.complexity_lineArc` : a straight arc has complexity `(0, 0)`.
* `CurveDiagram.complexity_unitArc`, `CurveDiagram.complexity_pairLoop`,
  `CurveDiagram.complexity_markLoop` : in the plane with the marks `0` and `1`, the unit arc and
  the loop round both marks have complexity `(0, 0)`, the loop round one mark `(0, 1)`.
* `CurveDiagram.complexity_lassoArc` : the lasso, the arc from the mark `1` back to it round the
  mark `0`, has complexity `(0, 0)`.
* `CurveDiagram.complexity_bentArc` : the bent arc from `0` to `1`, an isotopic copy of the unit
  arc, has complexity `(0, 0)` as well.
* `CurveDiagram.complexity_leftArc`, `CurveDiagram.complexity_rightArc`,
  `CurveDiagram.complexity_roundLoop` : the two arcs and the loop of the plane with the marks
  `-2`, `0` and `1` have complexity `(0, 0)`.
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-- A straight arc between two marks of the real line has complexity `(0, 0)`: it has no
crossing, and none of the moves (U), (P), (M) applies, because the arc lies on the real line,
where the real part is injective, so that no disc meets it in a closed curve. -/
theorem complexity_lineArc (P : Finset ℂ) (a b : ℝ) (hab : a < b) (ha : (a : ℂ) ∈ P)
    (hb : (b : ℂ) ∈ P) (hP : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∉ P) :
    (lineArc P a b hab ha hb hP).complexity = toLex (0, 0) := by
  rw [complexity, cross_lineArc, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_injOn (K := {z : ℂ | z.im = 0})
      (fun z hz ↦ ((mem_support_lineArc P a b hab ha hb hP z).1 hz).1)
      Complex.continuous_re.continuousOn
      (fun x hx y hy h ↦ Complex.ext h ((hx : x.im = 0).trans (hy : y.im = 0).symm)) c]

/-- The unit arc of the plane with the marks `0` and `1` has complexity `(0, 0)`. -/
theorem complexity_unitArc : unitArc.complexity = toLex (0, 0) :=
  complexity_lineArc _ _ _ _ _ _ _

/-- The bent arc of the plane with the marks `0` and `1` has complexity `(0, 0)`: it has no
crossing, and it lies on the parabola `y = x (1 - x)`, where the real part is injective, so that
no disc meets it in a closed curve. -/
theorem complexity_bentArc : bentArc.complexity = toLex (0, 0) := by
  rw [complexity, cross_bentArc, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_injOn (K := {z : ℂ | z.im = z.re * (1 - z.re)})
      (fun z hz ↦ ((mem_support_bentArc z).1 hz).1)
      Complex.continuous_re.continuousOn
      (fun x hx y hy h ↦ Complex.ext h
        (by rw [show x.im = x.re * (1 - x.re) from hx, show y.im = y.re * (1 - y.re) from hy,
          h])) c]

/-- The left arc of the plane with the marks `-2`, `0` and `1` has complexity `(0, 0)`. -/
theorem complexity_leftArc : leftArc.complexity = toLex (0, 0) :=
  complexity_lineArc _ _ _ _ _ _ _

/-- The right arc of the plane with the marks `-2`, `0` and `1` has complexity `(0, 0)`. -/
theorem complexity_rightArc : rightArc.complexity = toLex (0, 0) :=
  complexity_lineArc _ _ _ _ _ _ _

/-- The pair loop, round both marks of the plane with the marks `0` and `1`, has complexity
`(0, 0)`: it has no crossing, and none of the moves (U), (P), (M) applies, since a disc bounded
by the loop holds two marks. -/
theorem complexity_pairLoop : pairLoop.complexity = toLex (0, 0) := by
  rw [complexity, cross_pairLoop, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_subset_sphere (r := 2)
      (fun z hz ↦ mem_sphere_zero_iff_norm.2 ((mem_support_pairLoop z).1 hz))
      (p₁ := 0) (p₂ := 1) (by simp) (by simp) zero_ne_one (by simp) (by simp) c]

/-- The lasso, the unit circle run once from the mark `1` back to it round the mark `0`, has
complexity `(0, 0)`: it has no crossing, and none of the moves (U), (P), (M) applies. A reduction
disc holds at most one of the two marks, and then its rim loop, a closed curve on the unit
circle, could be contracted in the plane without the other mark. In particular no disc shows
the lasso as a monogon: such a disc would hold the mark `1` on its rim and the mark `0`
inside. -/
theorem complexity_lassoArc : lassoArc.complexity = toLex (0, 0) := by
  rw [complexity, cross_lassoArc, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_subset_sphere (r := 1)
      (fun z hz ↦ mem_sphere_zero_iff_norm.2 ((mem_support_lassoArc z).1 hz))
      (p₁ := 0) (p₂ := 1) (by simp) (by simp) zero_ne_one (by simp) (by simp) c]

/-- The round loop, round the marks `0` and `1` of the plane with the marks `-2`, `0` and `1`,
has complexity `(0, 0)`. -/
theorem complexity_roundLoop : roundLoop.complexity = toLex (0, 0) := by
  rw [complexity, cross_roundLoop, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_subset_sphere (r := 3 / 2)
      (fun z hz ↦ mem_sphere_zero_iff_norm.2 ((mem_support_roundLoop z).1 hz))
      (p₁ := 0) (p₂ := 1) (by simp) (by simp) zero_ne_one (by norm_num) (by norm_num) c]

/-- The mark loop, round the mark `0` alone in the plane with the marks `0` and `1`, has
complexity `(0, 1)`: it has no crossing, and it is a loop round one puncture, which the move (P)
removes. -/
theorem complexity_markLoop : markLoop.complexity = toLex (0, 1) :=
  complexity_circleLoop _ _ _ _ _ (Or.inr marks_discChart_quarter)

end CurveDiagram
