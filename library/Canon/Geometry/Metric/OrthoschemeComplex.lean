/-
Orthoscheme complexes of graded posets and of complexes of chains in them.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.Topology.EMetricSpace.Defs

/-!
# Orthoscheme complexes

Brady and McCammond give a complex of chains in a graded poset a piecewise Euclidean metric.
A maximal chain `x₀ < ⋯ < xₙ` is a standard orthoscheme: the corner of `xⱼ` is the point of
`ℝⁿ` whose first `j` coordinates are `1` and whose others are `0`. Measured with ranks in `ℤ`
instead of positions in a chain, the corner of an element of rank `r` has coordinate `1` in the
places `i < r` and `0` in the others; two corners differ in finitely many places only, and a
translation of the ranks does not move their differences.

* `Geometry.OrthoschemeComplex.Point K rank`: the points of the realisation of the complex `K`
  with ranked vertices, with the orthoscheme metric as its metric.
* `Geometry.OrthoschemeComplex K rank`: these points and this metric, as one extended
  pseudometric space.
-/

open CategoryTheory

open scoped ENNReal

namespace Geometry

variable {V : Type*}

namespace OrthoschemeComplex

/-- A point of the realisation of the complex `K` with vertices ranked by `rank`, given by its
barycentric coordinates.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
Convention: the vertex set may be infinite, the coordinates then having finite support; `rank` does not change the points and is an index of the type only because their metric depends on it. -/
@[ext]
structure Point (K : AbstractSimplicialComplex V) (rank : V → ℤ) where
  /-- The barycentric coordinates. -/
  weight : V →₀ ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  sum_weight : (weight.sum fun _ r => r) = 1
  support_mem : weight.support ∈ K.faces

variable {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- The coordinate in the place `i` of a point: the affine combination, with its barycentric
coordinates, of the coordinates of corners, which are `1` for `i < rank v` and `0` otherwise. -/
noncomputable def coord (p : Point K rank) (i : ℤ) : ℝ :=
  p.weight.sum fun v w => if i < rank v then w else 0

/-- The Euclidean distance of two points in coordinates. -/
noncomputable def coordDist (p q : Point K rank) : ℝ :=
  √(∑ᶠ i : ℤ, (coord p i - coord q i) ^ 2)

open Classical in
/-- The length of the straight segment from `p` to `q`: the Euclidean distance when a simplex
contains both, and `∞` otherwise. -/
noncomputable def stepLength (p q : Point K rank) : ℝ≥0∞ :=
  if ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t then
    ENNReal.ofReal (coordDist p q)
  else ⊤

/-- The length of the broken line from `p` through the points of the list `l` to `q`. -/
noncomputable def brokenLength :
    Point K rank → List (Point K rank) →
      Point K rank → ℝ≥0∞
  | p, [], q => stepLength p q
  | p, r :: l, q => stepLength p r + brokenLength r l q

/-- The length distance: the infimum of the lengths of broken lines with segments in simplices. -/
noncomputable def lengthDist (p q : Point K rank) : ℝ≥0∞ :=
  ⨅ l : List (Point K rank), brokenLength p l q

theorem coordDist_self (p : Point K rank) : coordDist p p = 0 := by
  simp [coordDist]

theorem coordDist_comm (p q : Point K rank) : coordDist p q = coordDist q p := by
  simp only [coordDist, sub_sq_comm]

theorem stepLength_self (p : Point K rank) : stepLength p p = 0 := by
  rw [stepLength, if_pos ⟨_, p.support_mem, subset_rfl, subset_rfl⟩, coordDist_self,
    ENNReal.ofReal_zero]

open Classical in
theorem stepLength_comm (p q : Point K rank) :
    stepLength p q = stepLength q p := by
  simp only [stepLength, coordDist_comm p q]
  exact if_congr (exists_congr fun _ => and_congr_right fun _ => and_comm) rfl rfl

theorem brokenLength_append (p r q : Point K rank)
    (l l' : List (Point K rank)) :
    brokenLength p (l ++ r :: l') q = brokenLength p l r + brokenLength r l' q := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, brokenLength, ih, add_assoc]

theorem brokenLength_reverse (p q : Point K rank)
    (l : List (Point K rank)) :
    brokenLength q l.reverse p = brokenLength p l q := by
  induction l generalizing p with
  | nil => exact stepLength_comm q p
  | cons s l ih =>
    simp only [List.reverse_cons, brokenLength_append, brokenLength, ih, stepLength_comm s p]
    exact add_comm _ _

/-- The orthoscheme metric: the length metric in which the simplex of a chain is the orthoscheme
spanned by the corners numbered by the ranks of the elements of the chain. So the edge from `x`
to `y > x` has length `√k` in it, where `k` is the difference of their ranks.

See more: brady-mccammond-braids-posets-orthoschemes p.14
Convention: the length metric is the infimum over broken lines with each segment in one simplex, with the value `∞` between components; that it is a metric is not part of the definition. -/
noncomputable instance instPseudoEMetricSpace :
    PseudoEMetricSpace (Point K rank) where
  edist := lengthDist
  edist_self p := le_antisymm (iInf_le_of_le [] (stepLength_self p).le) bot_le
  edist_comm p q := by
    refine le_antisymm ?_ ?_ <;>
      exact le_iInf fun l => iInf_le_of_le l.reverse (brokenLength_reverse _ _ l).le
  edist_triangle p r q := by
    unfold lengthDist
    rw [ENNReal.iInf_add]
    refine le_iInf fun l => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun l' => iInf_le_of_le (l ++ r :: l') ?_
    rw [brokenLength_append]

end OrthoschemeComplex

/-- The orthoscheme complex of a complex `K` of chains in a graded poset with rank function
`rank`: the realisation of `K`, as a space with the orthoscheme metric, in which the simplex of a
maximal chain `x₀ < ⋯ < xₙ` is the orthoscheme with the corner `j` at `xⱼ`. Where a type is
expected it stands for the type of its points.

See more: brady-mccammond-braids-posets-orthoschemes p.14
Convention: any complex `K` and `ℤ`-valued `rank` are allowed, same formulas, a default beyond the source, whose case is all finite chains of a graded poset ranked by grade; equal ranks in a simplex degenerate its shape. The metric is the length metric of these shapes, `∞` between components. -/
noncomputable abbrev OrthoschemeComplex (K : AbstractSimplicialComplex V) (rank : V → ℤ) :
    Bundled PseudoEMetricSpace :=
  ⟨OrthoschemeComplex.Point K rank, OrthoschemeComplex.instPseudoEMetricSpace⟩

end Geometry
