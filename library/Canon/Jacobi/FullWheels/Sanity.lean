import Canon.Jacobi.FullWheels
import Canon.Lemmas.Jacobi.FullWheels
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Module.Rat

/-!
# Tests for the wheels element among all open Jacobi diagrams

The wheels element begins with the empty diagram; it has no term of degree one, and its term of
degree two is `b₂ = 1/48` times the wheel with two spokes, which is not zero. Its term of degree
four is `b₄ = -1/5760` times the wheel with four spokes plus `b₂² / 2 = 1/4608` times the square
of the wheel with two spokes, where the exponential first shows. It is strutless,
so it has a diagrammatic differential operator, which sends the strut to the strut plus `1/24`
times the theta graph. It is the image of the wheels element of the algebra of the open diagrams
with a leg on every component.
-/

namespace Jacobi

namespace FullWheelsTest

open FullOpenSpace OpenGraph

/-- The wheels element begins with the empty diagram. -/
theorem component_zero_wheels :
    GradedCompletion.component (degreePart ℚ) 0 (FullOpenSpace.wheels ℚ) = 1 :=
  FullOpenSpace.component_zero_wheels ℚ

/-- The wheels element has no term of degree one: only wheels with an even number of spokes
occur. -/
theorem component_one_wheels :
    GradedCompletion.component (degreePart ℚ) 1 (FullOpenSpace.wheels ℚ) = 0 :=
  FullOpenSpace.component_one_wheels ℚ

/-- The term of degree two of the wheels element is `b₂ = 1/48` times the wheel with two
spokes. -/
theorem component_two_wheels :
    GradedCompletion.component (degreePart ℚ) 2 (FullOpenSpace.wheels ℚ) =
      (1 / 48 : ℚ) • FullOpenSpace.of ℚ 2 2 (wheelGraph 2) :=
  FullOpenSpace.component_two_wheels ℚ

/-- The term of degree two of the wheels element is not zero: the wheels element is not the
empty diagram alone. -/
theorem component_two_wheels_ne_zero :
    GradedCompletion.component (degreePart ℚ) 2 (FullOpenSpace.wheels ℚ) ≠ 0 := by
  rw [FullOpenSpace.component_two_wheels]
  exact smul_ne_zero (by norm_num) of_wheelGraph_two_ne_zero

/-- The term of degree four of the wheels element is `b₄ = -1/5760` times the wheel with four
spokes plus `b₂² / 2 = 1/4608` times the disjoint union of two wheels with two spokes: the first
term in which the exponential shows. -/
theorem component_four_wheels :
    GradedCompletion.component (degreePart ℚ) 4 (FullOpenSpace.wheels ℚ) =
      (-1 / 5760 : ℚ) • FullOpenSpace.of ℚ 4 4 (wheelGraph 4) +
        (1 / 4608 : ℚ) •
          (FullOpenSpace.of ℚ 2 2 (wheelGraph 2) * FullOpenSpace.of ℚ 2 2 (wheelGraph 2)) :=
  FullOpenSpace.component_four_wheels ℚ

/-- The wheels element is strutless, so it has a diagrammatic differential operator. -/
theorem wheels_mem_strutlessSeries : FullOpenSpace.wheels ℚ ∈ strutlessSeries ℚ :=
  FullOpenSpace.wheels_mem_strutlessSeries ℚ

/-- The operator of the wheels element sends the strut to the strut plus `1/24` times the theta
graph: the wheel with two spokes closes the strut to the theta graph in two ways. -/
theorem completedDiffOp_wheels_strut (h : FullOpenSpace.wheels ℚ ∈ strutlessSeries ℚ) :
    completedDiffOp ℚ ⟨FullOpenSpace.wheels ℚ, h⟩ (Completed.diagram ℚ strut 1 (by simp)) =
      Completed.diagram ℚ strut 1 (by simp) +
        (1 / 24 : ℚ) • Completed.diagram ℚ theta 1 (by simp) :=
  FullOpenSpace.completedDiffOp_wheels_strut ℚ

/-- Link with the wheels element of the algebra of the open diagrams that have a leg on every
component: its image in the algebra of all open diagrams is the wheels element. -/
theorem map_ofOpenAlgHom_wheelsElement :
    GradedCompletion.map (ofOpenAlgHom ℚ) (ofOpenAlgHom_mem_degreePart ℚ) (wheelsElement ℚ) =
      FullOpenSpace.wheels ℚ :=
  FullOpenSpace.map_ofOpenAlgHom_wheelsElement ℚ

end FullWheelsTest

end Jacobi
