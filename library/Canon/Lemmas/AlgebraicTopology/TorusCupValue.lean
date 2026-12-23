import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.SingularCohomology.Basic

/-!
# The value of a cup product on the torus

The unit square of the plane, cut along its diagonal into two triangles and read in the torus, is
a cycle. Cohomologous cocycles of degree two take the same value on it, and the cup product of the
two winding cocycles takes the value `1`. In the other order the value is `-1`, so these values
fix the sign of the product of two classes of degree one.
-/

namespace ComplementaryLemmas.TorusCupValue

open AlgebraicTopology AlgebraicTopology.TorusCup SingularSimplex

/-- Cohomologous integral cocycles of degree two of the torus take the same value on the unit
square, the lower triangle minus the upper one. -/
theorem sub_eq_sub_of_mk_eq {χ ψ : singularCocyclesB ℤ Torus ℤ (1 + 1)}
    (h : @Eq (singularCohomologyB ℤ Torus ℤ (1 + 1)) (Submodule.Quotient.mk χ)
      (Submodule.Quotient.mk ψ)) :
    χ.1 (tri cover (0, 0) (1, 0) (1, 1)) - χ.1 (tri cover (0, 0) (0, 1) (1, 1)) =
      ψ.1 (tri cover (0, 0) (1, 0) (1, 1)) - ψ.1 (tri cover (0, 0) (0, 1) (1, 1)) := by
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ.1 (singularCohomologyB.mk_eq_mk_iff.1 h)
  have key := singularCoboundary_lowerTriangle_eq η
  rw [hη, Pi.sub_apply, Pi.sub_apply] at key
  linarith

/-- A cocycle in the class of the cup product of the first and the second winding cocycle takes
the value `1` on the unit square. -/
theorem sub_eq_one_of_mk_eq {χ : singularCocyclesB ℤ Torus ℤ (1 + 1)}
    (h : @Eq (singularCohomologyB ℤ Torus ℤ (1 + 1)) (Submodule.Quotient.mk χ)
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainOne windCochainTwo,
        cochainCup_mem_singularCocycles _ windCochainOne_mem windCochainTwo_mem⟩)) :
    χ.1 (tri cover (0, 0) (1, 0) (1, 1)) - χ.1 (tri cover (0, 0) (0, 1) (1, 1)) = 1 := by
  refine (sub_eq_sub_of_mk_eq h).trans ?_
  dsimp only
  rw [cup_lowerTriangle, cup_upperTriangle, sub_zero]

/-- A cocycle in the class of the cup product of the second and the first winding cocycle takes
the value `-1` on the unit square. -/
theorem sub_eq_neg_one_of_mk_eq {χ : singularCocyclesB ℤ Torus ℤ (1 + 1)}
    (h : @Eq (singularCohomologyB ℤ Torus ℤ (1 + 1)) (Submodule.Quotient.mk χ)
      (Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1 windCochainTwo windCochainOne,
        cochainCup_mem_singularCocycles _ windCochainTwo_mem windCochainOne_mem⟩)) :
    χ.1 (tri cover (0, 0) (1, 0) (1, 1)) - χ.1 (tri cover (0, 0) (0, 1) (1, 1)) = -1 := by
  rw [sub_eq_sub_of_mk_eq h]
  simp only [cochainCup_one_one_apply, δ_two_tri, δ_zero_tri]
  rw [windCochainTwo_seg (0, 0) (1, 0) cover_zero cover_one_zero 0 (by simp),
    windCochainOne_seg (1, 0) (1, 1) cover_one_zero cover_one_one 0 (by simp),
    windCochainTwo_seg (0, 0) (0, 1) cover_zero cover_zero_one 1 (by simp),
    windCochainOne_seg (0, 1) (1, 1) cover_zero_one cover_one_one 1 (by simp)]
  simp

end ComplementaryLemmas.TorusCupValue
