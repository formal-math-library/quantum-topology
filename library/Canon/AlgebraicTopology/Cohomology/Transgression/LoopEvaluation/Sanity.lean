import Canon.AlgebraicTopology.Cohomology.Transgression.LoopEvaluation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

universe u

open CategoryTheory Simplicial

noncomputable section

namespace LoopEvaluationTests

/-- The constant `0`-cochain with value `a` is a cocycle: `δc(σ) = a - a = 0`. -/
theorem const_mem_cocycles (X : TopCat.{u}) (a : ℤ) :
    (fun _ => a : X.SimplexCochain ℤ 0) ∈ X.singularCocycles ℤ 0 := by
  rw [AddMonoidHom.mem_ker]
  funext σ
  simp [TopCat.singularCoboundary, Fin.sum_univ_two]

/-- In degree `0` a cocycle taking a nonzero value has a nonzero class (there are no
coboundaries in degree `0`). -/
theorem mk_ne_zero (X : TopCat.{u}) (c : X.singularCocycles ℤ 0)
    (σ : (TopCat.toSSet.obj X) _⦋0⦌) (hσ : (c : X.SimplexCochain ℤ 0) σ ≠ 0) :
    (QuotientAddGroup.mk c : X.singularCohomology ℤ 0) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  have h0 : (c : X.SimplexCochain ℤ 0) = 0 := AddSubgroup.mem_bot.mp h
  exact hσ (congrFun h0 σ)

/-- `f^*` on classes is the class of the pulled-back cocycle. -/
theorem pullCohomology_mk {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Y.singularCocycles ℤ n) :
    TopCat.pullCohomology ℤ f n (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk ⟨TopCat.pullCochain ℤ f n c, by
        change TopCat.pullCochain ℤ f (n + 1) (Y.singularCoboundary ℤ n c) = 0
        rw [AddMonoidHom.mem_ker.mp c.2]
        rfl⟩ :=
  QuotientAddGroup.map_mk _ _ _ _ c

/-- Pulling back along the identity is the identity on `Hⁿ`. -/
theorem pullCohomology_id (X : TopCat.{u}) (n : ℕ) :
    TopCat.pullCohomology ℤ (𝟙 X) n = AddMonoidHom.id _ := by
  ext c
  change TopCat.pullCohomology ℤ (𝟙 X) n (QuotientAddGroup.mk c) = QuotientAddGroup.mk c
  rw [pullCohomology_mk]
  rfl

/-- The pullback of the class of the constant cocycle `1` on a point to `S¹` is nonzero (in
degree `0`, `f^*` of a nonzero constant class is nonzero on a nonempty space). -/
theorem pullCohomology_point_ne_zero :
    TopCat.pullCohomology ℤ
        (TopCat.ofHom (ContinuousMap.const Circle PUnit.unit) :
          TopCat.of Circle ⟶ TopCat.of PUnit.{1})
        0 (QuotientAddGroup.mk ⟨fun _ => 1, const_mem_cocycles _ 1⟩) ≠ 0 := by
  rw [pullCohomology_mk]
  exact mk_ne_zero _ _ ((TopCat.toSSetObj₀Equiv (X := TopCat.of Circle)).symm (1 : Circle))
    one_ne_zero

/-- At the identity loop of `S¹`, `e(z, id) = z`. -/
theorem evaluation_id_loop (z : Circle) :
    TopCat.freeLoopSpace.evaluation (TopCat.of Circle) (z, ContinuousMap.id Circle) = z :=
  rfl

/-- `e(z, γ)` depends on `z`: at the identity loop, `e(exp πi, id) = -1 ≠ 1 = e(1, id)`. Reading
`e` as evaluation at the base point `γ(1)` fails this. -/
theorem evaluation_depends_on_circle :
    TopCat.freeLoopSpace.evaluation (TopCat.of Circle)
        (Circle.exp Real.pi, ContinuousMap.id Circle) ≠
      TopCat.freeLoopSpace.evaluation (TopCat.of Circle) (1, ContinuousMap.id Circle) := by
  rw [evaluation_id_loop, evaluation_id_loop]
  intro h
  have h' := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_exp, Circle.coe_one] at h'
  rw [show (Real.pi : ℂ) * Complex.I = Real.pi * Complex.I from rfl,
    Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- `e(exp(πi/2), id) = i`: the loop is evaluated at `z`, not at `z⁻¹` (which would give `-i`). -/
theorem evaluation_quarter_turn :
    ((TopCat.freeLoopSpace.evaluation (TopCat.of Circle)
        (Circle.exp (Real.pi / 2), ContinuousMap.id Circle) : Circle) : ℂ) =
      Complex.I := by
  rw [evaluation_id_loop, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-- At the squaring loop `z ↦ z²` of `S¹`, `e(exp πi, z ↦ z²) = exp 2πi = 1`. -/
theorem evaluation_square_loop :
    TopCat.freeLoopSpace.evaluation (TopCat.of Circle)
        (Circle.exp Real.pi,
          (⟨fun z => z * z, continuous_id.mul continuous_id⟩ : C(Circle, Circle))) =
      (1 : Circle) := by
  change Circle.exp Real.pi * Circle.exp Real.pi = 1
  rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

/-- `e` intertwines the rotation of loops with multiplication on `S¹`:
`e(w, z • γ) = e(w z, γ)`, where `z • γ` is the action of `z` on the free loop space. -/
theorem evaluation_smul (X : TopCat.{u}) (w z : Circle) (γ : C(Circle, X)) :
    TopCat.freeLoopSpace.evaluation X (w, ((TopCat.freeLoopSpace X).ρ z).hom γ) =
      TopCat.freeLoopSpace.evaluation X (w * z, γ) :=
  rfl

/-- `e^*` of the class of the constant cocycle `1` on `S¹` is a nonzero class on `S¹ × LS¹`. -/
theorem loopEvaluationPullback_ne_zero :
    TopCat.loopEvaluationPullback ℤ (TopCat.of Circle) 0
        (QuotientAddGroup.mk ⟨fun _ => 1, const_mem_cocycles _ 1⟩) ≠ 0 := by
  rw [TopCat.loopEvaluationPullback, pullCohomology_mk]
  exact mk_ne_zero _ _
    ((TopCat.toSSetObj₀Equiv
      (X := TopCat.of (Circle × (TopCat.freeLoopSpace (TopCat.of Circle)).V))).symm
      ((1 : Circle), ContinuousMap.id Circle))
    one_ne_zero

end LoopEvaluationTests
