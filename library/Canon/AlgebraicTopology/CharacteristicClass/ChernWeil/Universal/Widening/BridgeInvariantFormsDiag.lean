import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.CheckInvariantFormsDiag
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.Agreement

namespace LieGroup.invariantForms

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- In degree `2` the polynomial of an invariant quadratic form `P` is `x ↦ Tr(x, x)`, the value
of the module's `InvariantQuadraticForm.tr` on the diagonal. -/
theorem diag_two [LieGroup I ∞ G] (P : InvariantQuadraticForm I G) (x : GroupLieAlgebra I G) :
    diag I G 2 P x = P.tr x x := by
  show (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ) (fun _ => x) = _
  simp only [InvariantQuadraticForm.tr]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- In degree `2`, `diag` agrees with the linear bijection of
`exists_linearMap_invariantQuadraticForms` onto the `Ad`-invariant quadratic forms: any linear
map `e` with `e P x = P(x, x)` for all `P`, `x` has `e P x = diag P x`. -/
theorem diag_two_eq_of_forall [LieGroup I ∞ G]
    (e : invariantForms I G 2 →ₗ[ℝ] QuadraticForm ℝ (GroupLieAlgebra I G))
    (he : ∀ (P : invariantForms I G 2) (x : GroupLieAlgebra I G),
      e P x = (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ) ![x, x])
    (P : invariantForms I G 2) (x : GroupLieAlgebra I G) :
    e P x = diag I G 2 P x := by
  rw [he, diag_two]
  rfl

end LieGroup.invariantForms
