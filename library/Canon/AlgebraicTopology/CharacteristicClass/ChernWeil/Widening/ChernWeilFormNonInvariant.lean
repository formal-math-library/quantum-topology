import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil


noncomputable section

namespace ChernWeilFormNonInvariant

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]
  [IsManifold I 1 M] [FiniteDimensional ℝ E] (cov : CovariantDerivative I F V)

theorem not_isInvariantPolynomial_X_zero_one :
    ¬ Matrix.IsInvariantPolynomial
      (MvPolynomial.X ((0, 1) : Fin 2 × Fin 2) : MvPolynomial (Fin 2 × Fin 2) ℝ) := by
  intro h
  have := h !![1, 0; 0, 0] !![0, 1; 0, 0]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

end ChernWeilFormNonInvariant
