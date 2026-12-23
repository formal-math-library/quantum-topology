import Canon.ClassicalLanglands.AdjointComodule

/-!
# The matrix of the adjoint representation

* `HopfAlgebra.exists_adjoint_matrix`
-/

open HopfAlgebra Module TensorProduct

universe u

/-- The matrix of the adjoint representation. -/
theorem HopfAlgebra.exists_adjoint_matrix (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] : ∃ (n : ℕ) (b : Basis (Fin n) k (PointDerivation k H))
      (d : Fin n → Fin n → H), ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j := by
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  let b := Module.finBasis k (PointDerivation k H)
  choose d hd using fun j ↦ TensorProduct.eq_repr_basis_left b (adjointCoact k H (b j))
  exact ⟨_, b, fun i j ↦ d j i, fun j ↦ by
    rw [← hd, Finsupp.sum_fintype _ _ fun _ ↦ TensorProduct.tmul_zero _ _]⟩
