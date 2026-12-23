import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.FiniteType

namespace AlgebraicGeometry.GroupScheme.WideningProbe

open CategoryTheory

/-- Over any field `k : Type`, the group scheme `G = Spec k[ℕ →₀ ℤ]` has identity component the
whole of
`G`, and `G` is not fppf over `k`: its structure morphism is not even locally of finite type. -/
theorem identityComponent_spec_freeAbelian (k : Type) [Field k] :
    identityComponent ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))) =
      Set.univ ∧
    ¬ LocallyOfFiniteType ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom ∧
    ¬ IsFppf ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))) := by
  have hfg : ¬ AddGroup.FG (ℕ →₀ ℤ) := fun h => by
    have : Module.Finite ℤ (ℕ →₀ ℤ) := Module.Finite.iff_addGroup_fg.mpr h
    have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℤ _)
    exact not_finite ℕ
  have hlft : ¬ LocallyOfFiniteType
      ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom := fun h => by
    have h' : LocallyOfFiniteType
        (Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ))) ↘ Spec (.of k)) := h
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h'
    have h'' : Algebra.FiniteType k (AddMonoidAlgebra k (ℕ →₀ ℤ)) := by
      simpa [RingHom.finiteType_algebraMap] using h'
    exact hfg (AddMonoidAlgebra.finiteType_iff_group_fg.mp h'')
  refine ⟨?_, hlft, fun h => hlft ?_⟩
  · have : ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra k (ℕ →₀ ℤ))) := inferInstance
    exact PreconnectedSpace.connectedComponent_eq_univ (X := PrimeSpectrum _) _
  · have h' : Fppf ((Spec (.of (AddMonoidAlgebra k (ℕ →₀ ℤ)))).asOver (Spec (.of k))).hom := h
    infer_instance

end AlgebraicGeometry.GroupScheme.WideningProbe
