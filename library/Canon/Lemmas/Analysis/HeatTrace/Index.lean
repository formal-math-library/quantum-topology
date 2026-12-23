/-
The algebraic index of a solvable operator with an adjoint, as a difference of kernels.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The index as a difference of the zero eigenspaces

Let `D : V → W` and `D' : W → V` be adjoint linear maps of inner product spaces, for instance a
Dirac operator and its formal adjoint on smooth sections.  If `ker D'` is finite dimensional and
every vector orthogonal to it is in the range of `D`, the range has `ker D'` as a complement.  So
the algebraic index of `D` is the difference of the dimensions of the kernels of `D' D` and
`D D'`, which is the quantity computed by the heat traces.
-/

open Module
open scoped InnerProductSpace

noncomputable section

namespace HeatTrace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {D : V →ₗ[ℂ] W} {D' : W →ₗ[ℂ] V}

/-- The kernel of an operator is that of its square. -/
theorem ker_adjoint_comp (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ) :
    LinearMap.ker (D' ∘ₗ D) = LinearMap.ker D := by
  refine le_antisymm (fun v hv => ?_) (LinearMap.ker_le_ker_comp D D')
  have h := hadj v (D v)
  rw [show D' (D v) = 0 from hv, inner_zero_right, inner_self_eq_zero] at h
  exact h

/-- The kernel of the adjoint is that of the other square. -/
theorem ker_comp_adjoint (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ) :
    LinearMap.ker (D ∘ₗ D') = LinearMap.ker D' :=
  ker_adjoint_comp fun w v => by rw [← inner_conj_symm, ← hadj, inner_conj_symm]

/-- A solvable operator has the kernel of its adjoint as a complement of its range. -/
theorem isCompl_range_ker_adjoint (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ)
    [FiniteDimensional ℂ (LinearMap.ker D')]
    (hsolve : ∀ f, (∀ u, D' u = 0 → ⟪u, f⟫_ℂ = 0) → ∃ v, D v = f) :
    IsCompl (LinearMap.range D) (LinearMap.ker D') := by
  have hr : LinearMap.range D = (LinearMap.ker D')ᗮ := by
    refine le_antisymm ?_ fun f hf => ?_
    · rintro _ ⟨v, rfl⟩
      refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      rw [← inner_conj_symm, hadj, show D' u = 0 from hu, inner_zero_right, map_zero]
    · obtain ⟨v, rfl⟩ := hsolve f fun u hu => (Submodule.mem_orthogonal _ _).1 hf u hu
      exact LinearMap.mem_range_self D v
  rw [hr]
  exact (Submodule.isCompl_orthogonal _).symm

/-- The cokernel of a solvable operator is finite dimensional. -/
theorem finite_quotient_range (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ)
    [FiniteDimensional ℂ (LinearMap.ker D')]
    (hsolve : ∀ f, (∀ u, D' u = 0 → ⟪u, f⟫_ℂ = 0) → ∃ v, D v = f) :
    Module.Finite ℂ (W ⧸ LinearMap.range D) :=
  Module.Finite.equiv (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_ker_adjoint hadj hsolve)).symm

/-- **The index as a difference of zero eigenspaces.** -/
theorem index_eq_sub_finrank_ker (hadj : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D' w⟫_ℂ)
    [FiniteDimensional ℂ (LinearMap.ker D')]
    (hsolve : ∀ f, (∀ u, D' u = 0 → ⟪u, f⟫_ℂ = 0) → ∃ v, D v = f) :
    D.index = (finrank ℂ (LinearMap.ker (D' ∘ₗ D)) : ℤ)
      - finrank ℂ (LinearMap.ker (D ∘ₗ D')) := by
  rw [ker_adjoint_comp hadj, ker_comp_adjoint hadj, LinearMap.index,
    (Submodule.quotientEquivOfIsCompl _ _ (isCompl_range_ker_adjoint hadj hsolve)).finrank_eq]

end HeatTrace
