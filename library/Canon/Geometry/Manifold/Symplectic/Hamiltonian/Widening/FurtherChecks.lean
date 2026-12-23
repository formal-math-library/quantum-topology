import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# First consequences of nondegeneracy

For a symplectic form `ω` on a manifold modelled on a finite-dimensional space, every covector
at a point is `ω(v, ·)` for exactly one tangent vector `v`. Hence the Hamiltonian vector field of
a function satisfies its defining equation `ω(H_ψ, ·) = dψ`, and is the only vector field that
does.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The symplectic form is antisymmetric: `ω(w, v) = -ω(v, w)`. -/
theorem toFun_swap_two (σ : SymplecticForm I M) (x : M) (v w : TangentSpace I x) :
    σ.toFun x ![w, v] = -σ.toFun x ![v, w] := by
  have h := (σ.toFun x).map_swap ![v, w] (Fin.zero_ne_one : (0 : Fin 2) ≠ 1)
  have he : (![v, w] ∘ Equiv.swap (0 : Fin 2) 1) = ![w, v] := by
    funext i
    fin_cases i <;> simp
  rw [he] at h
  exact h

/-- The map `v ↦ ω(v, ·)` from tangent vectors to covectors at a point. -/
def flat (σ : SymplecticForm I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun v w => σ.toFun x ![v, w])
    (fun v₁ v₂ w => (σ.toFun x).vecCons_add _ _ _)
    (fun c v w => (σ.toFun x).vecCons_smul _ _ _)
    (fun v w₁ w₂ => by
      rw [← neg_inj, ← σ.toFun_swap_two x v (w₁ + w₂), (σ.toFun x).vecCons_add,
        σ.toFun_swap_two x v w₁, σ.toFun_swap_two x v w₂, neg_add])
    (fun c v w => by
      rw [← neg_inj, ← σ.toFun_swap_two x v (c • w), (σ.toFun x).vecCons_smul,
        σ.toFun_swap_two x v w, smul_neg])

theorem flat_apply (σ : SymplecticForm I M) (x : M) (v w : TangentSpace I x) :
    σ.flat x v w = σ.toFun x ![v, w] :=
  rfl

/-- Nondegeneracy says that `v ↦ ω(v, ·)` is injective. -/
theorem flat_injective (σ : SymplecticForm I M) (x : M) : Function.Injective (σ.flat x) :=
  (injective_iff_map_eq_zero (σ.flat x)).mpr fun v hv =>
    σ.nondegenerate x v fun w => LinearMap.congr_fun hv w

/-- In finite dimension `v ↦ ω(v, ·)` is a bijection from tangent vectors to covectors. -/
theorem flat_bijective [FiniteDimensional ℝ E] (σ : SymplecticForm I M) (x : M) :
    Function.Bijective (σ.flat x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  exact ⟨σ.flat_injective x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := TangentSpace I x)).symm).mp (σ.flat_injective x)⟩

/-- In finite dimension, for every function `ψ` there is a tangent vector `v` at `x` with
`ω(v, w) = dψ_x(w)` for every `w`. -/
theorem exists_toFun_eq_mfderiv [FiniteDimensional ℝ E] (σ : SymplecticForm I M) (ψ : M → ℝ)
    (x : M) : ∃ v : TangentSpace I x, ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := by
  obtain ⟨v, hv⟩ := (σ.flat_bijective x).2
    (mfderiv I 𝓘(ℝ, ℝ) ψ x : TangentSpace I x →L[ℝ] ℝ).toLinearMap
  exact ⟨v, fun w => LinearMap.congr_fun hv w⟩

/-- In finite dimension the Hamiltonian vector field satisfies its defining equation:
`ω(H_ψ(x), w) = dψ_x(w)` for every tangent vector `w` at `x`. -/
theorem toFun_hamiltonianVectorField [FiniteDimensional ℝ E] (σ : SymplecticForm I M)
    (ψ : M → ℝ) (x : M) (w : TangentSpace I x) :
    σ.toFun x ![σ.hamiltonianVectorField ψ x, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := by
  have h := σ.exists_toFun_eq_mfderiv ψ x
  rw [hamiltonianVectorField, dif_pos h]
  exact h.choose_spec w

/-- Uniqueness: a tangent vector `v` at `x` with `ω(v, w) = dψ_x(w)` for every `w` is the
Hamiltonian vector field `H_ψ(x)` (in any dimension). -/
theorem eq_hamiltonianVectorField_of_toFun_eq (σ : SymplecticForm I M) (ψ : M → ℝ) (x : M)
    (v : TangentSpace I x) (hv : ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w) :
    v = σ.hamiltonianVectorField ψ x := by
  have h : ∃ u : TangentSpace I x, ∀ w, σ.toFun x ![u, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := ⟨v, hv⟩
  rw [hamiltonianVectorField, dif_pos h]
  exact σ.flat_injective x (LinearMap.ext fun w => (hv w).trans (h.choose_spec w).symm)

end SymplecticForm
