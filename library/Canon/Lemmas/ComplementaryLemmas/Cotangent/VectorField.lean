/-
The Hamiltonian vector field is determined by its equation.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian

/-!
# The equation of the Hamiltonian vector field

A tangent vector `v` with `ω(v, w) = dψ(w)` for all `w` is the value of the Hamiltonian vector field
of `ψ`, on a manifold of any dimension. In finite dimension the value always satisfies the equation.
-/

open scoped Manifold ContDiff

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A tangent vector that satisfies the equation of the Hamiltonian vector field is its value. -/
theorem hamiltonianVectorField_eq (σ : SymplecticForm I M) {ψ : M → ℝ} {x : M}
    {v : TangentSpace I x} (hv : ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w) :
    σ.hamiltonianVectorField ψ x = v := by
  have h : ∃ v : TangentSpace I x, ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := ⟨v, hv⟩
  rw [SymplecticForm.hamiltonianVectorField, dif_pos h]
  refine sub_eq_zero.1 (σ.nondegenerate x _ fun w => ?_)
  have h1 := (σ.toFun x).vecCons_add ![w] (h.choose - v) v
  rw [sub_add_cancel] at h1
  exact right_eq_add.1 (((hv w).trans (h.choose_spec w).symm).trans h1)

/-- **The equation of the Hamiltonian vector field** has exactly one solution at each point of a
manifold of finite dimension, its value. -/
theorem hamiltonianVectorField_eq_iff [FiniteDimensional ℝ E] (σ : SymplecticForm I M) {ψ : M → ℝ}
    {x : M} {v : TangentSpace I x} :
    σ.hamiltonianVectorField ψ x = v ↔
      ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := by
  refine ⟨?_, hamiltonianVectorField_eq σ⟩
  rintro rfl
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hu (v u w : TangentSpace I x) : Function.update ![v, u] 1 w = ![v, w] := by
    ext i
    fin_cases i <;> rfl
  let b : TangentSpace I x →ₗ[ℝ] Module.Dual ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun v w => σ.toFun x ![v, w])
      (fun v v' w => (σ.toFun x).vecCons_add ![w] v v')
      (fun c v w => (σ.toFun x).vecCons_smul ![w] c v)
      (fun v w w' => by simpa only [hu] using (σ.toFun x).map_update_add ![v, 0] 1 w w')
      (fun c v w => by simpa only [hu] using (σ.toFun x).map_update_smul ![v, 0] 1 c w)
  have hb : Function.Surjective b :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
      ((injective_iff_map_eq_zero b).2 fun v hv =>
        σ.nondegenerate x v fun w => LinearMap.congr_fun hv w)
  obtain ⟨v, hv⟩ := hb (mfderiv I 𝓘(ℝ, ℝ) ψ x).toLinearMap
  have hv' : ∀ w, σ.toFun x ![v, w] = mfderiv I 𝓘(ℝ, ℝ) ψ x w := LinearMap.congr_fun hv
  exact (hamiltonianVectorField_eq σ hv').symm ▸ hv'

end ComplementaryLemmas
