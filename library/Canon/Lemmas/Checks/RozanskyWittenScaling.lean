import Canon.Lemmas.Manifold.Dolbeault.Ring
import Canon.Lemmas.RozanskyWitten.Existence

/-!
# The weight system of a multiple of a holomorphic symplectic form

When the holomorphic symplectic form `σ` is replaced by `a σ`, the class `Θ` is multiplied by `a`
and every edge of a diagram by `a⁻¹`.  A diagram with `2 k` vertices has `3 k` edges, so the value
of the weight system on it is multiplied by `a⁻¹ ^ k`, and its product with `σ ^ k` does not change.

* `Checks.RozanskyWittenScaling.isWeightSystem_smul`: the weight system of `a σ`.
-/

open scoped Manifold ContDiff DirectSum
open Manifold RozanskyWitten

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.RozanskyWittenScaling

variable {m k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- A nonzero multiple of a nondegenerate holomorphic form is nondegenerate and holomorphic. -/
theorem isNondegenerate_smul (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : ℂ} (ha : a ≠ 0) :
    IsNondegenerateHolomorphicTwoForm fun x => a • σ x :=
  ⟨fun x => (hσ.1 x).const_smul a,
    fun x v hv => hσ.2 x v fun w => (mul_eq_zero.1 (hv w)).resolve_left ha⟩

/-- The inverse of a nonzero multiple of a matrix. -/
theorem inv_smul_matrix {a : ℂ} (ha : a ≠ 0) (M : Matrix (Fin m) (Fin m) ℂ) :
    (a • M)⁻¹ = a⁻¹ • M⁻¹ := by
  by_cases h : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul,
      Matrix.mul_nonsing_inv _ h]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h,
      Matrix.nonsing_inv_apply_not_isUnit _ fun h' => h ?_, smul_zero]
    rw [Matrix.det_smul] at h'
    exact isUnit_of_mul_isUnit_right h'

omit [IsManifold 𝓘(ℂ, Coord m) ω X] in
/-- The bivector of `a σ` is `a⁻¹` times that of `σ`. -/
theorem poissonBivector_smul {a : ℂ} (ha : a ≠ 0) (x : X) :
    poissonBivector (fun x => a • σ x) x = a⁻¹ • poissonBivector σ x :=
  inv_smul_matrix ha _

/-- The lowered curvature for `a σ` is `a` times that for `σ`. -/
theorem thetaForm_smul (a : ℂ) (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m) :
    slotOfForm (thetaForm (fun x => a • σ x) Γ) = a • slotOfForm (thetaForm σ Γ) :=
  rfl

/-- Replacing `σ` by `a σ` multiplies the form of a diagram with `2 k` vertices by `a⁻¹ ^ k`. -/
theorem weightForm_smul {a : ℂ} (ha : a ≠ 0) (Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m)
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) :
    weightForm (fun x => a • σ x) (thetaForm (fun x => a • σ x) Γ) D c =
      a⁻¹ ^ k • weightForm σ (thetaForm σ Γ) D c := by
  rw [weightForm_eq_orderedField, weightForm_eq_orderedField, thetaForm_smul]
  refine form_ext fun x v => ?_
  rw [formValue_smul, orderedField_apply, orderedField_apply, bivectorInChart_center,
    bivectorInChart_center, poissonBivector_smul ha]
  have h : a⁻¹ ^ k = a⁻¹ ^ (3 * k) * a ^ (2 * k) := by
    rw [show 3 * k = k + 2 * k by ring, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow,
      mul_one]
  rw [h]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Pi.smul_apply, smul_apply]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The factor `a ^ k` in degree `k`. -/
def degreeScale (a : ℂ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Coord m) X]
    [IsManifold 𝓘(ℂ, Coord m) ω X] :
    (⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k)) →ₗ[ℂ]
      ⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k) :=
  DirectSum.toModule ℂ ℕ _ fun k => a ^ k • DirectSum.lof ℂ ℕ
    (fun k : ℕ => DolbeaultCohomology (Coord m) X (2 * k)) k

/-- **The weight system of `a σ`** is that of `σ`, divided by `a ^ k` on the diagrams with `2 k`
vertices. -/
theorem isWeightSystem_smul (hσ : IsNondegenerateHolomorphicTwoForm σ) {a : ℂ} (ha : a ≠ 0)
    {W : Jacobi.Space ℂ Empty →ₗ[ℂ] ⨁ k : ℕ, DolbeaultCohomology (Coord m) X (2 * k)}
    (hW : IsWeightSystem σ W) :
    IsWeightSystem (fun x => a • σ x) (degreeScale a⁻¹ X ∘ₗ W) := by
  intro k D Φ c hΦ
  obtain ⟨Γ, hΓ, rfl⟩ := (isThetaRepresentative_iff (isNondegenerate_smul hσ ha)).1 hΦ
  obtain ⟨b, hb, hWb⟩ := hW k D _ c (isThetaRepresentative_thetaForm hσ hΓ)
  refine ⟨a⁻¹ ^ k • b, ?_, ?_⟩
  · rw [weightForm_smul ha]
    exact hb.smul _
  · rw [LinearMap.comp_apply, hWb, degreeScale, DirectSum.toModule_lof, LinearMap.smul_apply,
      map_smul]

end Checks.RozanskyWittenScaling

end
