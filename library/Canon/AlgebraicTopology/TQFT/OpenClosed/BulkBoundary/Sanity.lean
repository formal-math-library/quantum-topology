import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkBoundary
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Canon.AlgebraicTopology.TQFT.OpenClosed.Semisimple

open TensorProduct OpenClosedTFT

noncomputable section

universe u w

namespace OpenClosedBulkBoundarySanity

section Algebraic

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {ι κ : Type} [Fintype κ] {L : Type} {H : L → L → Type} [∀ a b, AddCommGroup (H a b)]
  [∀ a b, Module ℂ (H a b)]

/-- Expansion (12): `e|φ_i⟩ = Σ_α e^α_i |ψ_α⟩`. -/
theorem sum_bulkBoundaryCoeff (e : M →ₗ[ℂ] N) (φ : Module.Basis ι ℂ M)
    (ψ : Module.Basis κ ℂ N) (i : ι) : ∑ α, bulkBoundaryCoeff e φ ψ i α • ψ α = e (φ i) :=
  ψ.sum_repr _

/-- `e^α_i` is the `(α, i)` entry of Mathlib's matrix of `e`. -/
theorem bulkBoundaryCoeff_eq_toMatrix [Fintype ι] [DecidableEq ι] (e : M →ₗ[ℂ] N)
    (φ : Module.Basis ι ℂ M) (ψ : Module.Basis κ ℂ N) (i : ι) (α : κ) :
    bulkBoundaryCoeff e φ ψ i α = LinearMap.toMatrix φ ψ e α i :=
  (LinearMap.toMatrix_apply _ _ _ _ _).symm

/-- `E(ab)` intertwines: `E(ab)(g φ) = g(aab)(e(a) φ)`. -/
theorem bulkBoundaryExpansion_stateOperator (C : M →ₗ[ℂ] M →ₗ[ℂ] M)
    (hC : Function.Injective (stateOperator C)) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (e : ∀ a, M →ₗ[ℂ] H a a) (a b : L) (φ : M) :
    bulkBoundaryExpansion C hC B e a b ⟨stateOperator C φ, φ, rfl⟩ =
      boundaryStateOperator B a a b (e a φ) := by
  have : (LinearEquiv.ofInjective _ hC).symm ⟨stateOperator C φ, φ, rfl⟩ = φ :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  simp only [bulkBoundaryExpansion, LinearMap.comp_apply, LinearEquiv.coe_coe, this]

/-- Eq. (14): `E(ab)(φ̂_i) = Σ_α e^α_i(a) ψ̂_α^a(b)`. -/
theorem bulkBoundaryExpansion_basis (C : M →ₗ[ℂ] M →ₗ[ℂ] M)
    (hC : Function.Injective (stateOperator C)) (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (e : ∀ a, M →ₗ[ℂ] H a a) (a b : L) (φ : Module.Basis ι ℂ M) (ψ : Module.Basis κ ℂ (H a a))
    (i : ι) :
    bulkBoundaryExpansion C hC B e a b ⟨stateOperator C (φ i), φ i, rfl⟩ =
      ∑ α, bulkBoundaryCoeff (e a) φ ψ i α • boundaryStateOperator B a a b (ψ α) := by
  rw [bulkBoundaryExpansion_stateOperator, ← sum_bulkBoundaryCoeff (e a) φ ψ i, map_sum]
  simp only [map_smul]

/-- `η_ij` is the `(i, j)` entry of Mathlib's Gram matrix of `η`. -/
theorem bulkMetricCoeff_eq_toMatrix₂ [Fintype ι] [DecidableEq ι] (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (φ : Module.Basis ι ℂ M) (i j : ι) :
    bulkMetricCoeff η φ i j = LinearMap.toMatrix₂ φ φ η i j :=
  (LinearMap.toMatrix₂_apply _ _ _ _ _).symm

/-- Completeness (26): `Σ_ij |φ_i⟩ η^ij ⟨φ_j| = id` for a non-degenerate `η`. -/
theorem bulk_completeness [Fintype ι] [DecidableEq ι] (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (φ : Module.Basis ι ℂ M) (h : IsUnit (Matrix.of (bulkMetricCoeff η φ)).det) :
    ∑ i, ∑ j, (Matrix.of (bulkMetricCoeff η φ))⁻¹ i j • (bulkBra η φ j).smulRight (φ i) =
      LinearMap.id := by
  refine φ.ext fun k => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  set A : Matrix ι ι ℂ := Matrix.of (bulkMetricCoeff η φ)
  have key : ∀ i, ∑ j, A⁻¹ i j • (bulkBra η φ j (φ k) • φ i) = (A⁻¹ * A) i k • φ i := fun i => by
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    rfl
  simp only [key, Matrix.nonsing_inv_mul A h, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- `ρ_αβ(ab)` is the `(α, β)` entry of Mathlib's Gram matrix of `ρ(ab)`. -/
theorem boundaryMetricCoeff_eq_toMatrix₂ [DecidableEq κ] (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (a b : L) (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a)) (α β : κ) :
    boundaryMetricCoeff ρ a b ψab ψba α β = LinearMap.toMatrix₂ ψab ψba (ρ a b) α β :=
  (LinearMap.toMatrix₂_apply _ _ _ _ _).symm

omit [Fintype κ] in
/-- Eq. (25): `⟨ψ_α^ab|ψ_β^ab⟩ = ρ(ab)(ψ_α^ab, ψ_β^ba)`. -/
theorem boundaryBra_apply_basis (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L)
    (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a)) (α β : κ) :
    boundaryBra ρ a b ψab ψba α (ψab β) = ρ a b (ψab α) (ψba β) := by
  rw [boundaryBra, Module.Basis.constr_basis]
  rfl

/-- `F(ab)` sends `ψ_γ^ab` to `ψ_γ^ba` when `ρ(ab)` is non-degenerate. -/
theorem boundaryDualityMap_basis [DecidableEq κ] (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (a b : L) (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a))
    (h : IsUnit (Matrix.of (boundaryMetricCoeff ρ a b ψab ψba)).det) (γ : κ) :
    boundaryDualityMap ρ a b ψab ψba (ψab γ) = ψba γ := by
  simp only [boundaryDualityMap, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply]
  set A : Matrix κ κ ℂ := Matrix.of (boundaryMetricCoeff ρ a b ψab ψba)
  have key : ∀ α, ∑ β, A⁻¹ α β • (boundaryBra ρ a b ψab ψba β (ψab γ) • ψba α) =
      (A⁻¹ * A) α γ • ψba α := fun α => by
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [smul_smul, boundaryBra, Module.Basis.constr_basis]
    rfl
  simp only [key, Matrix.nonsing_inv_mul A h, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Degenerate case: a singular `ρ_αβ(ab)` gives `F(ab) = 0` (Mathlib's `⁻¹` is `0` there). -/
theorem boundaryDualityMap_eq_zero_of_not_isUnit [DecidableEq κ]
    (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a b : L) (ψab : Module.Basis κ ℂ (H a b))
    (ψba : Module.Basis κ ℂ (H b a))
    (h : ¬ IsUnit (Matrix.of (boundaryMetricCoeff ρ a b ψab ψba)).det) :
    boundaryDualityMap ρ a b ψab ψba = 0 := by
  simp [boundaryDualityMap, Matrix.nonsing_inv_apply_not_isUnit _ h]

/-- `F(ab)` is the isomorphism `H_ab ≅ H_ba` matching the two bases. -/
theorem boundaryDualityMap_eq_equiv [DecidableEq κ] (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ)
    (a b : L) (ψab : Module.Basis κ ℂ (H a b)) (ψba : Module.Basis κ ℂ (H b a))
    (h : IsUnit (Matrix.of (boundaryMetricCoeff ρ a b ψab ψba)).det) :
    boundaryDualityMap ρ a b ψab ψba = (ψab.equiv ψba (Equiv.refl κ)).toLinearMap :=
  ψab.ext fun γ => by
    rw [boundaryDualityMap_basis ρ a b ψab ψba h, LinearEquiv.coe_coe, Module.Basis.equiv_apply,
      Equiv.refl_apply]

omit [Fintype κ] in
/-- `ρ(a)` has the coefficients `ρ_αβ(aa)`. -/
theorem boundaryMetricCoeff_diag (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (a : L)
    (ψ : Module.Basis κ ℂ (H a a)) (α β : κ) :
    boundaryMetricCoeff ρ a a ψ ψ α β = diagBoundaryMetric ρ a (ψ α) (ψ β) :=
  rfl

omit [Fintype κ] in
/-- Degenerate case: on sectors `H_ab` without a finite basis Mathlib's trace is `0`, so the
Cardy constraint (64) says `η(f(a)ψ₁, f(b)ψ₂) = 0`. -/
theorem satisfiesCardyConstraint_iff_of_not_finite (hH : ∀ a b, ¬ Module.Finite ℂ (H a b))
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (γ : ∀ a b, Module.End ℂ (H a b))
    (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (f : ∀ a, H a a →ₗ[ℂ] M) :
    SatisfiesCardyConstraint B γ η f ↔
      ∀ a b (ψ₁ : H a a) (ψ₂ : H b b), η (f a ψ₁) (f b ψ₂) = 0 := by
  have htr : ∀ a b (g : Module.End ℂ (H a b)), LinearMap.trace ℂ (H a b) g = 0 := fun a b g => by
    rw [LinearMap.trace, dif_neg]
    · rfl
    · rintro ⟨s, ⟨bs⟩⟩
      exact hH a b (Module.Finite.of_basis bs)
  simp only [SatisfiesCardyConstraint, htr, eq_comm (a := (0 : ℂ))]

end Algebraic

/-- The non-symmetric pairing `(x, y) ↦ x₀ y₁` on `ℂ²`. -/
def skewPairing : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1)

/-- `ρ(a)` keeps the order of arguments of `ρ(aa)` (tested on a non-symmetric pairing). -/
theorem diagBoundaryMetric_skew :
    diagBoundaryMetric (H := fun _ _ : Unit => Fin 2 → ℂ) (fun _ _ => skewPairing) ()
        (Pi.single 0 1) (Pi.single 1 1) = 1 ∧
      diagBoundaryMetric (H := fun _ _ : Unit => Fin 2 → ℂ) (fun _ _ => skewPairing) ()
        (Pi.single 1 1) (Pi.single 0 1) = 0 := by
  simp [diagBoundaryMetric, skewPairing]

/-- The trace of an endomorphism of `ℂ` is its value at `1`. -/
lemma trace_self (g : ℂ →ₗ[ℂ] ℂ) : LinearMap.trace ℂ ℂ g = g 1 := by
  have hg : g = g 1 • LinearMap.id := LinearMap.ext_ring (by simp)
  rw [hg, map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

/-- Sectors `ℂ` labelled by `Bool`, off-diagonal ones odd (`(-1)^F = -1`). -/
def signGrading : Bool → Bool → Module.End ℂ ℂ := fun a b => if a = b then 1 else -1

/-- Boundary-bulk maps `f(true) = 1`, `f(false) = -1`. -/
def signF : Bool → ℂ →ₗ[ℂ] ℂ := fun a => if a then LinearMap.id else -LinearMap.id

/-- A graded example satisfying Cardy: the odd sectors `H_ab` (`a ≠ b`) contribute `-ψ₁ψ₂`. -/
theorem cardy_signed_example :
    SatisfiesCardyConstraint (M := ℂ) (H := fun _ _ : Bool => ℂ)
      (fun _ _ _ => LinearMap.mul ℂ ℂ) signGrading (LinearMap.mul ℂ ℂ) signF := by
  intro a b ψ₁ ψ₂
  rw [trace_self]
  cases a <;> cases b <;> simp [signGrading, signF] <;> ring

/-- Non-instance: the same graded data with `f(a) = 1` for both labels violates Cardy. -/
theorem not_cardy_unsigned :
    ¬ SatisfiesCardyConstraint (M := ℂ) (H := fun _ _ : Bool => ℂ)
      (fun _ _ _ => LinearMap.mul ℂ ℂ) signGrading (LinearMap.mul ℂ ℂ) fun _ => LinearMap.id := by
  intro h
  have := h true false 1 1
  rw [trace_self] at this
  norm_num [signGrading] at this

/-- The pairing `(x, y) ↦ xy` on `ℂ` is non-degenerate. -/
lemma nondegenerate_mul : ((LinearMap.mul ℂ ℂ).compr₂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).Nondegenerate :=
  ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩

/-- Agreement with the Moore–Segal boundary state: in the theory `C = O_aa = ℂ`, `θ = id`,
`θ_a = 2`, `ι_a = id` (so `f(a) = 2`, the adjoint of `ι_a`), `|ψ⟩^a_B = ψ B_a`. -/
theorem boundaryState_eq_frobenius (ψ : ℂ) :
    boundaryState (M := ℂ) (H := fun _ _ : Unit => ℂ) (fun _ => (2 : ℂ) • LinearMap.id) () ψ =
      ψ * FrobeniusAlgebra.boundaryState (K := ℂ) (C := ℂ) LinearMap.id nondegenerate_mul
        ((2 : ℂ) • LinearMap.id) LinearMap.id := by
  have hB : FrobeniusAlgebra.boundaryState (K := ℂ) (C := ℂ) LinearMap.id nondegenerate_mul
      ((2 : ℂ) • LinearMap.id) LinearMap.id = 2 := by
    rw [FrobeniusAlgebra.boundaryState, LinearEquiv.symm_apply_eq]
    refine LinearMap.ext_ring ?_
    simp [LinearMap.BilinForm.toDual_def]
  rw [hB]
  simp [boundaryState, mul_comm]

end OpenClosedBulkBoundarySanity
