/-
The bulk Hamiltonian of a gapped ground state above its lowest eigenvalue.
-/
import Canon.Lemmas.Checks.Quantum.BulkHamiltonian

/-!
# The lowest eigenvalue of a gapped ground state is simple

Let `T` be the bulk Hamiltonian of a gapped ground state with the gap `γ`, for bounded terms of
finite range, in a GNS representation with cyclic vector `Ω`.

* `Checks.Quantum.mul_norm_sq_le_of_inner_eq_zero`: `T` is at least `γ` on the vectors of its domain
  that are orthogonal to `Ω`.
* `Checks.Quantum.generator_eq_zero_iff`: `T` vanishes on the multiples of `Ω` only, so `0` is a
  simple eigenvalue.
-/

open Filter Topology Complex
open Quantum.Lattice LatticeDynamics FurtherTheory
open scoped InnerProductSpace ComplexOrder

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ω : A →ₗ[ℂ] ℂ} {G : SiteGeometry V} {R : ℕ}
  (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) (x₀ : V) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
  {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {γ : ℝ} (h : IsGappedGroundState ι Φ ω γ)
  (hπ : π.IsGNSTriple ω Ω) {U : ℝ → H →L[ℂ] H} (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
include hR x₀ hM hτ h hπ hcov

/-- The energy of a vector is at least the gap times its distance from the ground state. -/
theorem mul_variance_le (x : (UnitaryGroup.generator U).domain) :
    γ * (‖(x : H)‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪(x : H), UnitaryGroup.generator U x⟫_ℂ).re := by
  obtain ⟨W, -, hW, hcore⟩ := exists_bulkGroup hR x₀ hM hτ h.isGroundState hπ
  obtain rfl : U = W := funext fun t => DFunLike.coe_injective (hπ.denseRange.equalizer
    (U t).continuous (W t).continuous (funext fun a => (hcov t a).trans (hW t a).symm))
  refine closure_minimal
    (t := {q : H × H | γ * (‖q.1‖ ^ 2 - ‖⟪Ω, q.1⟫_ℂ‖ ^ 2) ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (hcore _ _ (UnitaryGroup.hasDerivAt_generator x))
  rintro _ ⟨X, a, c, hc, rfl⟩
  have hl := h.le_apply X a c hc
  rwa [← hπ.inner_apply_apply, ← hπ.inner_apply_apply, ← hπ.inner_apply, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ)] at hl

/-- **The gap of the bulk Hamiltonian**: it is at least `γ` on the vectors orthogonal to `Ω`. -/
theorem mul_norm_sq_le_of_inner_eq_zero (x : (UnitaryGroup.generator U).domain)
    (hx : ⟪Ω, x⟫_ℂ = 0) :
    γ * ‖(x : H)‖ ^ 2 ≤ (⟪(x : H), UnitaryGroup.generator U x⟫_ℂ).re := by
  have h0 := mul_variance_le hR x₀ hM hτ h hπ hcov x
  rwa [hx, norm_zero, zero_pow two_ne_zero, sub_zero] at h0

/-- **The lowest eigenvalue is simple**: the bulk Hamiltonian vanishes exactly on the multiples of
the cyclic vector. -/
theorem generator_eq_zero_iff (x : (UnitaryGroup.generator U).domain) :
    UnitaryGroup.generator U x = 0 ↔ (x : H) ∈ ℂ ∙ Ω := by
  have hΩ : ‖Ω‖ = 1 := by
    have h1 := hπ.inner_apply 1
    rw [map_one, one_apply_eq_self, h.isGroundState.isState.apply_one] at h1
    have h2 := inner_self_eq_norm_sq (𝕜 := ℂ) Ω
    rw [h1, RCLike.one_re] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).1 h2.symm
  constructor
  · intro h0
    have h1 := mul_variance_le hR x₀ hM hτ h hπ hcov x
    rw [h0, inner_zero_right, zero_re] at h1
    have h2 : ‖(x : H) - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 = ‖(x : H)‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hΩ, mul_one, ← inner_conj_symm Ω,
        RCLike.conj_mul, RCLike.norm_conj]
      norm_cast
      ring
    have h3 : ‖(x : H) - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 ≤ 0 := by
      rw [h2]
      exact nonpos_of_mul_nonpos_right h1 h.pos
    have h4 := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h3 (sq_nonneg _))))
    exact Submodule.mem_span_singleton.2 ⟨_, h4.symm⟩
  · intro hx
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 hx
    have h1 : ∀ t, U t (x : H) = x := fun t => by
      have h2 := hcov t 1
      rw [map_one, map_one, map_one, one_apply_eq_self] at h2
      rw [← hz, map_smul, h2]
    have h2 := UnitaryGroup.hasDerivAt_generator x
    simp only [h1] at h2
    exact (smul_eq_zero.1 (h2.unique (hasDerivAt_const _ _))).resolve_left I_ne_zero

end Checks.Quantum
