import Canon.Lemmas.LatticeDynamics.MinMax
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Quantum.HallConductance

/-!
# A unique ground state with a gap

Hastings and Michalakis assume that a Hamiltonian has a unique normalised ground state `ψ` and a
spectral gap to the first excited state, and they work with the projector `|ψ⟩⟨ψ|`.  This is
`Quantum.HasGappedUniqueGround`, which is said with the dimension of the lowest eigenspace and
with the other eigenvalues.

## Main results

* `Checks.GappedGround.hasGappedUniqueGround_iff`: every state orthogonal to `ψ` has at least the
  gap more energy than `ψ`.
* `Checks.GappedGround.exists_groundState`: the ground state is unique up to a phase, and the
  ground space projection is its projector.
-/

open Module Quantum
open scoped InnerProductSpace

namespace Checks.GappedGround

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} {Δ : ℝ}

/-- A Hamiltonian with a gapped unique ground state is Hermitian. -/
theorem isSelfAdjoint (h : HasGappedUniqueGround H Δ) : IsSelfAdjoint H := by
  by_contra hn
  have h1 := h.2.1
  rw [groundSpace_of_not_isSelfAdjoint hn, finrank_bot] at h1
  exact zero_ne_one h1

/-- **The ground state is unique** up to a phase, and the projection onto the ground space is the
projector `|ψ⟩⟨ψ|`. -/
theorem exists_groundState (h : HasGappedUniqueGround H Δ) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ H ψ = (groundEnergy H : ℂ) • ψ ∧
      (∀ φ, ‖φ‖ = 1 → H φ = (groundEnergy H : ℂ) • φ → ∃ z : ℂ, ‖z‖ = 1 ∧ φ = z • ψ) ∧
      ∀ φ, (groundSpace H).starProjection φ = ⟪ψ, φ⟫_ℂ • ψ := by
  have hH := isSelfAdjoint h
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 h.2.1
  have hv0 : (v : EuclideanSpace ℂ ι) ≠ 0 := fun h0 => hv (Subtype.ext h0)
  have hn : ‖(v : EuclideanSpace ℂ ι)‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  set ψ : EuclideanSpace ℂ ι := ((‖(v : EuclideanSpace ℂ ι)‖⁻¹ : ℝ) : ℂ) • (v : EuclideanSpace ℂ ι)
    with hψ
  have hψ1 : ‖ψ‖ = 1 := by
    rw [hψ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have hmem : ψ ∈ groundSpace H := Submodule.smul_mem _ _ v.2
  have hall (φ : EuclideanSpace ℂ ι) (hφ : φ ∈ groundSpace H) : ∃ z : ℂ, φ = z • ψ := by
    obtain ⟨c, hc⟩ := hspan ⟨φ, hφ⟩
    refine ⟨c * (‖(v : EuclideanSpace ℂ ι)‖ : ℂ), ?_⟩
    have hc' : c • (v : EuclideanSpace ℂ ι) = φ := congrArg Subtype.val hc
    rw [hψ, smul_smul, mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one,
      mul_one, hc']
  refine ⟨ψ, hψ1, (mem_groundSpace_iff hH ψ).1 hmem, fun φ hφ hφ' => ?_, fun φ => ?_⟩
  · obtain ⟨z, rfl⟩ := hall φ ((mem_groundSpace_iff hH φ).2 hφ')
    exact ⟨z, by rwa [norm_smul, hψ1, mul_one] at hφ, rfl⟩
  · have hspan' : groundSpace H = ℂ ∙ ψ := le_antisymm
      (fun φ hφ => let ⟨z, hz⟩ := hall φ hφ; Submodule.mem_span_singleton.2 ⟨z, hz.symm⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
    simp only [hspan', Submodule.starProjection_unit_singleton ℂ hψ1]

/-- **A unique ground state with a gap**: there is a normalised eigenstate `ψ` of energy `E₀`, and
every state orthogonal to it has energy at least `E₀ + Δ`. -/
theorem hasGappedUniqueGround_iff : HasGappedUniqueGround H Δ ↔ 0 < Δ ∧ IsSelfAdjoint H ∧
    ∃ (E₀ : ℝ) (ψ : EuclideanSpace ℂ ι), ‖ψ‖ = 1 ∧ H ψ = (E₀ : ℂ) • ψ ∧
      ∀ φ, ⟪ψ, φ⟫_ℂ = 0 → (E₀ + Δ) * ‖φ‖ ^ 2 ≤ RCLike.re ⟪H φ, φ⟫_ℂ := by
  constructor
  · intro h
    have hH := isSelfAdjoint h
    obtain ⟨ψ, h1, hψ, huniq, -⟩ := exists_groundState h
    refine ⟨h.1, hH, groundEnergy H, ψ, h1, hψ, fun φ hφ => ?_⟩
    set b := hH.isSymmetric.eigenvectorBasis finrank_euclideanSpace with hb
    rw [← ContinuousLinearMap.coe_coe,
      LatticeDynamics.re_inner_apply_eq_sum hH.isSymmetric finrank_euclideanSpace,
      ← b.repr.norm_map φ, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : H (b j) = (hH.isSymmetric.eigenvalues finrank_euclideanSpace j : ℂ) • b j :=
      hH.isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace j
    by_cases he : hH.isSymmetric.eigenvalues finrank_euclideanSpace j = groundEnergy H
    · obtain ⟨z, -, hz⟩ := huniq (b j) (b.orthonormal.1 j) (he ▸ hj)
      rw [OrthonormalBasis.repr_apply_apply, hz, inner_smul_left, hφ]
      simp
    · refine mul_le_mul_of_nonneg_right (h.2.2 _ ?_ he) (sq_nonneg _)
      exact hH.isSymmetric.hasEigenvalue_eigenvalues finrank_euclideanSpace j
  · rintro ⟨hΔ, hH, E₀, ψ, h1, hψ, h⟩
    have hψ0 : ψ ≠ 0 := fun h0 => by simp [h0] at h1
    have horth {μ : ℝ} {v : EuclideanSpace ℂ ι} (hv : H v = (μ : ℂ) • v) (hv0 : v ≠ 0)
        (ho : ⟪ψ, v⟫_ℂ = 0) : E₀ + Δ ≤ μ := by
      have h2 := h v ho
      rw [hv, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K] at h2
      have h3 : RCLike.re ((μ : ℂ) * ((‖v‖ : ℝ) : ℂ) ^ 2) = μ * ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; exact Complex.ofReal_re _
      exact le_of_mul_le_mul_right (h2.trans h3.le) (by positivity)
    have hleast : IsLeast {μ : ℝ | Module.End.HasEigenvalue
        (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} E₀ := by
      refine ⟨Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 hψ, hψ0⟩, fun μ hμ => ?_⟩
      obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
      have hv' : H v = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
      by_cases hμ' : μ = E₀
      · exact hμ'.ge
      · refine (le_add_of_nonneg_right hΔ.le).trans (horth hv' hv0 ?_)
        have h2 : ⟪H ψ, v⟫_ℂ = ⟪ψ, H v⟫_ℂ := hH.isSymmetric ψ v
        rw [hψ, hv', inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero,
          ← sub_mul, mul_eq_zero, sub_eq_zero, Complex.ofReal_inj] at h2
        exact h2.resolve_left fun h3 => hμ' h3.symm
    have hspan : groundSpace H = ℂ ∙ ψ := by
      rw [groundSpace_eq_of_isLeast H hH E₀ hleast]
      refine le_antisymm (fun v hv => Submodule.mem_span_singleton.2 ⟨⟪ψ, v⟫_ℂ, ?_⟩)
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Module.End.mem_eigenspace_iff.2 hψ))
      have hv' : H v = (E₀ : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
      by_contra hne
      refine absurd (horth (μ := E₀) (v := v - ⟪ψ, v⟫_ℂ • ψ) ?_ (sub_ne_zero.2 (Ne.symm hne)) ?_)
        (by linarith)
      · rw [map_sub, map_smul, hv', hψ, smul_sub, smul_comm]
      · rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
        simp
    refine ⟨hΔ, by rw [hspan, finrank_span_singleton hψ0], fun μ hμ hne => ?_⟩
    rw [groundEnergy_eq_of_isLeast H E₀ hleast] at hne ⊢
    obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
    have hv' : H v = (μ : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv
    refine horth hv' hv0 ?_
    have h2 : ⟪H ψ, v⟫_ℂ = ⟪ψ, H v⟫_ℂ := hH.isSymmetric ψ v
    rw [hψ, hv', inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero,
      ← sub_mul, mul_eq_zero, sub_eq_zero, Complex.ofReal_inj] at h2
    exact h2.resolve_left fun h3 => hne h3.symm

end Checks.GappedGround
