import Canon.Lemmas.ComplementaryLemmas.Automorphic.NormComparison
import Canon.Lemmas.ComplementaryLemmas.Automorphic.StandardNorm
import Canon.NumberTheory.Automorphic.AutomorphicRepresentation

/-!
# Norms on linear groups

A group with a closed embedding in `GL_n(ℂ)` whose image is stable under the conjugate transpose has
a norm in the sense of `AutomorphicForm.IsNorm`, for each subgroup of unitary elements. In
particular `GL_n(ℝ)` has one for the orthogonal group. On `ℝˣ` and `ℂˣ` any two norms are
comparable, so all of them give the same functions of moderate growth.

## Main results

* `ComplementaryLemmas.isNorm_doubledRep`: the norm of a linear group.
* `ComplementaryLemmas.isNorm_generalLinearGroup`: the norm `(Σ g_{ij}² + Σ (g⁻¹)_{ij}²)^{1/2}` on
  `GL_n(ℝ)`.
* `ComplementaryLemmas.exists_isNorm_le_mul_pow`: two norms on `ℝˣ` or `ℂˣ` are comparable.
* `ComplementaryLemmas.isSlowlyIncreasing_of_isNorm`: the functions of moderate growth do not depend on the
  norm.
-/

open AutomorphicForm Set
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}

/-- A norm takes no negative value. -/
theorem isNorm_nonneg {ht : G → ℝ} (h : IsNorm K ht) (g : G) : 0 ≤ ht g := by
  obtain ⟨n, σ, -, -, -, -, -, h⟩ := h
  rw [h]
  exact Real.sqrt_nonneg _

/-- Two norms on a `σ`-compact group are dominated by a third one, which is at least `1`. -/
theorem exists_isNorm_ge [IsTopologicalGroup G] [SigmaCompactSpace G] {ht₁ ht₂ : G → ℝ}
    (h₁ : IsNorm K ht₁) (h₂ : IsNorm K ht₂) :
    ∃ ht, IsNorm K ht ∧ ∀ g, ht₁ g ≤ ht g ∧ ht₂ g ≤ ht g ∧ 1 ≤ ht g := by
  obtain ⟨m, σ, hσ, hσk, hσc, hσs, hσu, hσt⟩ := h₁
  obtain ⟨n, τ, hτ, -, -, hτs, hτu, hτt⟩ := h₂
  let ρ := blockSum σ (blockSum τ (1 : G →* GL (Fin 1) ℂ))
  have hτ1 : Continuous (blockSum τ (1 : G →* GL (Fin 1) ℂ)) :=
    continuous_blockSum hτ continuous_const
  refine ⟨fun g => traceNorm (ρ g).1, ⟨_, ρ,
    continuous_blockSum hσ hτ1, ?_, isClosed_range_blockSum hσ hτ1 hσk.isCompact hσc,
    isSemisimpleRepresentation_blockSum hσs (isSemisimpleRepresentation_blockSum hτs
      isSemisimpleRepresentation_matrixRep_one), fun k hk => blockSum_mem_unitaryGroup (hσu k hk)
      (blockSum_mem_unitaryGroup (hτu k hk) (one_mem _)), fun g => rfl⟩, fun g => ?_⟩
  · rw [ker_blockSum]
    exact hσk.subset Set.inter_subset_left
  · have h0 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ (Matrix.trace (Aᴴ * A)).re := by
      rw [re_trace_conjTranspose_mul_self]
      positivity
    have h1 : (Matrix.trace (((1 : G →* GL (Fin 1) ℂ) g).1ᴴ *
        ((1 : G →* GL (Fin 1) ℂ) g).1)).re = 1 := by simp
    have h2 : (Matrix.trace ((ρ g).1ᴴ * (ρ g).1)).re = (Matrix.trace ((σ g).1ᴴ * (σ g).1)).re +
        ((Matrix.trace ((τ g).1ᴴ * (τ g).1)).re + 1) := by
      rw [re_trace_blockSum, re_trace_blockSum, h1]
    simp only [traceNorm, hσt, hτt, h2]
    have h3 := h0 (σ g).1
    have h4 := h0 (τ g).1
    exact ⟨Real.sqrt_le_sqrt (by linarith), Real.sqrt_le_sqrt (by linarith),
      Real.one_le_sqrt.2 (by linarith)⟩

/-- A linear group with closed image, stable under the conjugate transpose, has a norm. -/
theorem isNorm_doubledRep {σ : G →* GL (Fin n) ℂ} (hσ : Continuous σ)
    (hk : (σ.ker : Set G).Finite) (hc : IsClosed (range σ)) {s : G → G}
    (hs : ∀ g, σ (s g) = star (σ g))
    (hK : ∀ k ∈ K, (σ k : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsNorm K fun g => traceNorm (doubledRep σ g).1 :=
  ⟨_, doubledRep σ, continuous_doubledRep hσ, by rwa [ker_doubledRep],
    isClosed_range_doubledRep hc, isSemisimpleRepresentation_doubledRep σ s hs,
    fun k hk => doubledRep_mem_unitaryGroup σ (hK k hk), fun _ => rfl⟩

/-- The norm `(Σ g_{ij}² + Σ (g⁻¹)_{ij}²)^{1/2}` on `GL_n(ℝ)`, for each group of orthogonal
matrices. -/
theorem isNorm_generalLinearGroup {K : Subgroup (GL (Fin n) ℝ)}
    (hK : ∀ k ∈ K, (k : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    IsNorm K fun g => √(∑ j, ∑ i, g.1 i j ^ 2 + ∑ j, ∑ i, g⁻¹.1 i j ^ 2) := by
  have h := isNorm_doubledRep (K := K) (s := star)
    (isClosedEmbedding_map_ofRealHom (n := n)).continuous (by
      rw [(MonoidHom.ker_eq_bot_iff _).2 isClosedEmbedding_map_ofRealHom.injective]
      exact Set.finite_singleton 1)
    isClosedEmbedding_map_ofRealHom.isClosed_range map_ofRealHom_star
    fun k hk => map_ofRealHom_mem_unitaryGroup (hK k hk)
  have h1 (g : GL (Fin n) ℝ) (i j : Fin n) :
      ‖(Matrix.GeneralLinearGroup.map Complex.ofRealHom g).1 i j‖ ^ 2 = g.1 i j ^ 2 :=
    (congrArg (· ^ 2) (Complex.norm_real _)).trans (sq_abs _)
  simp only [traceNorm, re_trace_doubledRep, h1] at h
  exact h

/-- On `ℝˣ` and `ℂˣ` two norms are comparable: the first is at most a multiple of a power of the
second. -/
theorem exists_isNorm_le_mul_pow {𝕜 : Type*} [RCLike 𝕜] {K K' : Subgroup 𝕜ˣ} {ht₁ ht₂ : 𝕜ˣ → ℝ}
    (h₁ : IsNorm K ht₁) (h₂ : IsNorm K' ht₂) :
    ∃ (C : ℝ) (N : ℕ), ∀ x, ht₁ x ≤ C * ht₂ x ^ N := by
  obtain ⟨m, σ, hσ, -, -, -, -, hσt⟩ := h₁
  obtain ⟨n, τ, hτ, hk, hc, hs, -, hτt⟩ := h₂
  obtain ⟨C, N, h⟩ := exists_traceNorm_le_mul_pow_units hσ hτ hk.isCompact hc hs
  exact ⟨C, N, fun x => by rw [hσt, hτt]; exact h x⟩

/-- On `ℝˣ` and `ℂˣ` the functions of moderate growth do not depend on the norm. -/
theorem isSlowlyIncreasing_of_isNorm {𝕜 : Type*} [RCLike 𝕜] {K K' : Subgroup 𝕜ˣ}
    {ht₁ ht₂ : 𝕜ˣ → ℝ} (h₁ : IsNorm K ht₁) (h₂ : IsNorm K' ht₂) {φ : 𝕜ˣ → ℂ}
    (h : IsSlowlyIncreasing ht₁ φ) : IsSlowlyIncreasing ht₂ φ := fun y => by
  obtain ⟨C, N, hC⟩ := exists_isNorm_le_mul_pow h₁ h₂
  obtain ⟨C', N', hC'⟩ := h y
  refine ⟨|C'| * C ^ N', N * N', fun x => (hC' x).trans ?_⟩
  have h0 : 0 ≤ ht₁ x := isNorm_nonneg h₁ x
  calc C' * ht₁ x ^ N' ≤ |C'| * (C * ht₂ x ^ N) ^ N' :=
        mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0 (hC x) N') (pow_nonneg h0 _) (abs_nonneg _)
    _ = |C'| * C ^ N' * ht₂ x ^ (N * N') := by rw [mul_pow, pow_mul, mul_assoc]

end ComplementaryLemmas
