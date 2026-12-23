/-
Ratios of linear forms on projective space.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Projective

/-!
# Affine coordinates given by ratios of linear forms

Where a linear form does not vanish, ratios of linear forms to it are regular: together with the
zeros of the form, the preimage of a closed set of affine space is closed in projective space.

## Main results

* `AffineVariety.isClosed_setOf_ne_zero_imp_ratio_mem`: that closedness.
-/

open MvPolynomial

namespace AffineVariety

attribute [local instance] zariskiTopology projectiveTopology

variable {k : Type*} [Field k] {σ τ : Type*}

/-- An equation in ratios is a polynomial equation after clearing the denominator. -/
theorem exists_eval_eq_pow_mul_eval_ratio (ℓ₀ : MvPolynomial σ k) (ℓ : τ → MvPolynomial σ k)
    (f : MvPolynomial τ k) :
    ∃ (m : ℕ) (G : MvPolynomial σ k), ∀ v : σ → k, eval v ℓ₀ ≠ 0 →
      eval v G = eval v ℓ₀ ^ m * eval (fun t => eval v (ℓ t) / eval v ℓ₀) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m, G, hG⟩ := hp
    obtain ⟨m', G', hG'⟩ := hq
    refine ⟨m + m', ℓ₀ ^ m' * G + ℓ₀ ^ m * G', fun v hv => ?_⟩
    simp only [map_add, map_mul, map_pow, hG v hv, hG' v hv]
    ring
  | mul_X p t hp =>
    obtain ⟨m, G, hG⟩ := hp
    refine ⟨m + 1, G * ℓ t, fun v hv => ?_⟩
    simp only [map_mul, eval_X, hG v hv]
    field_simp
    ring

/-- Where a linear form does not vanish, ratios to it pull closed sets back to closed sets. -/
theorem isClosed_setOf_ne_zero_imp_ratio_mem {ℓ₀ : MvPolynomial σ k}
    {ℓ : τ → MvPolynomial σ k} (h₀ : ℓ₀.IsHomogeneous 1) (h : ∀ t, (ℓ t).IsHomogeneous 1)
    {Z : Set (τ → k)} (hZ : IsClosed Z) :
    IsClosed {p : Projectivization k (σ → k) | eval p.rep ℓ₀ ≠ 0 →
      (fun t => eval p.rep (ℓ t) / eval p.rep ℓ₀) ∈ Z} := by
  obtain ⟨S, rfl⟩ := (isClosed_iff_isAlgebraicSet _).1 hZ
  refine isClosed_pointsOf (C := {v | eval v ℓ₀ ≠ 0 →
    ∀ f ∈ S, eval (fun t => eval v (ℓ t) / eval v ℓ₀) f = 0}) ?_ ?_
  · have heq : {v : σ → k | eval v ℓ₀ ≠ 0 →
        ∀ f ∈ S, eval (fun t => eval v (ℓ t) / eval v ℓ₀) f = 0} =
        ⋂ f ∈ S, {v | eval v ℓ₀ ≠ 0 → eval (fun t => eval v (ℓ t) / eval v ℓ₀) f = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h f hf hv => h hv f hf, fun h hv f hf => h f hf hv⟩
    rw [heq]
    refine isClosed_biInter fun f _ => ?_
    obtain ⟨m, G, hG⟩ := exists_eval_eq_pow_mul_eval_ratio ℓ₀ ℓ f
    convert isClosed_setOf_eval_eq_zero (ℓ₀ * G) using 1
    ext v
    rcases eq_or_ne (eval v ℓ₀) 0 with hv | hv <;> simp [hv, hG v]
  · intro t v hv hne
    rw [eval_smul_of_isHomogeneous h₀, pow_one, mul_ne_zero_iff] at hne
    simpa [eval_smul_of_isHomogeneous h₀, fun s => eval_smul_of_isHomogeneous (h s),
      mul_div_mul_left _ _ hne.1] using hv hne.2

end AffineVariety
