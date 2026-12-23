/-
Functionals that are continuous for pointwise convergence with common bounds.
-/
import Canon.Lemmas.Analysis.OscillatoryIntegral.UniformDecay

/-!
# Continuity for pointwise convergence with common bounds

A functional on smooth functions that do not decay in all directions is not determined by its values
on Schwartz functions if it is only continuous for the seminorms.  It is so if it is continuous for
pointwise convergence of functions whose derivatives have common bounds: cut-offs with widening
supports give such sequences.

## Main definitions

* `OscillatoryIntegral.IsBoundedlyContinuous`

## Main results

* `OscillatoryIntegral.IsBoundedlyContinuous.tendsto_cutoff`
-/

open Filter Topology
open scoped ContDiff SchwartzMap

namespace OscillatoryIntegral

variable {V U V' U' F G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The functional `T` is continuous for pointwise convergence of smooth functions whose derivatives
have common bounds and decay, with common bounds, in the directions that `L` sees. -/
def IsBoundedlyContinuous (L : V → U) (T : (V → ℂ) → ℂ) : Prop :=
  ∀ (ψ : ℕ → V → ℂ) (ψ₀ : V → ℂ), (∀ j, ContDiff ℝ ∞ (ψ j)) →
    (∀ k p : ℕ, ∃ C : ℝ, ∀ j x, ‖L x‖ ^ k * ‖iteratedFDeriv ℝ p (ψ j) x‖ ≤ C) →
    (∀ x, Tendsto (fun j => ψ j x) atTop (𝓝 (ψ₀ x))) →
    Tendsto (fun j => T (ψ j)) atTop (𝓝 (T ψ₀))

namespace IsBoundedlyContinuous

variable {L : V → U} {T : (V → ℂ) → ℂ} (hT : IsBoundedlyContinuous L T)
include hT

/-- The push-forward of a functional. -/
theorem comp {L' : V' → U'} (A : V →L[ℝ] V') (hL : ∀ x, ‖L x‖ ≤ ‖L' (A x)‖) :
    IsBoundedlyContinuous L' fun ψ => T fun x => ψ (A x) := by
  refine fun ψ ψ₀ hψ hb hlim => hT (fun j x => ψ j (A x)) (fun x => ψ₀ (A x))
    (fun j => (hψ j).comp A.contDiff) (fun k p => ?_) fun x => hlim (A x)
  obtain ⟨C, hC⟩ := hb k p
  refine ⟨C * ‖A‖ ^ p, fun j x => ?_⟩
  rw [show (fun x => ψ j (A x)) = ψ j ∘ A from rfl,
    A.iteratedFDeriv_comp_right (hψ j) x (mod_cast le_top)]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hL x) k)
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC j (A x)) (by positivity)

/-- **Cut-offs with widening supports.** -/
theorem tendsto_cutoff (φ : 𝓢(F, ℂ)) (P : V →L[ℝ] F) (hL : ∀ x, ‖L x‖ ≤ ‖P x‖) {g : 𝓢(G, ℂ)}
    (hg : g 0 = 1) (M : V →L[ℝ] G) :
    Tendsto (fun j : ℕ => T fun x => φ (P x) * g ((1 / ((j : ℝ) + 1)) • M x)) atTop
      (𝓝 (T fun x => φ (P x))) := by
  have hM : ∀ j : ℕ, ‖(1 / ((j : ℝ) + 1)) • M‖ ≤ ‖M‖ := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg M)
      ((div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg j)))
  have h := (hasUniformDecay_schwartzMap (ι := ℕ) φ P).mul (hasUniformDecay_of_norm_le g hM)
    (fun x => by positivity) fun _ => zero_le_one
  refine hT _ _ h.contDiff (fun k p => ?_) fun x => ?_
  · obtain ⟨C, hC⟩ := h.bound p k
    refine ⟨C, fun j x => le_trans ?_ ((hC j x).trans_eq (by simp))⟩
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((hL x).trans (le_add_of_nonneg_left zero_le_one)) k) (norm_nonneg _)
  · have h1 : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) • M x) atTop (𝓝 0) := by
      rw [← zero_smul ℝ (M x)]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (M x)
    have h2 := ((g.continuous.tendsto 0).comp h1).const_mul (φ (P x))
    rwa [hg, mul_one] at h2

end IsBoundedlyContinuous

end OscillatoryIntegral
