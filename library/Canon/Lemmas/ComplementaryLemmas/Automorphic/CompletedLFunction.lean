import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Completed L-functions as products of meromorphic functions

The product of the Gamma factor and the L-function of a Dirichlet character agrees with the
completed L-function off a discrete set: at the poles of the Gamma factor, where the L-function may
vanish, the product of the values means nothing.
-/

open Filter Topology Complex

namespace ComplementaryLemmas

/-- A property holds off a discrete closed set if and only if it holds near every point, the point
itself excepted. -/
theorem eventually_codiscrete_iff {p : ℂ → Prop} :
    (∀ᶠ s in codiscrete ℂ, p s) ↔ ∀ x, ∀ᶠ s in 𝓝[≠] x, p s := by
  simp only [Filter.Eventually, mem_codiscrete, disjoint_principal_right, compl_compl]

/-- A property that holds off a discrete closed set still does after the reflection `s ↦ 1 - s`. -/
theorem eventually_codiscrete_one_sub {p : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) :
    ∀ᶠ s in codiscrete ℂ, p (1 - s) := by
  rw [eventually_codiscrete_iff] at h ⊢
  intro x
  have ht : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] x) (𝓝[≠] (1 - x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.sub continuous_id).tendsto' x _ rfl |>.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun s hs h0 => hs (sub_right_injective h0))
  exact ht.eventually (h (1 - x))

/-- An entire function that is not identically zero has no zero off a discrete closed set. -/
theorem eventually_codiscrete_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x : ℂ}
    (hx : f x ≠ 0) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  have := (hf.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ
  exact this.preimage_zero_mem_codiscreteWithin hx trivial isConnected_univ

/-- `Γ_ℝ` takes the value zero, which Lean gives it at its poles, on a discrete closed set only. -/
theorem eventually_codiscrete_Gammaℝ_ne_zero : ∀ᶠ s in codiscrete ℂ, Gammaℝ s ≠ 0 :=
  (eventually_codiscrete_ne_zero differentiable_Gammaℝ_inv (x := 1)
    (by rw [Gammaℝ_one]; norm_num)).mono fun _ hs h0 => hs (by rw [h0, inv_zero])

/-- `Γ_ℝ(s) ζ(s) = Λ(s)` as meromorphic functions. -/
theorem eventually_codiscrete_Gammaℝ_mul_riemannZeta :
    ∀ᶠ s in codiscrete ℂ, Gammaℝ s * riemannZeta s = completedRiemannZeta s := by
  filter_upwards [eventually_codiscrete_Gammaℝ_ne_zero,
    (Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with s hs h0
  rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hs]

theorem meromorphic_completedRiemannZeta : Meromorphic completedRiemannZeta := by
  intro x
  have h0 : MeromorphicAt completedRiemannZeta₀ x :=
    (differentiable_completedZeta₀.analyticAt x).meromorphicAt
  rw [funext completedRiemannZeta_eq]
  fun_prop

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

theorem eventually_codiscrete_gammaFactor_ne_zero :
    ∀ᶠ s in codiscrete ℂ, χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · simpa only [hχ.gammaFactor_def] using eventually_codiscrete_Gammaℝ_ne_zero
  · simp only [hχ.gammaFactor_def]
    refine (eventually_codiscrete_ne_zero (f := fun s => (Gammaℝ (s + 1))⁻¹)
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)) (x := 0)
      (by rw [zero_add, Gammaℝ_one]; norm_num)).mono fun _ hs h0 => hs (by rw [h0, inv_zero])

variable {χ} [NeZero N]

/-- The product of the Gamma factor and the L-function of a non-trivial Dirichlet character is its
completed L-function, as meromorphic functions. -/
theorem eventually_codiscrete_gammaFactor_mul_LFunction (hN : N ≠ 1) :
    ∀ᶠ s in codiscrete ℂ, χ.gammaFactor s * χ.LFunction s = χ.completedLFunction s := by
  filter_upwards [eventually_codiscrete_gammaFactor_ne_zero χ] with s hs
  rw [χ.LFunction_eq_completed_div_gammaFactor s (.inr hN), mul_div_cancel₀ _ hs]

end ComplementaryLemmas
