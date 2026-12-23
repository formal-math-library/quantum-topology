/-
The integral of a four-form with a cubic transition form over a bounding manifold.
-/
import Canon.Lemmas.Bordism.P1.FundamentalChain
import Canon.Lemmas.Gauge.CheegerChernSimons.OverlapPeriod

/-!
# Integrality over a bounding four-manifold

Two open sets cover a four-manifold `W` with boundary, and a map `g` of their intersection to
`SL(n, ℂ)` is given.  The integral over `W` of the form `d (Φ(l) trace (g⁻¹ dg)³)`, for a function
`l` which goes from zero to one between the two sets, is an integral multiple of
`24π² (Φ(1) - Φ(0))`.

## Main results

* `BordismB.Bounding.exists_int_integral_eq`.
-/

open TopologicalSpace Set Filter Manifold
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BordismB.Bounding

variable {n : ℕ} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {o : Manifold.Orientation (𝓡 3) P} (W : Bounding (𝓡 3) P o)
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))]

/-- **Integrality.**  Let the open sets `O` and `O'` cover the bounding manifold `W`, `g` map their
intersection `U` to `SL(n, ℂ)`, and `l` be a function which is zero near the boundary and near the
points off `O'`, and one near the points off `O`.  A four-form which is `d (Φ(l) trace (g⁻¹ dg)³)`
on `U` and zero off `U` has the integral `24π² k (Φ(1) - Φ(0))`, for an integer `k`. -/
theorem exists_int_integral_eq {O O' U : Opens W.carrier} (hcov : (O : Set W.carrier) ∪ O' = univ)
    (hU : O ⊓ O' = U)
    (g : Gauge.GaugeTransformation ((𝓡∂ 1).prod (𝓡 3)) U (Gauge.specialLinearMker n))
    (hb : ((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier ⊆ O)
    {l : W.carrier → ℝ} (hl : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ l)
    (hl0 : ∀ x ∉ O', ∀ᶠ y in 𝓝 x, l y = 0) (hl1 : ∀ x ∉ O, ∀ᶠ y in 𝓝 x, l y = 1)
    (hlb : ∀ x ∈ ((𝓡∂ 1).prod (𝓡 3)).boundary W.carrier, ∀ᶠ y in 𝓝 x, l y = 0)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    {η : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x [⋀^Fin 4]→L[ℝ] ℝ}
    (hη : IsSmoothForm ((𝓡∂ 1).prod (𝓡 3)) η)
    (h : ∀ x : U, pullback ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) (Subtype.val : U → W.carrier)
        η x =
      extDeriv ((𝓡∂ 1).prod (𝓡 3))
        (fun y : U => Φ (l y) • Gauge.realCubicForm Complex.reCLM g y) x)
    (h0 : ∀ x ∉ U, η x = 0) :
    ∃ k : ℤ, integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation η =
      k * ((Φ 1 - Φ 0) * (24 * π ^ 2)) := by
  obtain ⟨c, hc, hint⟩ := W.exists_fundamentalChain
  rw [hint η hη fun x hx => ?_]
  · exact Gauge.exists_int_chainIntegral_eq hcov hU g hb hc hl hl0 hl1 hlb hΦ hη
      (form_eq_zero_of_finrank_lt (by simp) _) h h0
  · filter_upwards [(hlb x hx).eventually_nhds] with y hy
    by_cases hyU : y ∈ U
    · have h1 := h ⟨y, hyU⟩
      rw [pullback_subtypeVal_apply, extDeriv_congr_of_eventuallyEq
        (η' := Φ 0 • Gauge.realCubicForm Complex.reCLM g) ?_, Manifold.extDeriv_smul,
        Gauge.extDeriv_realCubicForm, smul_zero] at h1
      · exact h1
      · filter_upwards [continuous_subtype_val.continuousAt.eventually hy] with z hz
        rw [hz]
        rfl
    · exact h0 y hyU

end BordismB.Bounding

end
