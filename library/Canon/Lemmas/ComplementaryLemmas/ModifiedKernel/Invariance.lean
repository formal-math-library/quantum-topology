/-
The integrals in the modified kernel of the trace formula do not depend on the representatives.
-/
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Invariance of the summands of the modified kernel

For an element `γ` of a Levi subgroup with semisimple part `σ`, the modified kernel of the trace
formula sums the integrals `∫ f (x⁻¹ η⁻¹ γ n η y) dn` over the classes `η` in `N(ℚ)_σ \ N(ℚ)`, where
`n` runs through the elements of the unipotent radical that commute with `σ`.  The integral depends
only on the class of `η`: for `c` in `N(ℚ)_σ` the element `γ⁻¹ c⁻¹ γ` lies in the unipotent radical
and commutes with `σ` too, and the measure is invariant under translations from both sides.  No
condition on `f` is needed.

## Main results

* `ComplementaryLemmas.ModifiedKernel.integral_translate`: the translations.
* `ComplementaryLemmas.ModifiedKernel.integral_mul_left`: the independence of the representative.
-/

namespace ComplementaryLemmas.ModifiedKernel

open MeasureTheory

variable {G : Type*} [Group G] [MeasurableSpace G] {N : Subgroup G} [MeasurableMul N]

/-- An integral over the elements that commute with `σ` does not change under translations by such
elements. -/
theorem integral_translate {σ : G} {μ : Measure N}
    (hl : ∀ a : N, Commute (a : G) σ → μ.map (a * ·) = μ)
    (hr : ∀ a : N, Commute (a : G) σ → μ.map (· * a) = μ) {a b : N} (ha : Commute (a : G) σ)
    (hb : Commute (b : G) σ) (φ : N → ℂ) : ∫ n, φ (a * n * b) ∂μ = ∫ n, φ n ∂μ := by
  have h1 := integral_map_equiv (μ := μ) (MeasurableEquiv.mulLeft a) fun n => φ (n * b)
  have h2 := integral_map_equiv (μ := μ) (MeasurableEquiv.mulRight b) φ
  rw [MeasurableEquiv.coe_mulLeft, hl a ha] at h1
  rw [MeasurableEquiv.coe_mulRight, hr b hb] at h2
  exact h1.symm.trans h2.symm

/-- For `γ` that normalises `N` and commutes with `σ`, the integral of `f (x⁻¹ η⁻¹ γ n η y)` over
the elements `n` of `N` that commute with `σ` depends only on the class of `η` for the subgroup of
the elements `c` that commute with `σ`. -/
theorem integral_mul_left {Nℚ : Subgroup G} (hle : Nℚ ≤ N) {γ σ : G} (hσ : Commute γ σ)
    (hγ : ∀ n ∈ N, γ⁻¹ * n * γ ∈ N) {μ : Measure N}
    (hl : ∀ a : N, Commute (a : G) σ → μ.map (a * ·) = μ)
    (hr : ∀ a : N, Commute (a : G) σ → μ.map (· * a) = μ) (f : G → ℂ) (x y : G) (c η : Nℚ)
    (hc : Commute (c : G) σ) :
    ∫ n : N, f (x⁻¹ * ((c * η : Nℚ) : G)⁻¹ * γ * n * (c * η : Nℚ) * y) ∂μ =
      ∫ n : N, f (x⁻¹ * (η : G)⁻¹ * γ * n * η * y) ∂μ := by
  have ha : Commute (γ⁻¹ * (c : G)⁻¹ * γ) σ :=
    (hσ.inv_left.mul_left hc.inv_left).mul_left hσ
  have h := integral_translate hl hr (a := ⟨γ⁻¹ * (c : G)⁻¹ * γ, hγ _ (N.inv_mem (hle c.2))⟩)
    (b := ⟨c, hle c.2⟩) ha hc fun n => f (x⁻¹ * (η : G)⁻¹ * γ * n * η * y)
  rw [← h]
  congr 1
  ext n
  congr 1
  simp only [Subgroup.coe_mul]
  group

end ComplementaryLemmas.ModifiedKernel
