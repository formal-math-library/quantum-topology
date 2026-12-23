import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The inner product of stable functions on conjugacy classes

Let `π` map conjugacy classes to stable conjugacy classes, `n(δ)` the number of classes in `δ`, and
let the measures `dγ` on classes and `dδ` on stable classes satisfy
`∫ a(γ) dγ = ∫ ∑_{π(γ) = δ} a(γ) dδ`. Then the image of `dγ` is `n(δ) dδ`, and the inner product of
two functions that are constant on stable classes is `∫ n(δ) S(δ) conj S'(δ) dδ`: the number of
classes enters once, not squared.
-/

open MeasureTheory ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.StableWeight

variable {Γ Δ : Type*} [MeasurableSpace Γ] [MeasurableSpace Δ] {π : Γ → Δ} {ν : Measure Γ}
  {μ : Measure Δ} {n : Δ → ℕ}

/-- If an integral over the classes is the integral over the stable classes of the sum over the
classes in each, then the image of `dγ` is `n(δ) dδ`. -/
theorem map_eq_withDensity (hπ : Measurable π) (hn : ∀ δ, (π ⁻¹' {δ}).encard = n δ)
    (h : ∀ a : Γ → ENNReal, Measurable a →
      ∫⁻ γ, a γ ∂ν = ∫⁻ δ, ∑' γ : π ⁻¹' {δ}, a γ ∂μ) :
    ν.map π = μ.withDensity fun δ => (n δ : ENNReal) := by
  ext B hB
  rw [Measure.map_apply hπ hB, withDensity_apply _ hB, ← lintegral_indicator_one (hπ hB),
    h _ (measurable_one.indicator (hπ hB)), ← lintegral_indicator hB]
  refine lintegral_congr fun δ => ?_
  have he : ∀ γ : π ⁻¹' {δ}, (π ⁻¹' B).indicator (1 : Γ → ENNReal) γ = B.indicator 1 δ :=
    fun ⟨γ, hγ⟩ => by
      obtain rfl : π γ = δ := hγ
      rfl
  have hc : ENat.card (π ⁻¹' {δ}) = n δ := hn δ
  simp only [he, ENNReal.tsum_const, hc]
  by_cases hδ : δ ∈ B <;> simp [hδ]

/-- If the image of `dγ` under the map to stable classes is `n(δ) dδ`, then the inner product of two
stable functions over the classes is their integral over the stable classes with weight `n(δ)`. -/
theorem integral_comp_eq (hπ : Measurable π) (hn : Measurable n)
    (h : ν.map π = μ.withDensity fun δ => (n δ : ENNReal)) {S S' : Δ → ℂ}
    (hS : Measurable S) (hS' : Measurable S') :
    ∫ γ, S (π γ) * conj (S' (π γ)) ∂ν = ∫ δ, (n δ : ℂ) * (S δ * conj (S' δ)) ∂μ := by
  have hm : Measurable fun δ => S δ * conj (S' δ) :=
    hS.mul (Complex.continuous_conj.measurable.comp hS')
  have hn' : Measurable fun δ => (n δ : ENNReal) := measurable_from_nat.comp hn
  rw [← integral_map hπ.aemeasurable hm.aestronglyMeasurable (f := fun δ => S δ * conj (S' δ)), h,
    integral_withDensity_eq_integral_toReal_smul hn'
      (Filter.Eventually.of_forall fun δ => ENNReal.natCast_lt_top (n δ))]
  simp

/-- The weights `n(δ)` and `n(δ)²` differ: for stable classes of one and two classes, as those of
the rotations of a triangle up to inversion, the functions `(1, 1)` and `(2, -1)` are orthogonal for
the weight `n(δ)` and not for `n(δ)²`. -/
theorem sum_weight_eq_zero :
    ∑ δ, (![1, 2] δ : ℂ) * (![1, 1] δ * conj (![2, -1] δ)) = 0 ∧
      ∑ δ, (![1, 2] δ : ℂ) ^ 2 * (![1, 1] δ * conj (![2, -1] δ)) ≠ 0 := by
  have h : conj (2 : ℂ) = 2 := map_ofNat _ 2
  norm_num [Fin.sum_univ_two, h]

end ComplementaryLemmas.StableWeight
