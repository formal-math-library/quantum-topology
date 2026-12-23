/-
Generic paths: a smooth path with prescribed ends that never meets countably many moving points.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Generic paths

In a real vector space of finite dimension at least two, a differentiable curve is a null set.
Hence countably many differentiable curves miss a dense set of vectors, and a path can be moved
off countably many moving points by a small multiple of one generic vector, without moving its
ends: for a path `c` and moving points `β i` on `[a, b]`, the path
`t ↦ c t + ((t - a) * (b - t)) • v` meets `β i` at a time `t` of the open interval exactly when
`v` is the point `((t - a) * (b - t))⁻¹ • (β i t - c t)` of a differentiable curve.

## Main statements

* `GenericPath.addHaar_image_eq_zero`: a differentiable curve is a null set.
* `GenericPath.exists_dist_lt_forall_ne`: near every vector there is one that lies on none of
  countably many differentiable curves.
* `GenericPath.exists_contDiff_path_forall_ne`: a smooth path that does not meet countably many
  moving points at its ends is as near as wanted to a smooth path with the same ends that never
  meets them.
* `GenericPath.exists_contDiff_path_forall_ne_of_ends`: a smooth path from `c₀` to `c₁` on
  `[0, 1]` that never meets countably many moving points away from `c₀` at time `0` and from
  `c₁` at time `1`.
-/

open Set MeasureTheory Topology
open scoped ContDiff

namespace GenericPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A differentiable curve in a real vector space of finite dimension at least two is a null
set. -/
theorem addHaar_image_eq_zero [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hE : 2 ≤ Module.finrank ℝ E) {γ : ℝ → E} {s : Set ℝ}
    (hγ : DifferentiableOn ℝ γ s) : μ (γ '' s) = 0 := by
  obtain ⟨e, he⟩ : ∃ e : E, e ≠ 0 := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact exists_ne 0
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) he
  have hD : μ ((ℝ ∙ e : Submodule ℝ E) : Set E) = 0 := by
    refine Measure.addHaar_submodule μ _ fun htop => ?_
    have h₁ : Module.finrank ℝ (ℝ ∙ e) = 1 := finrank_span_singleton he
    rw [htop, finrank_top] at h₁
    omega
  have hs' : μ {x | x ∈ (ℝ ∙ e : Submodule ℝ E) ∧ ℓ x ∈ s} = 0 :=
    measure_mono_null (fun x hx => hx.1) hD
  have hf : DifferentiableOn ℝ (γ ∘ ℓ) {x | x ∈ (ℝ ∙ e : Submodule ℝ E) ∧ ℓ x ∈ s} :=
    hγ.comp ℓ.differentiableOn fun x hx => hx.2
  have himg : γ '' s = (γ ∘ ℓ) '' {x | x ∈ (ℝ ∙ e : Submodule ℝ E) ∧ ℓ x ∈ s} := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨t • e, ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e), ?_⟩, ?_⟩
      · simpa [hℓ] using ht
      · simp [hℓ]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ℓ x, hx.2, rfl⟩
  rw [himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ hf hs'

/-- In a real vector space of finite dimension at least two, near every vector there is one
that lies on none of countably many differentiable curves. -/
theorem exists_dist_lt_forall_ne (hE : 2 ≤ Module.finrank ℝ E) {ι : Type*} [Countable ι]
    {γ : ι → ℝ → E} {s : ι → Set ℝ} (hγ : ∀ i, DifferentiableOn ℝ (γ i) (s i)) (v₀ : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ v : E, dist v v₀ < ε ∧ ∀ i, ∀ t ∈ s i, γ i t ≠ v := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hB : (Measure.addHaar : Measure E) (⋃ i, γ i '' s i) = 0 :=
    measure_iUnion_null fun i => addHaar_image_eq_zero _ hE (hγ i)
  have hdense : Dense {v : E | v ∉ ⋃ i, γ i '' s i} :=
    Measure.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hB)
  obtain ⟨v, hv, hvε⟩ := hdense.exists_dist_lt v₀ hε
  exact ⟨v, by rwa [dist_comm], fun i t ht h => hv (mem_iUnion.2 ⟨i, t, ht, h⟩)⟩

/-- A path can be moved off countably many moving points, at all times strictly between `a`
and `b`, by a small multiple of one vector times `(t - a) * (b - t)`. -/
theorem exists_norm_lt_forall_add_smul_ne (hE : 2 ≤ Module.finrank ℝ E) {ι : Type*}
    [Countable ι] {a b : ℝ} {β : ι → ℝ → E} {c : ℝ → E}
    (hβ : ∀ i, DifferentiableOn ℝ (β i) (Ioo a b)) (hc : DifferentiableOn ℝ c (Ioo a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i, ∀ t ∈ Ioo a b, c t + ((t - a) * (b - t)) • v ≠ β i t := by
  have hφ : ∀ t ∈ Ioo a b, (t - a) * (b - t) ≠ 0 := fun t ht =>
    (mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2)).ne'
  have hγ : ∀ i, DifferentiableOn ℝ (fun t => ((t - a) * (b - t))⁻¹ • (β i t - c t))
      (Ioo a b) := fun i =>
    (DifferentiableOn.inv (by fun_prop) hφ).smul ((hβ i).sub hc)
  obtain ⟨v, hv, hne⟩ := exists_dist_lt_forall_ne hE hγ 0 hε
  refine ⟨v, by simpa using hv, fun i t ht h => hne i t ht ?_⟩
  rw [← h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hφ t ht), one_smul]

/-- **A generic path.**  In a real vector space of finite dimension at least two, let `c` be a
smooth path and `β i` countably many moving points, differentiable in the time between `a` and
`b`, none of which is met by `c` at the times `a` and `b`.  Then there is a smooth path with the
values of `c` at `a` and `b`, as near to `c` on `[a, b]` as wanted, that meets none of the moving
points at any time of `[a, b]`. -/
theorem exists_contDiff_path_forall_ne (hE : 2 ≤ Module.finrank ℝ E) {ι : Type*} [Countable ι]
    {a b : ℝ} {β : ι → ℝ → E} {c : ℝ → E} (hβ : ∀ i, DifferentiableOn ℝ (β i) (Ioo a b))
    (hc : ContDiff ℝ ∞ c) (ha : ∀ i, β i a ≠ c a) (hb : ∀ i, β i b ≠ c b) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ c' : ℝ → E, ContDiff ℝ ∞ c' ∧ c' a = c a ∧ c' b = c b ∧
      (∀ t ∈ Icc a b, ‖c' t - c t‖ < ε) ∧ ∀ i, ∀ t ∈ Icc a b, c' t ≠ β i t := by
  have hM : 0 < (b - a) ^ 2 + 1 := by positivity
  obtain ⟨v, hv, hne⟩ := exists_norm_lt_forall_add_smul_ne hE hβ
    (hc.differentiable (by simp)).differentiableOn (div_pos hε hM)
  refine ⟨fun t => c t + ((t - a) * (b - t)) • v, ?_, by simp, by simp, fun t ht => ?_,
    fun i t ht => ?_⟩
  · fun_prop
  · have h₁ : 0 ≤ (t - a) * (b - t) := mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 ht.2)
    have h₂ : (t - a) * (b - t) ≤ (b - a) ^ 2 := by nlinarith [ht.1, ht.2]
    have h₃ : ‖v‖ * ((b - a) ^ 2 + 1) < ε := (lt_div_iff₀ hM).1 hv
    have h₄ : ‖c t + ((t - a) * (b - t)) • v - c t‖ = (t - a) * (b - t) * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h₁]
    rw [h₄]
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right h₂ (norm_nonneg v)]
  · rcases eq_or_lt_of_le ht.1 with rfl | hat
    · simpa using (ha i).symm
    rcases eq_or_lt_of_le ht.2 with rfl | htb
    · simpa using (hb i).symm
    exact hne i t ⟨hat, htb⟩

/-- A generic path between two points: in a real vector space of finite dimension at least two
there is a smooth path from `c₀` at time `0` to `c₁` at time `1` that, at every time of `[0, 1]`,
meets none of countably many moving points, differentiable in the time between `0` and `1`,
which are away from `c₀` at time `0` and from `c₁` at time `1`. -/
theorem exists_contDiff_path_forall_ne_of_ends (hE : 2 ≤ Module.finrank ℝ E) {ι : Type*}
    [Countable ι] (β : ι → ℝ → E) (hβ : ∀ i, DifferentiableOn ℝ (β i) (Ioo 0 1)) (c₀ c₁ : E)
    (h₀ : ∀ i, β i 0 ≠ c₀) (h₁ : ∀ i, β i 1 ≠ c₁) :
    ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧ c 0 = c₀ ∧ c 1 = c₁ ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ β i t := by
  obtain ⟨c, hc, hc0, hc1, -, hne⟩ := exists_contDiff_path_forall_ne hE (a := 0) (b := 1)
    (c := fun t => (1 - t) • c₀ + t • c₁) hβ (by fun_prop) (by simpa using h₀)
    (by simpa using h₁) one_pos
  exact ⟨c, hc, by simpa using hc0, by simpa using hc1, hne⟩

end GenericPath
