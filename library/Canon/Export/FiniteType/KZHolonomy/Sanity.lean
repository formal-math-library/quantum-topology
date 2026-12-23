/-
Tests for the KZ holonomy at nilpotent arguments.
-/
import Canon.Export.FiniteType.KZHolonomy
import Canon.Lemmas.Kontsevich.Dilogarithm
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Module

/-!
# Tests for `Export.IsKZHolonomy`

The holonomy is unique when products of `a` and `b` of some length vanish, exchanging the two
arguments inverts it, it is `1` for commuting square-zero arguments, and it does not exist at
arguments that are not nilpotent.  For the elementary matrices `E₁₂`, `E₂₃` it is the source's
`1 - ζ(2) E₁₃`, which fixes the direction of the holonomy and the residue at `1`.
-/

noncomputable section

open Filter Set

open scoped Topology DualNumber

namespace Export

namespace KZHolonomyTest

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- For a square-zero argument `t ^ a = 1 + log t • a`. -/
theorem logPower_of_mul_self_eq_zero [Nontrivial A] {a : A} (ha : a * a = 0) (t : ℝ) :
    logPower a t = 1 + (Real.log t : ℂ) • a := by
  by_cases h0 : a = 0
  · simp [logPower, h0, nilpotencyClass_zero]
  have h2 : nilpotencyClass a = 2 := by
    rw [nilpotencyClass_eq_succ_iff]
    exact ⟨by rw [pow_two, ha], by rw [pow_one]; exact h0⟩
  simp [logPower, h2, Finset.sum_range_succ]

/-- Example. Two multiples of a square-zero element have the holonomy `1`: both normalised
solutions are `t ↦ 1 + (α log t + β log (1 - t)) ε`. -/
theorem isKZHolonomy_dualNumber (α β : ℂ) :
    IsKZHolonomy (α • (DualNumber.eps : ℂ[ε])) (β • (DualNumber.eps : ℂ[ε])) 1 := by
  have hz : ∀ x y : ℂ, (x • (DualNumber.eps : ℂ[ε])) * (y • (DualNumber.eps : ℂ[ε])) = 0 :=
    fun x y => by rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
  let G : ℝ → ℂ[ε] := fun t =>
    1 + (α * (Real.log t : ℂ) + β * (Real.log (1 - t) : ℂ)) • DualNumber.eps
  have hG : IsKZSolutionOnUnitInterval (α • DualNumber.eps) (β • DualNumber.eps) G := by
    intro t ht ℓ
    have d1 := ((Real.hasDerivAt_log ht.1.ne').ofReal_comp).const_mul α
    have d2 := (((Real.hasDerivAt_log (sub_pos.2 ht.2).ne').comp t
      ((hasDerivAt_id' t).const_sub 1)).ofReal_comp).const_mul β
    have hf : (fun s => ℓ (G s)) = fun s =>
        ℓ 1 + (α * (Real.log s : ℂ) + β * (Real.log (1 - s) : ℂ)) * ℓ DualNumber.eps := by
      funext s
      simp only [G, map_add, map_smul, smul_eq_mul]
    rw [hf]
    refine (((d1.add d2).mul_const _).const_add _).congr_deriv ?_
    have h1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have h2 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne)
    have h3 : (1 : ℂ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne')
    simp only [G, mul_add, mul_one, add_mul, smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_smul,
      smul_zero, add_zero, map_add, map_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hlp : ∀ (x : ℂ) (t : ℝ),
      logPower (-(x • (DualNumber.eps : ℂ[ε]))) t = 1 - ((Real.log t : ℂ) * x) • DualNumber.eps := by
    intro x t
    rw [logPower_of_mul_self_eq_zero (by rw [neg_mul_neg, hz]), smul_neg, smul_smul, ← sub_eq_add_neg]
  refine ⟨⟨2, by rw [pow_two, hz]⟩, ⟨2, by rw [pow_two, hz]⟩, G, G, hG, hG, fun ℓ => ?_,
    fun ℓ => ?_, fun t _ => (mul_one _).symm⟩
  · have e : ∀ t, ℓ (logPower (-(α • DualNumber.eps)) t * G t) =
        ℓ 1 + β * (Real.log (1 - t) : ℂ) * ℓ DualNumber.eps := by
      intro t
      simp only [hlp, G, mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm,
        DualNumber.eps_mul_eps, smul_zero, sub_zero, map_add, map_sub, map_smul, smul_eq_mul]
      ring
    simp only [e]
    have hc : ContinuousAt (fun t : ℝ => ℓ 1 + β * (Real.log (1 - t) : ℂ) * ℓ DualNumber.eps) 0 := by
      refine continuousAt_const.add ((continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.log ?_ ?_))).mul continuousAt_const)
      · exact continuousAt_const.sub continuousAt_id
      · norm_num
    simpa using (hc.tendsto).mono_left nhdsWithin_le_nhds
  · have e : ∀ t : ℝ, ℓ (logPower (-(β • DualNumber.eps)) (1 - t) * G t) =
        ℓ 1 + α * (Real.log t : ℂ) * ℓ DualNumber.eps := by
      intro t
      simp only [hlp, G, mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm,
        DualNumber.eps_mul_eps, smul_zero, sub_zero, map_add, map_sub, map_smul, smul_eq_mul]
      ring
    simp only [e]
    have hc : ContinuousAt (fun t : ℝ => ℓ 1 + α * (Real.log t : ℂ) * ℓ DualNumber.eps) 1 := by
      refine continuousAt_const.add ((continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.log ?_ ?_))).mul continuousAt_const)
      · exact continuousAt_id
      · norm_num
    simpa using (hc.tendsto).mono_left nhdsWithin_le_nhds

/-- Exchanging the two arguments inverts the holonomy. -/
theorem isKZHolonomy_swap {a b Φ Ψ : A} (h : IsKZHolonomy a b Φ) (hΦ : Φ * Ψ = 1) :
    IsKZHolonomy b a Ψ := by
  obtain ⟨ha, hb, G₀, G₁, h₀, h₁, l₀, l₁, e⟩ := h
  have hrefl : ∀ G, IsKZSolutionOnUnitInterval a b G →
      IsKZSolutionOnUnitInterval b a (fun t => G (1 - t)) := by
    intro G hG t ht ℓ
    have hm : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
    refine ((hG (1 - t) hm ℓ).scomp t ((hasDerivAt_id' t).const_sub 1)).congr_deriv ?_
    have h1 : ((t : ℂ) - 1)⁻¹ = -((1 - t : ℝ) : ℂ)⁻¹ := by
      push_cast
      rw [← inv_neg, neg_sub]
    have h2 : (((1 - t : ℝ) : ℂ) - 1)⁻¹ = -(t : ℂ)⁻¹ := by
      push_cast
      rw [← inv_neg]
      ring_nf
    rw [h1, h2, neg_one_smul, ← map_neg, ← neg_mul]
    congr 2
    module
  refine ⟨hb, ha, fun t => G₁ (1 - t), fun t => G₀ (1 - t), hrefl _ h₁, hrefl _ h₀,
    fun ℓ => ?_, fun ℓ => ?_, fun t ht => ?_⟩
  · have hs : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
        show 1 - t < 1 from sub_lt_self _ ht⟩
      exact ((continuous_const.sub continuous_id).tendsto' 0 1 (sub_zero 1)).mono_left
        nhdsWithin_le_nhds
    simpa [Function.comp_def] using (l₁ ℓ).comp hs
  · have hs : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
        show 0 < 1 - t from sub_pos.2 ht⟩
      exact ((continuous_const.sub continuous_id).tendsto' 1 0 (sub_self 1)).mono_left
        nhdsWithin_le_nhds
    simpa [Function.comp_def] using (l₀ ℓ).comp hs
  · show G₁ (1 - t) = G₀ (1 - t) * Ψ
    rw [e (1 - t) ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩, mul_assoc, hΦ, mul_one]

/-- Non-example. The arguments must be nilpotent. -/
theorem not_isKZHolonomy_one (Φ : ℂ) : ¬ IsKZHolonomy (1 : ℂ) 0 Φ :=
  fun h => not_isNilpotent_one h.1

/-- A solution that stays in the products of length at least `j` and tends to `0` at an end, up
to factors that are `1` modulo longer products, stays in the products of length `j + 1`. -/
theorem solution_mem_succ {a b : A} {D q : ℝ → A} (hD : IsKZSolutionOnUnitInterval a b D)
    {F : Filter ℝ} [F.NeBot] (hF : Ioo (0 : ℝ) 1 ∈ F) (j : ℕ)
    (hmem : ∀ t ∈ Ioo (0 : ℝ) 1, D t ∈ Submodule.span ℂ {a, b} ^ j * ⊤)
    (hq : ∀ t, ∀ x ∈ Submodule.span ℂ {a, b} ^ j * (⊤ : Submodule ℂ A),
      q t * x - x ∈ Submodule.span ℂ {a, b} ^ (j + 1) * ⊤)
    (hlim : ∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (q t * D t)) F (𝓝 0)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, D t ∈ Submodule.span ℂ {a, b} ^ (j + 1) * ⊤ := by
  intro t ht
  by_contra hne
  obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hne
  have hM : ∀ s, ∀ x ∈ Submodule.span ℂ {a, b} ^ j * (⊤ : Submodule ℂ A),
      ℓ (((s : ℂ)⁻¹ • a + ((s : ℂ) - 1)⁻¹ • b) * x) = 0 := fun s x hx => hker <| by
    rw [pow_succ', mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) hx
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hD s hs ℓ).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hD s hs ℓ).deriv, hM s _ (hmem s hs)]; rfl)
  have he : (fun s => ℓ (q s * D s)) =ᶠ[F] fun _ => c := eventually_of_mem hF fun s hs => by
    have h0 : ℓ (q s * D s - D s) = 0 := hker (hq s _ (hmem s hs))
    rw [map_sub, sub_eq_zero] at h0
    show ℓ (q s * D s) = c
    rw [h0, hc s hs]
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds ((hlim ℓ).congr' he)
  exact hℓ ((hc t ht).trans hc0)

/-- `t ^ c` acts as `1` modulo longer products for `c` in the span of the arguments. -/
theorem logPower_mul_sub_mem [Nontrivial A] {a b c : A} (hc : IsNilpotent c)
    (hcs : c ∈ Submodule.span ℂ {a, b}) (t : ℝ) (j : ℕ) :
    ∀ x ∈ Submodule.span ℂ {a, b} ^ j * (⊤ : Submodule ℂ A),
      logPower c t * x - x ∈ Submodule.span ℂ {a, b} ^ (j + 1) * ⊤ := by
  intro x hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pos_nilpotencyClass_iff.2 hc).ne'
  have : logPower c t * x - x =
      c * ∑ k ∈ Finset.range n,
        ((Real.log t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) • (c ^ k * x) := by
    rw [logPower, hn, Finset.sum_range_succ']
    simp [Finset.sum_mul, Finset.mul_sum, add_mul, pow_succ', mul_assoc]
  rw [this, pow_succ', mul_assoc]
  refine Submodule.mul_mem_mul hcs (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
  clear this hk
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h1 : c * (c ^ k * x) ∈ Submodule.span ℂ {a, b} ^ (j + 1) * (⊤ : Submodule ℂ A) := by
      rw [pow_succ' (Submodule.span ℂ {a, b}), mul_assoc]
      exact Submodule.mul_mem_mul hcs ih
    rw [← mul_assoc, ← pow_succ'] at h1
    rw [pow_succ (Submodule.span ℂ {a, b}), mul_assoc] at h1
    exact SetLike.le_def.1 (mul_le_mul_right le_top _) h1

/-- Uniqueness. When the products of `a` and `b` of length `n` vanish there is at most one
holonomy. -/
theorem isKZHolonomy_unique {a b Φ Ψ : A} {n : ℕ}
    (hn : Submodule.span ℂ {a, b} ^ n = (⊥ : Submodule ℂ A)) (h : IsKZHolonomy a b Φ)
    (h' : IsKZHolonomy a b Ψ) : Φ = Ψ := by
  nontriviality A
  obtain ⟨ha, hb, G₀, G₁, h₀, h₁, l₀, l₁, e⟩ := h
  obtain ⟨-, -, H₀, H₁, k₀, k₁, m₀, m₁, e'⟩ := h'
  have hsub : ∀ G H, IsKZSolutionOnUnitInterval a b G → IsKZSolutionOnUnitInterval a b H →
      IsKZSolutionOnUnitInterval a b (fun t => G t - H t) := by
    intro G H hG hH t ht ℓ
    simp only [map_sub, mul_sub]
    exact (hG t ht ℓ).sub (hH t ht ℓ)
  have hz : ∀ (F : Filter ℝ) [F.NeBot], Ioo (0 : ℝ) 1 ∈ F → ∀ (c : A), IsNilpotent c →
      c ∈ Submodule.span ℂ {a, b} → ∀ (p : ℝ → ℝ) (G H : ℝ → A),
      IsKZSolutionOnUnitInterval a b G → IsKZSolutionOnUnitInterval a b H →
      (∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (logPower c (p t) * G t)) F (𝓝 (ℓ 1))) →
      (∀ ℓ : Module.Dual ℂ A, Tendsto (fun t => ℓ (logPower c (p t) * H t)) F (𝓝 (ℓ 1))) →
      ∀ t ∈ Ioo (0 : ℝ) 1, G t = H t := by
    intro F _ hF c hc hcs p G H hG hH lG lH t ht
    suffices ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, G s - H s ∈ Submodule.span ℂ {a, b} ^ j * ⊤ by
      have h1 := this n t ht
      rw [hn, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero] at h1
      exact h1
    intro j
    induction j with
    | zero =>
      intro s _
      rw [pow_zero, one_mul]
      exact Submodule.mem_top
    | succ j ih =>
      refine solution_mem_succ (hsub G H hG hH) hF j ih
        (q := fun s => logPower c (p s)) (fun s => logPower_mul_sub_mem hc hcs (p s) j) fun ℓ => ?_
      simpa [mul_sub, map_sub] using (lG ℓ).sub (lH ℓ)
  have hI0 : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hI1 : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT one_pos
  have hmem : ∀ c ∈ ({a, b} : Set A), -c ∈ Submodule.span ℂ {a, b} := fun c hc =>
    Submodule.neg_mem _ (Submodule.subset_span hc)
  have e₀ := hz _ hI0 (-a) ha.neg (hmem a (by simp)) id G₀ H₀ h₀ k₀ l₀ m₀
  have e₁ := hz _ hI1 (-b) hb.neg (hmem b (by simp)) (fun t => 1 - t) G₁ H₁ h₁ k₁ l₁ m₁
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
  have hev : (fun t => (ℓ.comp (LinearMap.mulRight ℂ (Φ - Ψ))) (logPower (-b) (1 - t) * G₁ t))
      =ᶠ[𝓝[<] 1] fun _ => 0 := eventually_of_mem hI1 fun t ht => by
    have h1 : G₁ t * (Φ - Ψ) = 0 := by
      rw [mul_sub, ← e t ht, e₀ t ht, e' t ht, ← e₁ t ht, sub_self]
    simp [mul_assoc, h1]
  have := tendsto_nhds_unique tendsto_const_nhds
    ((l₁ (ℓ.comp (LinearMap.mulRight ℂ (Φ - Ψ)))).congr' hev)
  simpa using this.symm

/-- Non-example. For multiples of a square-zero element `1 + ε` is not the holonomy. -/
theorem not_isKZHolonomy_one_add_eps (α β : ℂ) :
    ¬ IsKZHolonomy (α • (DualNumber.eps : ℂ[ε])) (β • (DualNumber.eps : ℂ[ε]))
      (1 + DualNumber.eps) := by
  intro h
  have hn : Submodule.span ℂ {α • (DualNumber.eps : ℂ[ε]), β • DualNumber.eps} ^ 2 = ⊥ := by
    rw [pow_two, Submodule.span_mul_span, Submodule.span_eq_bot]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [DualNumber.eps_mul_eps]
  have e := isKZHolonomy_unique hn h (isKZHolonomy_dualNumber α β)
  simpa using congrArg TrivSqZeroExt.snd e

/-- A primitive of `log (1 - t) / t` that starts at `0` tends to `-π²/6` at `1`. -/
theorem exists_primitive_log_one_sub_div : ∃ f : ℝ → ℝ,
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (Real.log (1 - t) / t) t) ∧
      Tendsto f (𝓝[>] 0) (𝓝 0) ∧ Tendsto f (𝓝[<] 1) (𝓝 (-(Real.pi ^ 2 / 6))) := by
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (1 - u) / u) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      Kontsevich.integrableOn_log_one_sub_div
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hcont
  refine ⟨fun t => ∫ u in (0 : ℝ)..t, Real.log (1 - u) / u, fun t ht => ?_, ?_, ?_⟩
  · refine intervalIntegral.integral_hasDerivAt_right (hint.mono_set ?_) ?_ ?_
    · rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right ht.2.le
    · exact ((Real.measurable_log.comp (measurable_const.sub measurable_id)).div
        measurable_id).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact ((continuousAt_const.sub continuousAt_id).log (sub_pos.2 ht.2).ne').div
        continuousAt_id ht.1.ne'
  · simpa using ((hcont 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsGT zero_lt_one).ge
  · have h1 : ∫ u in (0 : ℝ)..1, Real.log (1 - u) / u = -(Real.pi ^ 2 / 6) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        Kontsevich.integral_log_one_sub_div]
    rw [← h1]
    exact ((hcont 1 (right_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto.mono_left
      (nhdsWithin_Ioo_eq_nhdsLT zero_lt_one).ge

/-- The product of the logarithms of `t` and of `1 - t` tends to `0` at `0`. -/
theorem tendsto_log_mul_log_one_sub :
    Tendsto (fun t : ℝ => Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_mul_log.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have h2 := (((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by simp)).tendsto_slope_zero_right
  have h3 : Tendsto (fun t : ℝ => t * Real.log t * (t⁻¹ * Real.log (1 - t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.mul h2
  refine h3.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
  have := ht.ne'
  field_simp

/-- Value. For `a² = b² = ba = 0` the holonomy is `1 - π²/6 • ab`: the source's coefficient `-ζ(2)`
of `ab`. -/
theorem isKZHolonomy_squareZero {a b : A} (haa : a * a = 0) (hbb : b * b = 0) (hba : b * a = 0) :
    IsKZHolonomy a b (1 + ((-(Real.pi ^ 2 / 6) : ℝ) : ℂ) • (a * b)) := by
  obtain ⟨f, hf, hf0, hf1⟩ := exists_primitive_log_one_sub_div
  have hac : a * (a * b) = 0 := by rw [← mul_assoc, haa, zero_mul]
  have hbc : b * (a * b) = 0 := by rw [← mul_assoc, hba, zero_mul]
  let G : ℝ → ℝ → A := fun k t => 1 + (Real.log t : ℂ) • a + (Real.log (1 - t) : ℂ) • b +
    ((f t + k : ℝ) : ℂ) • (a * b)
  have hG : ∀ k, IsKZSolutionOnUnitInterval a b (G k) := by
    intro k t ht ℓ
    have d1 := ((Real.hasDerivAt_log ht.1.ne').ofReal_comp).mul_const (ℓ a)
    have d2 := ((((hasDerivAt_id' t).const_sub 1).log (sub_pos.2 ht.2).ne').ofReal_comp).mul_const
      (ℓ b)
    have d3 := (((hf t ht).add_const k).ofReal_comp).mul_const (ℓ (a * b))
    have he : (fun s => ℓ (G k s)) = fun s => ℓ 1 + (Real.log s : ℂ) * ℓ a +
        (Real.log (1 - s) : ℂ) * ℓ b + ((f s + k : ℝ) : ℂ) * ℓ (a * b) := by
      funext s
      simp only [G, map_add, map_smul, smul_eq_mul]
    rw [he]
    refine (((d1.const_add _).add d2).add d3).congr_deriv ?_
    have h1 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have h2 : (t : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne)
    have h3 : (1 : ℂ) - t ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht.2.ne')
    simp only [G, mul_add, mul_one, add_mul, smul_mul_smul_comm, haa, hbb, hba, hac,
      hbc, smul_zero, add_zero, map_add, map_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hlog : ∀ {x : A}, x * x = 0 → ∀ t : ℝ, logPower (-x) t = 1 - (Real.log t : ℂ) • x := by
    intro x hx t
    rcases subsingleton_or_nontrivial A with _ | _
    · exact Subsingleton.elim _ _
    rw [logPower_of_mul_self_eq_zero (by rw [neg_mul_neg, hx]), smul_neg, ← sub_eq_add_neg]
  have hlog0 := tendsto_log_mul_log_one_sub
  have hlog1 : Tendsto (fun t : ℝ => Real.log t * Real.log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id).tendsto' 1 0
        (sub_self 1)).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t ht => show 0 < 1 - t from sub_pos.2 ht⟩
    simpa [Function.comp_def, mul_comm] using hlog0.comp hs
  refine ⟨⟨2, by rw [pow_two, haa]⟩, ⟨2, by rw [pow_two, hbb]⟩, G 0, G (Real.pi ^ 2 / 6),
    hG 0, hG (Real.pi ^ 2 / 6), fun ℓ => ?_, fun ℓ => ?_, fun t _ => ?_⟩
  · have e : ∀ t, ℓ (logPower (-a) t * G 0 t) = ℓ 1 + (Real.log (1 - t) : ℂ) * ℓ b +
        ((f t - Real.log t * Real.log (1 - t) : ℝ) : ℂ) * ℓ (a * b) := by
      intro t
      simp only [hlog haa, G, mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm,
        haa, hac, smul_zero, sub_zero, map_add, map_sub, map_smul, smul_eq_mul]
      push_cast
      ring
    simp only [e]
    have hM : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) :=
      (((continuousAt_const.sub continuousAt_id).log (by simp)).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have h := ((hM.ofReal.mul_const (ℓ b)).const_add (ℓ 1)).add
      ((hf0.sub hlog0).ofReal.mul_const (ℓ (a * b)))
    simp only [sub_zero, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h
  · have e : ∀ t : ℝ, ℓ (logPower (-b) (1 - t) * G (Real.pi ^ 2 / 6) t) =
        ℓ 1 + (Real.log t : ℂ) * ℓ a + ((f t + Real.pi ^ 2 / 6 : ℝ) : ℂ) * ℓ (a * b) := by
      intro t
      simp only [hlog hbb, G, mul_add, mul_one, sub_mul, one_mul, smul_mul_smul_comm,
        hbb, hba, hbc, smul_zero, sub_zero, map_add, map_sub, map_smul, smul_eq_mul]
      ring
    simp only [e]
    have hL : Tendsto (fun t : ℝ => Real.log t) (𝓝[<] 1) (𝓝 0) :=
      ((continuousAt_id.log (by simp)).tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
    have h := ((hL.ofReal.mul_const (ℓ a)).const_add (ℓ 1)).add
      ((hf1.add_const (Real.pi ^ 2 / 6)).ofReal.mul_const (ℓ (a * b)))
    simp only [neg_add_cancel, Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h
  · have hcc : a * b * (a * b) = 0 := by rw [mul_assoc, hbc, mul_zero]
    have hx : ∀ k (x : ℂ), G k t * x • (a * b) = x • (a * b) := fun k x => by
      simp only [G, add_mul, one_mul, smul_mul_smul_comm, hac, hbc, hcc, smul_zero, add_zero]
    rw [mul_add, mul_one, hx]
    simp only [G]
    push_cast
    module

/-- Example. For the elementary nilpotent `3 × 3` matrices `E₁₂`, `E₂₃` the holonomy is the
unipotent matrix with the entry `-π²/6` in the corner, so it is neither `1` nor the inverse. -/
theorem isKZHolonomy_matrix_unique (Φ : Matrix (Fin 3) (Fin 3) ℂ) :
    IsKZHolonomy (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)) (Matrix.single 1 2 1) Φ ↔
      Φ = 1 + ((-(Real.pi ^ 2 / 6) : ℝ) : ℂ) • Matrix.single 0 2 1 := by
  set a : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
  set b : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 2 1
  have haa : a * a = 0 := by simp [a]
  have hbb : b * b = 0 := by simp [b]
  have hba : b * a = 0 := by simp [a, b]
  have hab : a * b = Matrix.single 0 2 1 := by simp [a, b]
  have hn : Submodule.span ℂ {a, b} ^ 3 = ⊥ := by
    rw [pow_succ, pow_two, Submodule.span_mul_span, Submodule.span_mul_span, Submodule.span_eq_bot]
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [mul_assoc, haa, hbb, hba]
  rw [← hab]
  exact ⟨fun h => isKZHolonomy_unique hn h (isKZHolonomy_squareZero haa hbb hba),
    fun h => h ▸ isKZHolonomy_squareZero haa hbb hba⟩

end KZHolonomyTest

end Export

end
