import Canon.Lemmas.EichlerIntegral.Cocycle
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ExtendFrom

/-!
# Quantum modularity of radial values

For even `M`, `j ≤ 1`, `u² = 1` modulo `2M`, and `ψ` of parity `(-1) ^ (j + 1)` changed in sign
by `u`, the radial values of `∑ n ^ j ψ(n) exp (π i n² τ / M)` are quantum modular of weight
`j + 1/2` on `Γ(2M)` with a multiplier of finite order.

## Main results

* `EichlerIntegral.exists_quantum_modular`
-/

noncomputable section

open Complex Filter Topology Matrix ModularGroup
open scoped MatrixGroups

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} {u : ℤ}

/-- Local analytic extensions of a function on the rationals glue to one function. -/
theorem exists_analyticOnNhd_of_local {D : ℚ → ℂ} {U : Set ℝ}
    (h : ∀ x₀ ∈ U, ∃ g : ℝ → ℂ, AnalyticAt ℝ g x₀ ∧
      ∀ᶠ y in 𝓝 x₀, ∀ x : ℚ, (x : ℝ) = y → D x = g y) :
    ∃ h : ℝ → ℂ, AnalyticOnNhd ℝ h U ∧ ∀ x : ℚ, (x : ℝ) ∈ U → D x = h x := by
  set F : ℝ → ℂ := Function.extend ((↑) : ℚ → ℝ) D 0
  set A : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have hF : ∀ x : ℚ, F x = D x := fun x => Rat.cast_injective.extend_apply D 0 x
  have hloc : ∀ x₀ ∈ U, ∃ g : ℝ → ℂ, AnalyticAt ℝ g x₀ ∧ extendFrom A F =ᶠ[𝓝 x₀] g := by
    intro x₀ hx₀
    obtain ⟨g, hg, hev⟩ := h x₀ hx₀
    refine ⟨g, hg, ?_⟩
    filter_upwards [eventually_eventually_nhds.2 hev, hg.eventually_analyticAt] with y hy hgy
    refine extendFrom_eq (Rat.denseRange_cast y) (Tendsto.congr' ?_
      (hgy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    filter_upwards [nhdsWithin_le_nhds hy, self_mem_nhdsWithin] with z hz hzA
    obtain ⟨x, rfl⟩ := hzA
    rw [hF, hz x rfl]
  refine ⟨extendFrom A F, fun x₀ hx₀ => ?_, fun x hx => ?_⟩
  · obtain ⟨g, hg, he⟩ := hloc x₀ hx₀
    exact hg.congr he.symm
  · symm
    refine extendFrom_eq (Rat.denseRange_cast _) ?_
    obtain ⟨g, hg, hev⟩ := h x hx
    have hgD : D x = g x := hev.self_of_nhds x rfl
    rw [hgD]
    refine Tendsto.congr' ?_ (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with z hz hzA
    obtain ⟨q, rfl⟩ := hzA
    rw [hF, hz q rfl]

/-- On the principal congruence subgroup of level `2M` the operators are scalars of finite
order. -/
theorem IsTransform.eq_smul {γ : SL(2, ℤ)} {L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (h : IsTransform j u γ L) (hγ : γ ∈ CongruenceSubgroup.Gamma (2 * M)) :
    ∃ c : ℂ, IsOfFinOrder c ∧ L = c • LinearMap.id := by
  obtain ⟨h00, h01, h10, h11⟩ := CongruenceSubgroup.Gamma_mem.1 hγ
  have hper : ∀ a b k l : ℤ, weyl M (a + 2 * M * k) (b + 2 * M * l) = weyl M a b := by
    intro a b k l
    refine LinearMap.ext fun ψ => funext fun r => ?_
    rw [weyl_apply, weyl_apply]
    have e1 : ((a + 2 * (M : ℤ) * k : ℤ) : ZMod M) = a := by simp
    have e2 : ((b + 2 * (M : ℤ) * l : ℤ) : ZMod M) = b := by simp
    rw [e1, e2]
    congr 2
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨a * l + b * k + 2 * M * k * l, ?_⟩
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    push_cast
    field_simp
    ring
  have hdvd : ∀ z : ℤ, (z : ZMod (2 * M)) = 0 → ∃ k : ℤ, z = 2 * (M : ℤ) * k := fun z hz => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z (2 * M)).1 hz
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  obtain ⟨k₀, e₀⟩ := hdvd (γ 0 0 - 1) (by push_cast; rw [h00, sub_self])
  obtain ⟨k₁, e₁⟩ := hdvd (γ 1 1 - 1) (by push_cast; rw [h11, sub_self])
  obtain ⟨k₂, e₂⟩ := hdvd (γ 0 1) h01
  obtain ⟨k₃, e₃⟩ := hdvd (γ 1 0) h10
  obtain ⟨c, hc⟩ := eq_smul_of_commute_weyl L fun a b ψ => by
    rw [h.weyl_comm, ← hper a b (k₁ * a + k₃ * b) (k₂ * a + k₀ * b)]
    congr 2
    · linear_combination a * e₁ + b * e₃
    · linear_combination a * e₂ + b * e₀
  refine ⟨c, ?_, hc⟩
  have hdet := h.det_fin
  rw [hc, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card,
    ZMod.card] at hdet
  exact hdet.of_pow (NeZero.ne M)

/-- **Quantum modularity.** The radial values `f` of the series of `ψ` satisfy
`f x - ε γ (c x + d) ^ (-(j + 1/2)) f (γ x) = h x` at rationals, with `h` real-analytic off the
pole of `γ ∈ Γ(2M)` and `ε γ` of finite order; the power is continued from the lower half plane.
If `ψ ≠ 0`, the multipliers form a multiplier system: `ε` times the factor is multiplicative. -/
theorem exists_quantum_modular (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    {ψ : ZMod M → ℂ} (hψ : ψ ∈ space M j u) {f : ℚ → ℂ}
    (hf : ∀ x : ℚ, Tendsto (fun t : ℝ => series j ψ ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 (f x))) :
    ∃ ε : SL(2, ℤ) → ℂ, (∀ γ, IsOfFinOrder (ε γ)) ∧
      (∀ γ ∈ CongruenceSubgroup.Gamma (2 * M), ∃ h : ℝ → ℂ,
        AnalyticOnNhd ℝ h {y | moebDen γ y ≠ 0} ∧ ∀ x : ℚ, moebDen γ x ≠ 0 →
          f x - ε γ * halfWeight γ (x : ℂ) ^ (2 * j + 1) * f (moeb γ x) = h x) ∧
      (ψ ≠ 0 → ∀ A ∈ CongruenceSubgroup.Gamma (2 * M), ∀ B ∈ CongruenceSubgroup.Gamma (2 * M),
        ∀ x : ℝ, moebDen B x ≠ 0 → moebDen (A * B) x ≠ 0 →
          ε (A * B) * halfWeight (A * B) (x : ℂ) ^ (2 * j + 1) =
            ε A * ε B * halfWeight A ((moeb B x : ℝ) : ℂ) ^ (2 * j + 1) *
              halfWeight B (x : ℂ) ^ (2 * j + 1)) := by
  have hrv : ∀ x, f x = radialValue j ψ x := fun x => ((hf x).limUnder_eq).symm
  have hbase : ∀ γ : SL(2, ℤ), ∃ y : ℝ, moebDen γ y ≠ 0 := fun γ => by
    by_cases hd : γ 1 1 = 0
    · refine ⟨1, ?_⟩
      have hdet := det_eq γ
      have hc : γ 1 0 ≠ 0 := fun h => by simp [h, hd] at hdet
      simp [moebDen, hd, hc]
    · exact ⟨0, by simp [moebDen, hd]⟩
  have hex : ∀ γ : SL(2, ℤ), ∃ c : ℂ, IsOfFinOrder c ∧
      (γ ∈ CongruenceSubgroup.Gamma (2 * M) → ∀ L, IsTransform j u γ L → L ψ = c • ψ) := by
    intro γ
    by_cases hγ : γ ∈ CongruenceSubgroup.Gamma (2 * M)
    · obtain ⟨y, hy⟩ := hbase γ
      obtain ⟨L₀, hL₀, -⟩ := exists_isTransform_isRegularAt (u := u) hj hM hu γ y hy
      obtain ⟨c, hc, hLc⟩ := hL₀.eq_smul hγ
      refine ⟨c, hc, fun _ L hL => ?_⟩
      rw [hL.eqOn hL₀ hψ, hLc]
      rfl
    · exact ⟨1, IsOfFinOrder.one, fun h => absurd h hγ⟩
  choose ε hfin hε using hex
  refine ⟨ε, hfin, fun γ hγ => ?_, fun hψ0 A hA B hB x hxB hxAB => ?_⟩
  swap
  · -- the operators of `A` and `B` compose to one of `A * B`
    obtain ⟨yA, hyA⟩ := hbase A
    obtain ⟨yB, hyB⟩ := hbase B
    obtain ⟨LA, tA, -⟩ := exists_isTransform_isRegularAt (u := u) hj hM hu A yA hyA
    obtain ⟨LB, tB, -⟩ := exists_isTransform_isRegularAt (u := u) hj hM hu B yB hyB
    obtain ⟨σ, hσ, hmul⟩ := exists_halfWeight_mul A B
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
    have hσpow : σ ^ (2 * j + 1) = σ := by rw [pow_succ, pow_mul, sq, hσ2, one_pow, one_mul]
    have heps : σ * ε B * ε A = ε (A * B) := by
      have h := hε (A * B) (mul_mem hA hB) _ (tA.mul tB hσ hmul)
      rw [LinearMap.smul_apply, LinearMap.comp_apply, hε B hB LB tB, map_smul, hε A hA LA tA,
        smul_smul, smul_smul] at h
      exact smul_left_injective ℂ hψ0 h
    rw [moeb_ofReal, hmul (x : ℂ) (by simp) (by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hxB)
      (by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hxAB), mul_pow, mul_pow, hσpow, ← heps]
    linear_combination (ε B * ε A * halfWeight A (moeb B (x : ℂ)) ^ (2 * j + 1) *
      halfWeight B (x : ℂ) ^ (2 * j + 1)) * hσ2
  obtain ⟨h, hh, heq⟩ := exists_analyticOnNhd_of_local (U := {y | moebDen γ y ≠ 0})
    (D := fun x : ℚ => f x - ε γ * halfWeight γ (x : ℂ) ^ (2 * j + 1) * f (moeb γ x))
    fun x₀ hx₀ => by
      obtain ⟨L, hL, hreg⟩ := exists_isTransform_isRegularAt (u := u) hj hM hu γ x₀ hx₀
      obtain ⟨g, hg, hev⟩ := hreg ψ hψ
      refine ⟨g, hg, hev.mono fun y hy x hxy => ?_⟩
      rw [← hy x hxy, hε γ hγ L hL, radialValue_smul hj hM hu hψ, hrv, hrv, ← hxy,
        ofReal_ratCast]
      ring
  exact ⟨h, hh, fun x hx => heq x (by
    rw [Set.mem_ofPred_eq, ← moebDen_ratCast]
    exact_mod_cast hx)⟩

end EichlerIntegral
