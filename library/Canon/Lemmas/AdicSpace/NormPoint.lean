import Canon.AlgebraicGeometry.Adic.ContinuousValuation
import Canon.Lemmas.HuberRing.NonarchimedeanField

/-!
# Rational subsets of the adic spectrum of a nonarchimedean field

For a nonarchimedean field `K` and a Huber pair `(K, K⁺)`, the norm of `K` is a point of
`Spa(K, K⁺)`, and at every point `x` of `Spa(K, K⁺)` the inequality `‖a‖ < ‖b‖` gives
`|a(x)| < |b(x)|`.  So the rational subset `U(T/s)` is empty exactly when `s = 0` or `‖s‖ < ‖t‖`
for some `t ∈ T`.
-/

noncomputable section

open Filter Topology

namespace Spa

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

variable (K) in
/-- The norm of a nonarchimedean field, as a valuation up to equivalence. -/
abbrev normRel : ValuativeRel K :=
  ValuativeRel.ofValuation (NormedField.valuation (K := K))

/-- For the norm, `|a| ≤ |b|` means `‖a‖ ≤ ‖b‖`. -/
theorem normRel_vle (a b : K) : (normRel K).vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  change NormedField.valuation a ≤ NormedField.valuation b ↔ _
  rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
    coe_nnnorm]

/-- The norm point of `Spa(K, K⁺)`: the norm is continuous, and it is at most `1` on `K⁺`
because the elements of `K⁺` are power-bounded. -/
def normPoint (P : HuberPair K) : Spa P :=
  ⟨normRel K, fun b => by
    have h : {a : K | ¬ (normRel K).vle b a} = {a | ‖a‖ < ‖b‖} := by
      ext a
      simp [normRel_vle]
    rw [h]
    exact isOpen_lt continuous_norm continuous_const,
   fun a ha => by
    rw [normRel_vle, norm_one]
    exact NonarchimedeanField.mem_powerBounded_iff.1 (P.isRingOfIntegralElements.2.2 ha)⟩

omit [IsUltrametricDist K] in
/-- At every point `x` of `Spa(K, K⁺)`, `‖a‖ < ‖b‖` gives `|a(x)| < |b(x)|`: the powers of `a/b`
tend to `0`, and `{c | |c(x)| < 1}` is a neighbourhood of `0`. -/
theorem not_vle_of_norm_lt {P : HuberPair K} (x : Spa P) {a b : K} (h : ‖a‖ < ‖b‖) :
    ¬ x.1.vle b a := by
  intro hba
  let _ := x.1
  let w := ValuativeRel.valuation K
  have hw : ∀ c d : K, x.1.vle c d ↔ w c ≤ w d := fun c d =>
    Valuation.Compatible.vle_iff_le (v := w) c d
  have hb : b ≠ 0 := fun hb => by
    rw [hb, norm_zero] at h
    exact absurd h (not_lt.2 (norm_nonneg a))
  have hwb : 0 < w b := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff w).2 hb
  have hopen : IsOpen {y : K | w y < w 1} := by
    convert x.2.1 1 using 1
    ext y
    simp [hw, not_le]
  have hmem : {y : K | w y < w 1} ∈ 𝓝 (0 : K) := hopen.mem_nhds (by simp)
  have hlt : ‖a / b‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hb)]
    exact h
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).eventually hmem).exists
  have h1 : 1 ≤ w (a / b) := by
    rw [map_div₀, one_le_div₀ hwb]
    exact (hw b a).1 hba
  have h2 : (1 : ValuativeRel.ValueGroupWithZero K) ≤ w ((a / b) ^ n) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  rw [map_one] at hn
  exact absurd hn (not_lt.2 h2)

/-- The rational subset `U(T/s)` of `Spa(K, K⁺)` is empty exactly when `s = 0` or `‖s‖ < ‖t‖`
for some `t ∈ T`: otherwise the norm point lies in it. -/
theorem rationalOpen_eq_empty_iff (P : HuberPair K) (T : Finset K) (s : K) :
    rationalOpen P T s = ∅ ↔ s = 0 ∨ ∃ t ∈ T, ‖s‖ < ‖t‖ := by
  refine ⟨fun h => ?_, fun h => Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  · by_contra hcon
    rw [not_or] at hcon
    refine Set.eq_empty_iff_forall_notMem.1 h (normPoint P) ⟨fun t ht => ?_, fun h0 => hcon.1 ?_⟩
    · exact (normRel_vle t s).2 (not_lt.1 fun hlt => hcon.2 ⟨t, ht, hlt⟩)
    · have h1 : ‖s‖ ≤ ‖(0 : K)‖ := (normRel_vle s 0).1 h0
      rw [norm_zero] at h1
      exact norm_eq_zero.1 (le_antisymm h1 (norm_nonneg s))
  · rcases h with rfl | ⟨t, ht, hst⟩
    · exact hx.2 (@ValuativeRel.vle_refl K _ x.1 0)
    · exact not_vle_of_norm_lt x hst (hx.1 t ht)

end Spa
