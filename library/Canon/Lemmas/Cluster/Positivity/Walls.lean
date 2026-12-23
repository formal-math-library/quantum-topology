/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Positivity.Joint
import Canon.Lemmas.Cluster.Scattering.FamilyMap

/-!
# Positivity of the series of a consistent family

Let a consistent family at the parameter `1` have good exponents far along `p*(n)` on each
hyperplane. Coming back from there an exponent changes only at joints, and there, by induction on
the degree, it grows by good numbers. So all exponents at generic points are good.

## Main statements

* `Cluster.IsConsistentFamily.isGoodExponent_eulerExponent`.
* `Cluster.exists_nat_coeff_pow`: the powers that occur in bends have natural coefficients.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Positivity (eulerExponent eulerExponent_congr eulerExponent_of_eq_one
  eulerExponent_binomialPower_zero binomialPower coeff_eulerProduct eulerProduct_eq_prod
  binomialPower_pow coeff_binomialPower_mul coeff_binomialPower_of_not_dvd)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries ℚ}

/-- A consistent family with good exponents far along `p*(n)` has good exponents at all generic
points. -/
theorem IsConsistentFamily.isGoodExponent_eulerExponent (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B (1 : ℚˣ) F) {L : AddSubgroup (ι → ℤ)}
    (hL : ∀ v, wallExponent B v ∈ L)
    (hfar : ∀ (n : ex →₀ ℕ) (y : ι → ℝ), Finset.univ.gcd n = 1 →
      IsGenericOn (wallNormal n) y → ∀ k : ℕ, ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsGenericOn (wallNormal n) (y + T • exponentPoint B n) →
          IsGoodExponent L n (eulerExponent (F n (y + T • exponentPoint B n)) k))
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (k : ℕ) : IsGoodExponent L n (eulerExponent (F n y) k) := by
  classical
  induction hN : (k + 1) * n.degree using Nat.strong_induction_on generalizing n y k with
  | _ N ih =>
    subst hN
    set N := (k + 1) * n.degree with hN
    set p := exponentPoint B n with hp
    have hpn : intPairing (wallNormal n) p = 0 := by
      rw [hp, intPairing_exponentPoint, degreePairing_self hB, Int.cast_zero]
    -- the times at which the line is special, to the degree `N` and to all degrees
    set C : Finset ℝ := ((finite_degree_le (ex := ex) N).toFinset.filter
        fun v => intPairing (wallNormal v) p ≠ 0).image
      fun v => -intPairing (wallNormal v) y / intPairing (wallNormal v) p
    set bad : Set ℝ := ⋃ c ∈ {c : ι → ℤ | intPairing c p ≠ 0},
      {T : ℝ | intPairing c y + T * intPairing c p = 0}
    have hbad : bad.Countable :=
      (Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero hc
    have hgen : ∀ T, T ∉ bad → IsGenericOn (wallNormal n) (y + T • p) := by
      intro T hT
      refine ⟨by rw [intPairing_add_right, intPairing_smul_right, hy.1, hpn, mul_zero, add_zero],
        fun c hc => ?_⟩
      rw [intPairing_add_right, intPairing_smul_right] at hc
      by_cases hcp : intPairing c p = 0
      · rw [hcp, mul_zero, add_zero] at hc
        exact hy.2 c hc
      · exact absurd (Set.mem_iUnion₂.2 ⟨c, hcp, hc⟩) hT
    set E : ℝ → ℚ := fun T => eulerExponent (F n (y + T • p)) k with hE
    have hconst : ∀ T₁ T₂ : ℝ, T₁ ≤ T₂ → (∀ c ∈ C, c < T₁ ∨ T₂ < c) →
        IsGenericOn (wallNormal n) (y + T₁ • p) → IsGenericOn (wallNormal n) (y + T₂ • p) →
        E T₁ = E T₂ := by
      intro T₁ T₂ hle hno h1 h2
      refine (eulerExponent_congr (J := k + 1) fun j hj => hF.coeff_eq_of_sign_eq hn h1 h2
        (fun v hv => ?_) (Nat.mul_le_mul_right _ hj)).2 k (Nat.lt_succ_self k)
      by_cases hv0 : intPairing (wallNormal v) p = 0
      · rw [intPairing_add_right, intPairing_smul_right, intPairing_add_right,
          intPairing_smul_right, hv0, mul_zero, mul_zero]
      have hcont : Continuous fun T : ℝ => intPairing (wallNormal v) (y + T • p) :=
        (continuous_intPairing _).comp (by fun_prop)
      refine TransversalZeros.sign_eq_of_forall_ne_zero
        (h := fun T : ℝ => intPairing (wallNormal v) (y + T • p)) hcont.continuousOn
        fun w hw h0 => ?_
      rw [Set.uIcc_of_le hle] at hw
      have hwC : w ∈ C := by
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨by simpa using hv, hv0⟩, ?_⟩
        rw [intPairing_add_right, intPairing_smul_right] at h0
        rw [div_eq_iff hv0]
        linarith
      rcases hno w hwC with hlt | hlt
      · exact (hlt.trans_le hw.1).false
      · exact (hw.2.trans_lt hlt).false
    -- back from infinity
    have key : ∀ T, T ∉ C → IsGenericOn (wallNormal n) (y + T • p) → IsGoodExponent L n (E T) := by
      intro T
      induction hc : (C.filter (T < ·)).card using Nat.strong_induction_on generalizing T with
      | _ m ihm =>
        intro hT hgT
        subst hc
        by_cases hne : (C.filter (T < ·)).Nonempty
        · set c := (C.filter (T < ·)).min' hne with hc
          have hcmem := Finset.min'_mem _ hne
          rw [← hc, Finset.mem_filter] at hcmem
          obtain ⟨ε₀, hε₀, hjoint⟩ := hF.exists_isGoodExponent_add hB hL hn hy c k
            fun n' y' i hn' hy' hlt => ih _ hlt hn' hy' i rfl
          obtain ⟨ε, hε, hεle, hεbad⟩ := exists_mem_Ioo_notMem
            (lt_min hε₀ (sub_pos.2 hcmem.2))
            (((C.finite_toSet.countable.image fun c' => c' - c).union
              (hbad.image fun b => b - c)).union (hbad.image fun b => c - b))
          simp only [Set.mem_union, not_or] at hεbad
          obtain ⟨⟨hεC, hεp⟩, hεm⟩ := hεbad
          have hεle' := lt_min_iff.1 hεle
          have hgp := hgen (c + ε) fun h => hεp ⟨_, h, by ring⟩
          have hgm := hgen (c - ε) fun h => hεm ⟨_, h, by ring⟩
          have hleft : E T = E (c - ε) := hconst T (c - ε) (by linarith) (fun c' hc' => by
            rcases lt_trichotomy c' T with hlt | rfl | hlt
            · exact Or.inl hlt
            · exact absurd hc' hT
            · exact Or.inr (lt_of_lt_of_le (by linarith)
                (Finset.min'_le _ c' (Finset.mem_filter.2 ⟨hc', hlt⟩)))) hgT hgm
          have hright : IsGoodExponent L n (E (c + ε)) := by
            refine ihm _ (Finset.card_lt_card ⟨fun c' hc' => ?_, fun hsub => ?_⟩) (c + ε) rfl
              (fun h => hεC ⟨_, h, by ring⟩) hgp
            · rw [Finset.mem_filter] at hc' ⊢
              exact ⟨hc'.1, by linarith⟩
            · have := hsub (Finset.mem_filter.2 hcmem)
              rw [Finset.mem_filter] at this
              linarith
          obtain ⟨s, hs, he⟩ := hjoint ε hε hεle'.1.le hgp hgm
          rw [hleft, hE]
          simp only at hright ⊢
          rw [he]
          exact hright.add hs
        · obtain ⟨T₀, hT₀⟩ := hfar n y hn hy k
          obtain ⟨T', hT', hgT'⟩ := hy.exists_add_smul_ge hpn (max T T₀)
          rw [hconst T T' ((le_max_left _ _).trans hT') (fun c' hc' => Or.inl ?_) hgT hgT']
          · exact hT₀ T' ((le_max_right _ _).trans hT') hgT'
          · rcases lt_trichotomy c' T with hlt | rfl | hlt
            · exact hlt
            · exact absurd hc' hT
            · exact absurd ⟨c', Finset.mem_filter.2 ⟨hc', hlt⟩⟩ hne
    have h0 : (0 : ℝ) ∉ C := fun hmem => by
      obtain ⟨v, hv, hv0⟩ := Finset.mem_image.1 hmem
      obtain ⟨-, hne⟩ := Finset.mem_filter.1 hv
      obtain ⟨c, rfl⟩ := hy.exists_eq_nsmul hn (ν := v)
        (by rwa [div_eq_zero_iff, or_iff_left hne, neg_eq_zero] at hv0)
      rw [wallNormal_nsmul, intPairing_zsmul_left, hpn, mul_zero] at hne
      exact hne rfl
    simpa [hE] using key 0 h0 (by simpa using hy)

omit [DecidableEq ι] in
/-- A series that is `(1 + X) ^ r` up to a degree has good exponents below it if `r` is good. -/
theorem isGoodExponent_of_coeff_eq {L : AddSubgroup (ι → ℤ)} {n : ex →₀ ℕ} {r : ℚ}
    (hr : IsGoodExponent L n r) {f : PowerSeries ℚ} {k : ℕ}
    (h : ∀ j ≤ k + 1, PowerSeries.coeff j f = PowerSeries.coeff j (binomialPower 0 r)) :
    IsGoodExponent L n (eulerExponent f k) := by
  rw [(eulerExponent_congr h).2 k (Nat.lt_succ_self k), eulerExponent_binomialPower_zero]
  split_ifs
  · exact hr
  · exact isGoodExponent_zero L n

omit [DecidableEq ι] in
/-- If the exponents of a series are good then its powers by the heights of the lattice have
natural coefficients. -/
theorem exists_nat_coeff_pow {L : AddSubgroup (ι → ℤ)} {n : ex →₀ ℕ} {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) {j : ℕ}
    (h : ∀ i < j, IsGoodExponent L n (eulerExponent f i)) {m : ι → ℤ} (hm : m ∈ L) :
    ∃ a : ℕ, PowerSeries.coeff j (f ^ (wallHeight n m).natAbs) = a := by
  classical
  set s := (wallHeight n m).natAbs with hs
  have hcut : PowerSeries.coeff j (f ^ s) =
      PowerSeries.coeff j (Positivity.eulerProduct f j ^ s) := by
    have hdvd : PowerSeries.X ^ (j + 1) ∣ f - Positivity.eulerProduct f j :=
      PowerSeries.X_pow_dvd_iff.2 fun i hi => by
        rw [map_sub, coeff_eulerProduct hf j i (Nat.lt_succ_iff.1 hi), sub_self]
    have h0 := PowerSeries.X_pow_dvd_iff.1 (hdvd.trans (sub_dvd_pow_sub_pow _ _ s)) j
      (Nat.lt_succ_self j)
    rwa [map_sub, sub_eq_zero] at h0
  rw [hcut, eulerProduct_eq_prod, ← Finset.prod_pow]
  refine (Finset.prod_induction _ (fun g : PowerSeries ℚ => ∀ k, ∃ a : ℕ, PowerSeries.coeff k g = a)
    (fun g g' hg hg' k => ?_) (fun k => ?_) fun i hi k => ?_) j
  · choose a ha using hg
    choose a' ha' using hg'
    refine ⟨∑ p ∈ antidiagonal k, a p.1 * a' p.2, ?_⟩
    rw [PowerSeries.coeff_mul]
    push_cast
    exact Finset.sum_congr rfl fun p _ => by rw [ha, ha']
  · rw [PowerSeries.coeff_one]
    split_ifs
    · exact ⟨1, Nat.cast_one.symm⟩
    · exact ⟨0, Nat.cast_zero.symm⟩
  · obtain ⟨he, hint⟩ := h i (Finset.mem_range.1 hi)
    obtain ⟨a, ha⟩ := hint m hm
    have habs : (s : ℚ) * eulerExponent f i = ((a.natAbs : ℕ) : ℚ) := by
      have h1 : (s : ℚ) = |(wallHeight n m : ℚ)| := by rw [hs, Nat.cast_natAbs, Int.cast_abs]
      rw [h1, mul_comm, ← abs_of_nonneg he, ← abs_mul, ha, Nat.cast_natAbs, Int.cast_abs]
    rw [binomialPower_pow, habs]
    by_cases hk : i + 1 ∣ k
    · obtain ⟨c, rfl⟩ := hk
      rw [mul_comm (i + 1) c, coeff_binomialPower_mul, Ring.choose_natCast]
      exact ⟨_, rfl⟩
    · exact ⟨0, by rw [coeff_binomialPower_of_not_dvd _ _ hk, Nat.cast_zero]⟩

end Cluster
