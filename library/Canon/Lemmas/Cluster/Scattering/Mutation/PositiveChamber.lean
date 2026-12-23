/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ThetaFamily

/-!
# Theta functions in the positive chamber

For a point `Q` with positive coordinates at the exchangeable indices and an exponent `m` with
non-negative ones the series of `m` is the monomial: a segment from a far point of
`r = m + p*(ν)` to `Q` only crosses hyperplanes of degrees `n` with `⟨n, r⟩ ≤ 0`, and these
cannot add up to `ν`, as `⟨ν, r⟩ = ⟨ν, m⟩ ≥ 0`.

## Main statements

* `Cluster.wallHeight_neg_of_coeff_eventProduct_ne_zero`;
* `Cluster.IsConsistentFamily.coeff_thetaTransport_of_pos`;
* `Cluster.IsConsistentFamily.coeff_thetaTransport_eq_of_pos`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The height at a degree is the sum over the exchangeable indices. -/
theorem wallHeight_eq_sum (p : ex →₀ ℕ) (m : ι → ℤ) :
    wallHeight p m = ∑ j : ex, (m j : ℤ) * p j :=
  dotProduct_wallNormal_eq p m

/-- A point with positive coordinates at the exchangeable indices is positive on every non-zero
degree. -/
theorem intPairing_wallNormal_pos {Q : ι → ℝ} (hQ : ∀ i ∈ ex, 0 < Q i) {p : ex →₀ ℕ}
    (hp : p ≠ 0) : 0 < intPairing (wallNormal p) Q := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! h
    exact hp (Finsupp.ext h)
  have hterm : ∀ i, 0 ≤ (wallNormal p i : ℝ) * Q i := fun i => by
    by_cases hi : i ∈ ex
    · lift i to ex using hi
      rw [wallNormal_coe]
      exact mul_nonneg (by positivity) (hQ i i.2).le
    · rw [wallNormal_of_notMem _ hi]
      simp
  simp only [intPairing, dotProduct, Function.comp_apply]
  refine Finset.sum_pos' (fun i _ => hterm i) ⟨j, Finset.mem_univ _, ?_⟩
  rw [wallNormal_coe]
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj) (hQ j j.2)

variable [DecidableEq ι] {k : Type*} [CommRing k] {B : Matrix ι ex ℤ}

/-- A non-zero coefficient of a product of crossings has a degree that is non-positive on every
exponent that is non-positive on the degrees crossed. -/
theorem wallHeight_nonpos_of_coeff_eventProduct_ne_zero (q : kˣ) {r : ι → ℤ}
    (l : List ((ex →₀ ℕ) × PowerSeries k × SignType))
    (hh : ∀ e ∈ l, wallHeight e.1 r ≤ 0) (m : ι → ℤ) {ρ : ex →₀ ℕ}
    (hne : MvPowerSeries.coeff ρ (eventProduct B q l m) ≠ 0) : wallHeight ρ r ≤ 0 := by
  classical
  induction l generalizing m ρ with
  | nil =>
    rw [eventProduct, MvPowerSeries.coeff_one] at hne
    rw [(ite_ne_right_iff.1 hne).1, wallHeight_zero]
  | cons e l ih =>
    rw [eventProduct, coeff_crossingComp] at hne
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h2 := ih (fun x hx => hh x (List.mem_cons_of_mem e hx)) _ (right_ne_zero_of_mul hpne)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, p.1 = j • e.1 := by
      by_contra! hj
      refine left_ne_zero_of_mul hpne ?_
      rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero q _ _ _ hj]
    rw [← mem_antidiagonal.1 hp, hj, wallHeight_add, wallHeight_nsmul_left]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg j)
      (hh e List.mem_cons_self)) h2

/-- A non-zero coefficient in a positive degree of a product of crossings is negative on its
exponent, when the degrees crossed are non-positive there. -/
theorem wallHeight_neg_of_coeff_eventProduct_ne_zero (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l) {m : ι → ℤ}
    {ρ : ex →₀ ℕ} (hh : ∀ e ∈ l, wallHeight e.1 (m + wallExponent B ρ) ≤ 0) (hρ : ρ ≠ 0)
    (hne : MvPowerSeries.coeff ρ (eventProduct B q l m) ≠ 0) :
    wallHeight ρ (m + wallExponent B ρ) < 0 := by
  classical
  induction l using List.reverseRecOn with
  | nil =>
    rw [eventProduct, MvPowerSeries.coeff_one, if_neg hρ] at hne
    exact absurd rfl hne
  | append_singleton l e ih =>
    set r := m + wallExponent B ρ
    have hl' : IsEventSeq l := fun x hx => hl x (List.mem_append_left _ hx)
    have hh' : ∀ x ∈ l, wallHeight x.1 r ≤ 0 := fun x hx => hh x (List.mem_append_left _ hx)
    rw [eventProduct_append, eventProduct, eventProduct, crossingComp_one_left,
      coeff_crossingComp] at hne
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hn, hc⟩ := hl e (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, p.2 = j • e.1 := by
      by_contra! hj
      refine right_ne_zero_of_mul hpne ?_
      rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero q _ _ _ hj]
    rcases eq_or_ne p.2 0 with h0 | h0
    · have h1 : p.1 = ρ := by
        have := mem_antidiagonal.1 hp
        rwa [h0, add_zero] at this
      exact ih hl' hh' (h1 ▸ left_ne_zero_of_mul hpne)
    · have hlast : wallHeight e.1 (m + wallExponent B p.1) = wallHeight e.1 r := by
        show _ = wallHeight e.1 (m + wallExponent B ρ)
        rw [← mem_antidiagonal.1 hp, hj, wallExponent_add, ← add_assoc, wallHeight_add_nsmul hB]
      have hneg : wallHeight e.1 r < 0 := by
        refine lt_of_le_of_ne (hh e (List.mem_append_right _ List.mem_cons_self)) fun he => ?_
        refine right_ne_zero_of_mul hpne ?_
        rw [coeff_wallAutomorphism_of_wallHeight_eq_zero q hn _ _ (hlast.trans he), if_neg h0]
      have h1 := wallHeight_nonpos_of_coeff_eventProduct_ne_zero q l hh' m
        (left_ne_zero_of_mul hpne)
      rw [← mem_antidiagonal.1 hp, hj, wallHeight_add, wallHeight_nsmul_left]
      refine add_neg_of_nonpos_of_neg h1 (mul_neg_of_pos_of_neg ?_ hneg)
      exact_mod_cast Nat.pos_of_ne_zero fun hj0 => h0 (by rw [hj, hj0, zero_smul])

namespace IsConsistentFamily

variable {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} {q : kˣ} {base Q : ι → ℝ} {m : ι → ℤ}

/-- In the positive chamber the series of an exponent with non-negative coordinates at the
exchangeable indices is the monomial. -/
theorem coeff_thetaTransport_of_pos (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) (hbase : IsGenericOn 0 base) (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ i ∈ ex, 0 < Q i) (hm : ∀ i ∈ ex, 0 ≤ m i) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (thetaTransport B q F m base Q) = if ν = 0 then 1 else 0 := by
  classical
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    set r := m + wallExponent B ν with hr
    obtain ⟨z, hz, hfar⟩ := exists_isFarPoint r ν
    have key := hF.coeff_thetaTransport_trans hB hbase (m := m) hQ hz ν
    rw [hF.coeff_thetaTransport_of_isFarPoint hB hbase hz hfar] at key
    let U : Set (ι → ℝ) :=
      ⋂ p ∈ ((Finset.Iic ν).filter fun p => 0 < wallHeight p r : Finset (ex →₀ ℕ)),
        {w | 0 < intPairing (wallNormal p) w}
    have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
      isOpen_lt continuous_const (continuous_intPairing _)
    have hmemQ : ∀ p ∈ (Finset.Iic ν).filter fun p => 0 < wallHeight p r,
        0 < intPairing (wallNormal p) Q ∧ 0 < intPairing (wallNormal p) z := by
      intro p hp
      obtain ⟨hp, hpr⟩ := Finset.mem_filter.1 hp
      refine ⟨intPairing_wallNormal_pos hQpos fun h => ?_,
        pos_of_mul_pos_right (hfar p (Finset.mem_Iic.1 hp) hpr.ne') (by exact_mod_cast hpr.le)⟩
      rw [h, wallHeight_zero] at hpr
      exact lt_irrefl _ hpr
    have hzero : (∀ m', MvPowerSeries.coeff 0 (pathTransport B q F Q z m') = 1) ∧
        (ν ≠ 0 → MvPowerSeries.coeff ν (pathTransport B q F Q z m) = 0) := by
      rcases eq_or_ne Q z with rfl | hne
      · rw [pathTransport_self]
        exact ⟨fun _ => MvPowerSeries.coeff_zero_one,
          fun h => by rw [MvPowerSeries.coeff_one, if_neg h]⟩
      obtain ⟨γ, hγ, h0, h1, hγU⟩ := exists_isGenericPath_segment hne hQ hz hU fun t ht => by
        refine Set.mem_iInter₂.2 fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := hmemQ p hp
        rw [Set.mem_ofPred_eq, intPairing_add_right, intPairing_smul_right, sub_eq_add_neg z Q,
          intPairing_add_right, ← neg_one_smul ℝ Q, intPairing_smul_right]
        rcases ht.1.eq_or_lt with rfl | ht0
        · linarith
        · nlinarith [mul_pos ht0 hp2, ht.2]
      subst h0 h1
      obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
      have hev := isEventSeq_crossingEvent hF.1 hts
      refine ⟨fun m' => ?_, fun hν => ?_⟩
      · rw [hF.coeff_pathTransport_eq hγ hne hts (by simp),
          coeff_eventProduct_zero q hev]
      rw [hF.coeff_pathTransport_eq hγ hne hts le_rfl,
        ← coeff_eventProduct_filter q (fun d => decide (d ≤ ν)) hev
          (fun e _ he => decide_eq_true_iff.2 he) m le_rfl]
      by_contra hcne
      refine absurd (wallHeight_neg_of_coeff_eventProduct_ne_zero hB q
        (fun e he => hev e (List.mem_filter.1 he).1) (fun e he => ?_) hν hcne) (not_lt.2 ?_)
      · obtain ⟨he, hle⟩ := List.mem_filter.1 he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
        obtain ⟨⟨ht0, ht1⟩, -, -, hzt⟩ := hts.2.1 t ht
        by_contra! hpos
        have := Set.mem_iInter₂.1 (hγU t ⟨ht0.le, ht1.le⟩) (n t)
          (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (decide_eq_true_iff.1 hle), hpos⟩)
        rw [Set.mem_ofPred_eq, hzt] at this
        exact lt_irrefl _ this
      · have h1 := wallHeight_add_nsmul hB ν m 1
        rw [one_smul] at h1
        rw [h1, wallHeight_eq_sum]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hm j j.2) (Int.natCast_nonneg _)
    have hsum : (if ν = 0 then (1 : k) else 0) =
        MvPowerSeries.coeff ν (thetaTransport B q F m base Q) +
          if ν = 0 then 0 else MvPowerSeries.coeff ν (pathTransport B q F Q z m) := by
      rw [key]
      by_cases hν : ν = 0
      · subst hν
        simp [hzero.1, wallExponent_zero]
      · rw [if_neg hν, Finset.sum_eq_add (ν, 0) (0, ν)]
        · rw [show MvPowerSeries.coeff 0 (thetaTransport B q F m base Q) = 1 by
            rw [ih 0 (pos_iff_ne_zero.2 hν), if_pos rfl], one_mul, wallExponent_zero, add_zero]
          rw [hzero.1, mul_one]
        · simp [hν]
        · intro p hp hne
          have hp1 : p.1 < ν := lt_of_le_of_ne ((mem_antidiagonal.1 hp) ▸ le_self_add) fun h => hne.1
            (Prod.ext h (by simpa [h] using mem_antidiagonal.1 hp))
          rw [ih p.1 hp1, if_neg fun h => hne.2 (Prod.ext h (by
            simpa [h] using mem_antidiagonal.1 hp)), zero_mul]
        · simp
        · simp
    by_cases hν : ν = 0
    · rw [if_pos hν, if_pos hν, add_zero] at hsum
      rw [if_pos hν, ← hsum]
    · rw [if_neg hν, if_neg hν, hzero.2 hν, add_zero] at hsum
      rw [if_neg hν, ← hsum]

/-- In the positive chamber the series do not depend on the point. -/
theorem coeff_thetaTransport_eq_of_pos (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) (hbase : IsGenericOn 0 base) (hQ : IsGenericOn 0 Q)
    (hQpos : ∀ i ∈ ex, 0 < Q i) {Q' : ι → ℝ} (hQ' : IsGenericOn 0 Q')
    (hQ'pos : ∀ i ∈ ex, 0 < Q' i) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (thetaTransport B q F m base Q') =
      MvPowerSeries.coeff ν (thetaTransport B q F m base Q) :=
  hF.coeff_thetaTransport_congr hB hbase hQ hQ' fun _ _ hp0 =>
    mul_pos (intPairing_wallNormal_pos hQpos hp0) (intPairing_wallNormal_pos hQ'pos hp0)

end IsConsistentFamily

end Cluster
