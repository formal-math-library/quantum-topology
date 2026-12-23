/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.LineSumTransport
import Canon.Lemmas.Cluster.Scattering.PathTransport
import Canon.Lemmas.Cluster.Scattering.TruncSeries
import Canon.Lemmas.Cluster.Scattering.WallProduct

/-!
# Sums over broken lines of a consistent family

Let the wall functions of a diagram form a consistent family. For every exponent `m` there is a
series which, transported to any point, has coefficient zero at `z ^ (m + p*(ν))`, `ν ≠ 0`, far in
the direction of this exponent. Its transport is the sum over broken lines at every point; in
particular these sums at two points correspond under the transport, the theorem of Carl, Pumperla
and Siebert.

## Main definitions

* `Cluster.IsFarPoint`: a point with the signs of an exponent.
* `Cluster.thetaSeed`, `Cluster.thetaTransport`: the series and its transports.

## Main statements

* `Cluster.ScatteringDiagram.lineSum_eq_coeff_thetaTransport`;
* `Cluster.ScatteringDiagram.lineSum_pathTransport`;
* `Cluster.ScatteringDiagram.lineSum_of_isFarPoint`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]

/-- The point has the sign of `⟨n, r⟩` on every degree `n ≤ ν` where this is not zero. -/
def IsFarPoint (z : ι → ℝ) (r : ι → ℤ) (ν : ex →₀ ℕ) : Prop :=
  ∀ p ≤ ν, wallHeight p r ≠ 0 → 0 < (wallHeight p r : ℝ) * intPairing (wallNormal p) z

/-- There are far points on no rational hyperplane. -/
theorem exists_isFarPoint (r : ι → ℤ) (ν : ex →₀ ℕ) :
    ∃ z : ι → ℝ, IsGenericOn 0 z ∧ IsFarPoint z r ν := by
  classical
  let U : Set (ι → ℝ) :=
    ⋂ p ∈ ((Finset.Iic ν).filter fun p => wallHeight p r ≠ 0 : Finset (ex →₀ ℕ)),
      {z | 0 < (wallHeight p r : ℝ) * intPairing (wallNormal p) z}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _))
  have hrU : (fun i => (r i : ℝ)) ∈ U := Set.mem_iInter₂.2 fun p hp => by
    rw [Set.mem_ofPred_eq, intPairing_intCast, dotProduct_comm, ← wallHeight]
    exact mul_self_pos.2 (Int.cast_ne_zero.2 (Finset.mem_filter.1 hp).2)
  obtain ⟨z, hzU, hz⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left _) (hU.mem_nhds hrU)
  exact ⟨z, hz, fun p hp hne =>
    Set.mem_iInter₂.1 hzU p (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 hp, hne⟩)⟩

variable {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k} [DecidableEq ι] {B : Matrix ι ex ℤ} {q : kˣ}

/-- A crossing does not move an exponent of height zero. -/
theorem coeff_wallAutomorphism_of_wallHeight_eq_zero (q : kˣ) {n : ex →₀ ℕ} (hn : n ≠ 0)
    (f : PowerSeries k) (σ : SignType) {m : ι → ℤ} (hm : wallHeight n m = 0) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (wallAutomorphism q n f σ m) = if ν = 0 then 1 else 0 := by
  have h1 : crossingSeries q f 0 σ = 1 := by
    have hf : wallFactor q f 0 = 1 := by simp [wallFactor]
    rw [crossingSeries, hf]
    split_ifs
    · simpa using (left_inv_eq_right_inv (a := (1 : PowerSeries k))
        (PowerSeries.invOfUnit_mul 1 1 (by simp)) (one_mul 1))
    · rfl
  by_cases hν : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν
    rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul q hn, hm, h1, PowerSeries.coeff_one]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · rw [if_neg hj, mul_zero,
        if_neg fun h0 => hj (nsmul_injective_of_ne_zero hn (h0.trans (zero_smul ℕ n).symm))]
  · push Not at hν
    rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero q n _ m hν,
      if_neg fun h => hν 0 (h.trans (zero_smul ℕ n).symm)]

/-- Crossings of degrees of height zero on `m + p*(ν)` keep the coefficient at `ν`. -/
theorem coeff_crossingComp_eventProduct_of_wallHeight (hB : ∀ i j : ex, B i j = -B j i) (q : kˣ)
    {m : ι → ℤ} {ν : ex →₀ ℕ} {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)}
    (hl : IsEventSeq l) (hh : ∀ e ∈ l, wallHeight e.1 (m + wallExponent B ν) = 0)
    (G : (ι → ℤ) → MvPowerSeries ex k) :
    MvPowerSeries.coeff ν (crossingComp B (eventProduct B q l) G m) =
      MvPowerSeries.coeff ν (G m) := by
  induction l generalizing G with
  | nil => rw [eventProduct, crossingComp_one_left]
  | cons e l ih =>
    rw [eventProduct, ← crossingComp_assoc, ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
      (fun x hx => hh x (List.mem_cons_of_mem e hx)), coeff_crossingComp,
      Finset.sum_eq_single (ν, 0)]
    · rw [coeff_wallAutomorphism_zero q (hl e List.mem_cons_self).1 (hl e List.mem_cons_self).2,
        mul_one]
    · intro p hp hne
      obtain ⟨hn, hc⟩ := hl e List.mem_cons_self
      by_cases hj : ∃ j : ℕ, p.2 = j • e.1
      · obtain ⟨j, hj⟩ := hj
        have hm : wallHeight e.1 (m + wallExponent B p.1) = 0 := by
          rw [← hh e List.mem_cons_self, ← mem_antidiagonal.1 hp, hj, wallExponent_add,
            ← add_assoc, wallHeight_add_nsmul hB]
        rw [coeff_wallAutomorphism_of_wallHeight_eq_zero q hn _ _ hm,
          if_neg fun h => hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 hp) h), mul_zero]
      · push Not at hj
        rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero q _ _ _ hj, mul_zero]
    · simp

namespace IsConsistentFamily

/-- Between two far points of an exponent the transport keeps its coefficient. -/
theorem coeff_crossingComp_pathTransport_of_isFarPoint (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) {m : ι → ℤ} {ν : ex →₀ ℕ} {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b)
    (hfa : IsFarPoint a (m + wallExponent B ν) ν) (hfb : IsFarPoint b (m + wallExponent B ν) ν)
    (G : (ι → ℤ) → MvPowerSeries ex k) :
    MvPowerSeries.coeff ν (crossingComp B (pathTransport B q F a b) G m) =
      MvPowerSeries.coeff ν (G m) := by
  classical
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self, crossingComp_one_left]
  set r := m + wallExponent B ν with hr
  let U : Set (ι → ℝ) :=
    ⋂ p ∈ ((Finset.Iic ν).filter fun p => wallHeight p r ≠ 0 : Finset (ex →₀ ℕ)),
      {z | 0 < (wallHeight p r : ℝ) * intPairing (wallNormal p) z}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _))
  obtain ⟨γ, hγ, rfl, rfl, hγU⟩ := exists_isGenericPath_segment hne ha hb hU fun t ht => by
    refine Set.mem_iInter₂.2 fun p hp => ?_
    obtain ⟨hp, hpr⟩ := Finset.mem_filter.1 hp
    have h1 := hfa p (Finset.mem_Iic.1 hp) hpr
    have h2 := hfb p (Finset.mem_Iic.1 hp) hpr
    rw [Set.mem_ofPred_eq, intPairing_add_right, intPairing_smul_right, sub_eq_add_neg b a,
      intPairing_add_right, ← neg_one_smul ℝ a, intPairing_smul_right]
    rcases ht.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_pos h0 h2, ht.2]
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  have hev := isEventSeq_crossingEvent hF.1 hts
  rw [coeff_crossingComp, ← coeff_crossingComp_eventProduct_of_wallHeight hB q
    (l := (ts.map (crossingEvent F γ n)).filter fun e => decide (e.1 ≤ ν))
    (fun e he => hev e (List.mem_filter.1 he).1) (m := m) (ν := ν) (fun e he => ?_) G,
    coeff_crossingComp]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ ν := le_add_self.trans (mem_antidiagonal.1 hp).le
    rw [hF.coeff_pathTransport_eq hγ hne hts (Finsupp.degree_mono hp2),
      coeff_eventProduct_filter q (fun d => decide (d ≤ ν)) hev
        (fun e _ he => decide_eq_true_iff.2 he) _ hp2]
  · obtain ⟨he, hle⟩ := List.mem_filter.1 he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    obtain ⟨⟨h0, h1⟩, -, -, hz⟩ := hts.2.1 t ht
    by_contra hne'
    have h := Set.mem_iInter₂.1 (hγU t ⟨h0.le, h1.le⟩) (n t)
      (Finset.mem_filter.2 ⟨Finset.mem_Iic.2 (decide_eq_true_iff.1 hle), hne'⟩)
    rw [Set.mem_ofPred_eq, hz, mul_zero] at h
    exact lt_irrefl _ h

end IsConsistentFamily

/-! ### The series of an exponent -/

open Classical in
/-- The coefficients of the series of the exponent `m`, based at a point: they make the
coefficient at `ν ≠ 0` of the transport to a far point of `m + p*(ν)` vanish. -/
noncomputable def thetaSeed (B : Matrix ι ex ℤ) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) (m : ι → ℤ) (base : ι → ℝ) (ν : ex →₀ ℕ) : k :=
  if ν = 0 then 1 else
    -∑ p ∈ ((antidiagonal ν).filter fun p => p.2 ≠ 0).attach,
      thetaSeed B q F m base p.1.1 * MvPowerSeries.coeff p.1.2 (pathTransport B q F base
        (Classical.choose (exists_isFarPoint (m + wallExponent B ν) ν))
        (m + wallExponent B p.1.1))
termination_by ν.degree
decreasing_by
  obtain ⟨hp, hne⟩ := Finset.mem_filter.1 p.2
  have h := congrArg Finsupp.degree (mem_antidiagonal.1 hp)
  rw [map_add] at h
  have : p.1.2.degree ≠ 0 := fun h0 => hne ((Finsupp.degree_eq_zero_iff _).1 h0)
  omega

/-- The series of the exponent `m` based at a point. -/
noncomputable def thetaSeries (B : Matrix ι ex ℤ) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) (m : ι → ℤ) (base : ι → ℝ) : MvPowerSeries ex k :=
  thetaSeed B q F m base

/-- The series of the exponent `m` based at `base`, transported to `z`. -/
noncomputable def thetaTransport (B : Matrix ι ex ℤ) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) (m : ι → ℤ) (base z : ι → ℝ) :
    MvPowerSeries ex k :=
  crossingComp B (pathTransport B q F base z) (fun _ => thetaSeries B q F m base) m

namespace IsConsistentFamily

variable {m : ι → ℤ} {base : ι → ℝ}

/-- The transports of the series correspond. -/
theorem coeff_thetaTransport_trans (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) (hbase : IsGenericOn 0 base) {z z' : ι → ℝ}
    (hz : IsGenericOn 0 z) (hz' : IsGenericOn 0 z') (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (thetaTransport B q F m base z') =
      ∑ p ∈ antidiagonal ν, MvPowerSeries.coeff p.1 (thetaTransport B q F m base z) *
        MvPowerSeries.coeff p.2 (pathTransport B q F z z' (m + wallExponent B p.1)) := by
  rw [thetaTransport, ← hF.crossingComp_pathTransport hB hbase hz hz', ← crossingComp_assoc,
    coeff_crossingComp]
  rfl

/-- Far along an exponent its coefficient is that of the monomial `z ^ m`. -/
theorem coeff_thetaTransport_of_isFarPoint (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) (hbase : IsGenericOn 0 base) {z : ι → ℝ}
    (hz : IsGenericOn 0 z) {ν : ex →₀ ℕ} (hfar : IsFarPoint z (m + wallExponent B ν) ν) :
    MvPowerSeries.coeff ν (thetaTransport B q F m base z) = if ν = 0 then 1 else 0 := by
  classical
  obtain ⟨hf, hff⟩ := Classical.choose_spec (exists_isFarPoint (m + wallExponent B ν) ν)
  set f := Classical.choose (exists_isFarPoint (m + wallExponent B ν) ν) with hfdef
  have hzero : ∀ p, MvPowerSeries.coeff 0 (pathTransport B q F base f p) = 1 := by
    intro p
    rcases eq_or_ne base f with e | e
    · rw [← e, pathTransport_self, MvPowerSeries.coeff_one, if_pos rfl]
    · obtain ⟨γ, hγ, e0, e1, -⟩ :=
        exists_isGenericPath_segment e hbase hf isOpen_univ fun _ _ => trivial
      obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) 0
      rw [← e0, ← e1, hF.coeff_pathTransport_eq hγ (by rw [e0, e1]; exact e) hts (by simp),
        coeff_eventProduct_zero q (isEventSeq_crossingEvent hF.1 hts)]
  rw [thetaTransport, ← hF.crossingComp_pathTransport hB hbase hf hz, ← crossingComp_assoc,
    hF.coeff_crossingComp_pathTransport_of_isFarPoint hB hf hz hff hfar, coeff_crossingComp,
    ← Finset.sum_filter_add_sum_filter_not (antidiagonal ν) (fun p => p.2 ≠ 0)]
  have hlast : ((antidiagonal ν).filter fun p => ¬p.2 ≠ 0) = {(ν, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq, not_not]
    exact ⟨fun ⟨h, hb⟩ => ⟨by simpa [hb] using h, hb⟩, fun ⟨ha, hb⟩ => ⟨by simp [ha, hb], hb⟩⟩
  rw [hlast, Finset.sum_singleton, hzero, mul_one]
  have hc : ∀ μ, MvPowerSeries.coeff μ (thetaSeries B q F m base) = thetaSeed B q F m base μ :=
    fun _ => rfl
  simp only [hc]
  conv_lhs => arg 2; rw [thetaSeed]
  split_ifs with h
  · subst h
    simp [Finset.sum_filter]
  · rw [← hfdef]
    rw [Finset.sum_attach ((antidiagonal ν).filter fun p => p.2 ≠ 0) fun p =>
      thetaSeed B q F m base p.1 *
        MvPowerSeries.coeff p.2 (pathTransport B q F base f (m + wallExponent B p.1))]
    exact add_neg_cancel _

/-- A transported coefficient only depends on the signs on the degrees below it. -/
theorem coeff_thetaTransport_congr (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) (hbase : IsGenericOn 0 base) {z z' : ι → ℝ}
    (hz : IsGenericOn 0 z) (hz' : IsGenericOn 0 z') {ν : ex →₀ ℕ}
    (hzz : ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) z') :
    MvPowerSeries.coeff ν (thetaTransport B q F m base z') =
      MvPowerSeries.coeff ν (thetaTransport B q F m base z) := by
  classical
  rw [hF.coeff_thetaTransport_trans hB hbase hz hz', Finset.sum_eq_single (ν, 0)]
  · rw [hF.coeff_pathTransport_of_sign hz hz' hzz _ zero_le, if_pos rfl, mul_one]
  · intro p hp hne
    rw [hF.coeff_pathTransport_of_sign hz hz' hzz _
      (le_add_self.trans (mem_antidiagonal.1 hp).le),
      if_neg fun h => hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 hp) h), mul_zero]
  · simp

end IsConsistentFamily

/-! ### The sums over broken lines -/

namespace ScatteringDiagram

open Classical in
/-- The transported coefficient at a point of the sector of `z`. -/
noncomputable def sectorTransport (𝔇 : ScatteringDiagram B k) (q : kˣ) (m : ι → ℤ)
    (base z : ι → ℝ) (ν : ex →₀ ℕ) : k :=
  if h : ∃ z', IsGenericOn 0 z' ∧
      ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) z' then
    MvPowerSeries.coeff ν (thetaTransport B q 𝔇.wallFunctionAt m base h.choose)
  else 0

variable {𝔇 : ScatteringDiagram B k} {m : ι → ℤ}

/-- The transported coefficient at any point of the sector. -/
theorem sectorTransport_eq (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {base : ι → ℝ} (hbase : IsGenericOn 0 base)
    {z z' : ι → ℝ} (hz' : IsGenericOn 0 z') {ν : ex →₀ ℕ}
    (hzz : ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) z') :
    𝔇.sectorTransport q m base z ν =
      MvPowerSeries.coeff ν (thetaTransport B q 𝔇.wallFunctionAt m base z') := by
  have h : ∃ w, IsGenericOn 0 w ∧
      ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) w :=
    ⟨z', hz', hzz⟩
  rw [sectorTransport, dif_pos h]
  refine hF.coeff_thetaTransport_congr hB hbase hz' h.choose_spec.1 fun p hp hp0 => ?_
  have h1 := hzz p hp hp0
  have h2 := h.choose_spec.2 p hp hp0
  nlinarith [mul_pos h1 h2, mul_self_pos.2 (left_ne_zero_of_mul h1.ne')]

/-- Where no degree below `ν` vanishes there is a point of the sector on no rational
hyperplane. -/
theorem exists_isGenericOn_zero_sector {z : ι → ℝ} {ν : ex →₀ ℕ}
    (hz : ∀ p ≤ ν, p ≠ 0 → intPairing (wallNormal p) z ≠ 0) :
    ∃ z', IsGenericOn 0 z' ∧
      ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) z' := by
  classical
  let U : Set (ι → ℝ) := ⋂ p ∈ ((Finset.Iic ν).erase 0 : Finset (ex →₀ ℕ)),
    {w | 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) w}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _))
  have hzU : z ∈ U := Set.mem_iInter₂.2 fun p hp => by
    obtain ⟨hp0, hp⟩ := Finset.mem_erase.1 hp
    exact mul_self_pos.2 (hz p (Finset.mem_Iic.1 hp) hp0)
  obtain ⟨w, hwU, hw⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left _) (hU.mem_nhds hzU)
  exact ⟨w, hw, fun p hp hp0 =>
    Set.mem_iInter₂.1 hwU p (Finset.mem_erase.2 ⟨hp0, Finset.mem_Iic.2 hp⟩)⟩

open Classical in
/-- At a generic point of a hyperplane the transported coefficient changes by the bends. -/
theorem sectorTransport_cross (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {base : ι → ℝ} (hbase : IsGenericOn 0 base)
    {ν n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hh : wallHeight n (m + wallExponent B ν) ≠ 0) {x z₀ z₁ : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (hz₀ : IsBehind z₀ x (-(m + wallExponent B ν)) ν)
    (hz₁ : IsBehind z₁ x (m + wallExponent B ν) ν) :
    𝔇.sectorTransport q m base z₀ ν = 𝔇.sectorTransport q m base z₁ ν +
      ∑ p ∈ (bendDegrees ν).filter (fun p => p.1 = n),
        𝔇.sectorTransport q m base z₁ (ν - p.2 • p.1) *
          𝔇.bendCoeff q x p.1 (m + wallExponent B (ν - p.2 • p.1)) p.2 := by
  have hn0 := ne_zero_of_gcd_eq_one hn
  set r := m + wallExponent B ν with hr
  have hne : ∀ (z : ι → ℝ) (e : ι → ℤ), IsBehind z x e ν →
      ∀ p ≤ ν, p ≠ 0 → intPairing (wallNormal p) z ≠ 0 := by
    intro z e hz p hp hp0 h0
    obtain ⟨h1, h2⟩ := hz p hp hp0
    by_cases hpx : intPairing (wallNormal p) x = 0
    · simpa [h0] using h2 hpx
    · simpa [h0] using h1 hpx
  obtain ⟨a, ha, haz⟩ := exists_isGenericOn_zero_sector (hne z₁ _ hz₁)
  obtain ⟨b, hb, hbz⟩ := exists_isGenericOn_zero_sector (hne z₀ _ hz₀)
  have hside : ∀ (z w : ι → ℝ) (e : ι → ℤ), IsBehind z x e ν → wallHeight n e ≠ 0 →
      (∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) z * intPairing (wallNormal p) w) →
      ∀ p ≤ ν, p ≠ 0 →
        (intPairing (wallNormal p) x ≠ 0 →
          0 < intPairing (wallNormal p) w * intPairing (wallNormal p) x) ∧
        (intPairing (wallNormal p) x = 0 →
          SignType.sign (intPairing (wallNormal p) w) = SignType.sign (wallHeight n e)) := by
    intro z w e hz he hw p hp hp0
    obtain ⟨h1, h2⟩ := hz p hp hp0
    have h3 := hw p hp hp0
    refine ⟨fun hpx => ?_, fun hpx => ?_⟩
    · have h4 := h1 hpx
      nlinarith [mul_pos h3 h4, mul_self_pos.2 (left_ne_zero_of_mul h3.ne')]
    · obtain ⟨c, rfl⟩ := hx.exists_eq_nsmul hn hpx
      have h4 := h2 hpx
      rw [wallHeight_nsmul_left, intPairing_wallNormal_nsmul, Int.cast_mul, Int.cast_natCast]
        at h4
      rw [intPairing_wallNormal_nsmul, intPairing_wallNormal_nsmul] at h3
      have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hp0 (by simp [h]))
      rw [intPairing_wallNormal_nsmul, sign_mul, sign_pos hc, one_mul]
      have h5 : 0 < (wallHeight n e : ℝ) * intPairing (wallNormal n) w := by
        refine pos_of_mul_pos_left (b := intPairing (wallNormal n) z * intPairing (wallNormal n) z)
          ?_ (mul_self_nonneg _)
        nlinarith [mul_pos h3 h4, mul_pos (mul_pos hc hc) (mul_pos hc hc)]
      rcases lt_or_gt_of_ne he with h' | h'
      · rw [sign_neg h', sign_neg (neg_of_mul_pos_right h5 (Int.cast_nonpos.2 h'.le))]
      · rw [sign_pos h', sign_pos ((pos_iff_pos_of_mul_pos h5).1 (Int.cast_pos.2 h'))]
  have hneg : wallHeight n (-r) = -wallHeight n r := neg_dotProduct _ _
  have hsneg : SignType.sign (wallHeight n (-r)) = -SignType.sign (wallHeight n r) := by
    rw [hneg, Left.sign_neg]
  have hσ : -SignType.sign (wallHeight n r) ≠ 0 := by
    rcases lt_or_gt_of_ne hh with h | h
    · rw [sign_neg h]; decide
    · rw [sign_pos h]; decide
  have hfirst : ∀ μ ≤ ν, 𝔇.sectorTransport q m base z₁ μ =
      MvPowerSeries.coeff μ (thetaTransport B q 𝔇.wallFunctionAt m base a) := fun μ hμ =>
    sectorTransport_eq hB hF hbase ha fun p hp => haz p (hp.trans hμ)
  rw [sectorTransport_eq hB hF hbase hb hbz, hF.coeff_thetaTransport_trans hB hbase ha hb,
    ← Finset.sum_erase_add _ _ (a := (ν, 0)) (mem_antidiagonal.2 (add_zero ν))]
  have hT : ∀ p ∈ antidiagonal ν, MvPowerSeries.coeff p.2
      (pathTransport B q 𝔇.wallFunctionAt a b (m + wallExponent B p.1)) =
      MvPowerSeries.coeff p.2 (wallAutomorphism q n (𝔇.wallFunctionAt n x)
        (-SignType.sign (wallHeight n r)) (m + wallExponent B p.1)) := fun p hp =>
    hF.coeff_pathTransport_cross hB hn hx ha hb hσ
      (fun d hd hd0 => by simpa using hside z₁ a r hz₁ hh haz d hd hd0)
      (fun d hd hd0 => hsneg ▸ hside z₀ b (-r) hz₀ (by rw [hneg]; exact neg_ne_zero.2 hh) hbz
        d hd hd0)
      _ (le_add_self.trans (mem_antidiagonal.1 hp).le)
  rw [hT (ν, 0) (mem_antidiagonal.2 (add_zero ν)),
    coeff_wallAutomorphism_zero q hn0 (hF.1 n x), mul_one, ← hfirst ν le_rfl, add_comm]
  congr 1
  have hheight : ∀ j : ℕ, j • n ≤ ν →
      wallHeight n (m + wallExponent B (ν - j • n)) = wallHeight n r := fun j hj => by
    conv_rhs => rw [hr, ← tsub_add_cancel_of_le hj, wallExponent_add, ← add_assoc,
      wallHeight_add_nsmul hB]
  have hbend : ∀ j : ℕ, j • n ≤ ν → MvPowerSeries.coeff (j • n) (wallAutomorphism q n
      (𝔇.wallFunctionAt n x) (-SignType.sign (wallHeight n r))
        (m + wallExponent B (ν - j • n))) =
      𝔇.bendCoeff q x n (m + wallExponent B (ν - j • n)) j := by
    intro j hj
    rw [bendCoeff_eq_wallProductAt, coeff_wallAutomorphism_congr q hn0 (hF.1 n x)
      (𝔇.constantCoeff_wallProductAt (j * n.degree) x) _ _ (fun i hi => ?_), wallAutomorphism,
      coeff_monomialAutomorphism_nsmul _ hn0, crossingSeries, hheight j hj, if_neg]
    · rcases lt_or_gt_of_ne hh with h | h
      · rw [sign_neg h]; decide
      · rw [sign_pos h]; decide
    · rw [map_nsmul, smul_eq_mul] at hi
      exact 𝔇.coeff_wallFunctionAt hn hx hi
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (ν - p.2 • p.1, p.2 • p.1))
    (fun p hp _ => ?_) (fun p hp _ p' hp' _ he => ?_) (fun s hs hne => ?_) fun p hp _ => ?_
  · obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨hj, -, hle⟩ := mem_bendDegrees.1 hp
    refine Finset.mem_erase.2 ⟨fun he => ?_, mem_antidiagonal.2 (tsub_add_cancel_of_le hle)⟩
    have h2 := congrArg Prod.snd he
    simp only [hp1] at h2
    exact hj.ne' (nsmul_injective_of_ne_zero hn0 (h2.trans (zero_smul ℕ n).symm))
  · obtain ⟨-, hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, hp1'⟩ := Finset.mem_filter.1 hp'
    have h2 := congrArg Prod.snd he
    simp only [hp1, hp1'] at h2
    exact Prod.ext (hp1.trans hp1'.symm) (nsmul_injective_of_ne_zero hn0 h2)
  · obtain ⟨hne0, hs⟩ := Finset.mem_erase.1 hs
    have hs' := mem_antidiagonal.1 hs
    obtain ⟨j, hj⟩ : ∃ j : ℕ, s.2 = j • n := by
      by_contra hc
      push Not at hc
      refine hne ?_
      rw [hT s hs, wallAutomorphism, coeff_monomialAutomorphism_eq_zero _ n _ _ hc, mul_zero]
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => hne0 (by
      rw [h0, zero_smul] at hj
      rw [hj, add_zero] at hs'
      exact Prod.ext hs' hj)
    have hle : j • n ≤ ν := by rw [← hj, ← hs']; exact le_add_self
    have hs1 : ν - j • n = s.1 := by rw [← hj, ← hs', add_tsub_cancel_right]
    refine ⟨(n, j), Finset.mem_filter.2 ⟨mem_bendDegrees.2 ⟨hj0, hn, hle⟩, rfl⟩, ?_,
      Prod.ext hs1 hj.symm⟩
    simp only
    rw [hfirst _ tsub_le_self, ← hbend j hle, hs1, ← hj, ← hT s hs]
    exact hne
  · obtain ⟨hp', hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, hle⟩ := mem_bendDegrees.1 hp'
    rw [hfirst _ tsub_le_self, hT _ (mem_antidiagonal.2 (tsub_add_cancel_of_le hle)), hp1]
    rw [hp1] at hle
    rw [hbend _ hle]

/-- The sum over broken lines that arrive at a point is the transported coefficient just behind
it. -/
theorem lineSum_eq_coeff_thetaTransport (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {base : ι → ℝ} (hbase : IsGenericOn 0 base)
    {ν : ex →₀ ℕ} {y z : ι → ℝ} (hy : IsArrivalPoint y (m + wallExponent B ν))
    (hz : IsGenericOn 0 z) (hzy : IsBehind z y (m + wallExponent B ν) ν) :
    𝔇.lineSum q m y ν =
      MvPowerSeries.coeff ν (thetaTransport B q 𝔇.wallFunctionAt m base z) := by
  rw [← sectorTransport_eq hB hF hbase hz fun p _ hp0 =>
    mul_self_pos.2 fun h => wallNormal_ne_zero hp0 (hz.eq_zero h)]
  refine map_lineSum_eq hB (RingHom.id k) (fun w μ => 𝔇.sectorTransport q m base w μ)
    (fun μ w w' hww => ?_) (fun μ w hw => ?_)
    (fun μ n hn _ hh x w₀ w₁ hx h₀ h₁ => sectorTransport_cross hB hF hbase hn hh hx h₀ h₁)
    ν y z hy hzy
  · obtain ⟨a, ha, haw⟩ := exists_isGenericOn_zero_sector (z := w) fun p hp hp0 =>
      left_ne_zero_of_mul (hww p hp hp0).ne'
    rw [sectorTransport_eq hB hF hbase ha haw, sectorTransport_eq hB hF hbase ha]
    intro p hp hp0
    have h1 := haw p hp hp0
    have h2 := hww p hp hp0
    nlinarith [mul_pos h1 h2, mul_self_pos.2 (left_ne_zero_of_mul h2.ne')]
  · obtain ⟨a, ha, haw⟩ := exists_isGenericOn_zero_sector fun p hp hp0 => (hw p hp hp0).1
    rw [sectorTransport_eq hB hF hbase ha haw,
      hF.coeff_thetaTransport_of_isFarPoint hB hbase ha fun p hp hpr => ?_]
    have hp0 : p ≠ 0 := fun h => hpr (by rw [h, wallHeight_zero])
    obtain ⟨h1, h2⟩ := hw p hp hp0
    have h3 := haw p hp hp0
    have h4 : 0 < (wallHeight p (m + wallExponent B μ) : ℝ) * intPairing (wallNormal p) w :=
      h2.lt_of_ne (mul_ne_zero (Int.cast_ne_zero.2 hpr) h1).symm
    nlinarith [mul_pos h3 h4, mul_self_pos.2 h1]

/-- **Theorem of Carl, Pumperla and Siebert.** The sums over broken lines at two points on no
rational hyperplane correspond under the transport between them. -/
theorem lineSum_pathTransport (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) (m : ι → ℤ) {Q Q' : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQ' : IsGenericOn 0 Q') (ν : ex →₀ ℕ) :
    𝔇.lineSum q m Q' ν = ∑ p ∈ antidiagonal ν, 𝔇.lineSum q m Q p.1 *
      MvPowerSeries.coeff p.2 (pathTransport B q 𝔇.wallFunctionAt Q Q'
        (m + wallExponent B p.1)) := by
  rw [lineSum_eq_coeff_thetaTransport hB hF hQ (hQ'.isArrivalPoint _) hQ'
      (hQ'.isBehind_self _ _), hF.coeff_thetaTransport_trans hB hQ hQ hQ']
  exact Finset.sum_congr rfl fun p _ => by
    rw [lineSum_eq_coeff_thetaTransport hB hF hQ (hQ.isArrivalPoint _) hQ (hQ.isBehind_self _ _)]

/-- At a far point of the final exponent there is no broken line with a bend. -/
theorem lineSum_of_isFarPoint (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q 𝔇.wallFunctionAt) {m : ι → ℤ} {ν : ex →₀ ℕ} {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hfar : IsFarPoint Q (m + wallExponent B ν) ν) :
    𝔇.lineSum q m Q ν = if ν = 0 then 1 else 0 := by
  rw [lineSum_eq_coeff_thetaTransport hB hF hQ (hQ.isArrivalPoint _) hQ (hQ.isBehind_self _ _),
    hF.coeff_thetaTransport_of_isFarPoint hB hQ hQ hfar]

end ScatteringDiagram

end Cluster
