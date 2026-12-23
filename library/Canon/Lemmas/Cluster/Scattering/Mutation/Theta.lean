/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Cross
import Canon.Lemmas.Cluster.Scattering.Mutation.WallsInvariance

/-!
# Mutation invariance of theta functions

On the side `e` of the hyperplane of `e k` the series of an exponent `m` is that of the exponent
`mutationPoint B d k e m` of the mutated seed, with the coordinate at `k` of the degrees reflected
in `∑ i, c i * n i + s`. This holds far along `r = m + p*(ν)` for a side containing `r`, and the
crossing of the hyperplane of `e k`, a binomial convolution on each layer, carries it to the
other side.

## Main statements

* `Cluster.IsClusterFamily.coeff_thetaTransport_shear`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {d : ι → ℕ+} {k : ex} {e : ℤ}

/-- The coordinate at `k` of the exponent in the new seed. -/
@[simp] theorem mutationPoint_self (hB : ∀ i j : ex, B i j = -B j i) (d : ι → ℕ+)
    (k : ex) (e : ℤ) (m : ι → ℤ) : mutationPoint B d k e m k = -m k := by
  have hkk : B k k = 0 := by have := hB k k; omega
  simp [mutationPoint, hkk]

/-- Back from the new seed the exponent is reflected as far. -/
theorem mutationExponent_mutationPoint (hB : ∀ i j : ex, B i j = -B j i) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    mutationExponent d k (-e) (mutationPoint B d k e m) = mutationExponent d k e m := by
  rw [mutationExponent, mutationExponent, mutationPoint_self hB, mul_neg,
    Int.neg_ediv_of_dvd (hm k), neg_mul_neg]

/-- The exponent in the new seed goes back to the exponent. -/
theorem mutationPoint_mutationPoint (hB : ∀ i j : ex, B i j = -B j i) (hd : HasMultipliers B d)
    {m : ι → ℤ} (hm : IsMultiplierExponent d m) :
    mutationPoint (shearMatrix B k (mutationShift B d k e)) d k (-e) (mutationPoint B d k e m) =
      m := by
  have hkk : B k k = 0 := by have := hB k k; omega
  funext i
  conv_lhs => rw [mutationPoint, mutationShift_shearMatrix hd, mutationExponent_mutationPoint hB hm]
  rcases eq_or_ne i (k : ι) with rfl | hi
  · simp [hkk, mutationPoint_self hB, shearMatrix]
  · rw [Pi.add_apply, shearPoint_of_ne hi, mutationPoint_self hB, mutationPoint, Pi.add_apply,
      shearPoint_of_ne hi, show shearMatrix B k (mutationShift B d k e) i k = -B i k by
        simp [shearMatrix]]
    ring

/-- The exponent in the new seed has the multipliers. -/
theorem isMultiplierExponent_mutationPoint (hd : HasMultipliers B d) {m : ι → ℤ}
    (hm : IsMultiplierExponent d m) :
    IsMultiplierExponent d (mutationPoint B d k e m) := by
  intro i
  have hD : (multiplierLcm d : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)
  simp only [mutationPoint, Pi.add_apply, mul_add]
  refine dvd_add ?_ ?_
  · rcases eq_or_ne i (k : ι) with rfl | hi
    · rw [shearPoint_self, mul_neg, dvd_neg]
      exact hm _
    · rw [shearPoint_of_ne hi, mul_add]
      refine dvd_add (hm i) ?_
      obtain ⟨u, hu⟩ := (hd i k).1
      obtain ⟨a, ha⟩ := (hd i k).2
      obtain ⟨v, hv⟩ := hm k
      rw [mutationShift, ha, Int.mul_ediv_cancel_left _ hD]
      rcases le_total 0 (e * a) with h0 | h0
      · rw [Int.toNat_of_nonneg h0]
        refine ⟨e * u * v, mul_right_cancel₀ hD ?_⟩
        linear_combination (-((d i : ℕ) : ℤ) * e * m k) * ha + ((d k : ℕ) * e * m k) * hu +
          ((multiplierLcm d : ℤ) * u * e) * hv
      · rw [Int.toNat_eq_zero.2 h0]
        simp
  · rw [mul_left_comm]
    exact (hd i k).1.mul_left _

variable {K : Type*} [Field K] [CharZero K] {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}
  {m : ι → ℤ} {base base' : ι → ℝ}

namespace IsClusterFamily

/-- On a side the discrepancy of the series in a layer does not depend on the point, once they
agree in the lower layers. -/
theorem coeff_thetaTransport_sub_congr (hF : IsClusterFamily B d F) (he : e = 1 ∨ e = -1)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F')
    (hbase : IsGenericOn 0 base) (hbase' : IsGenericOn 0 base') {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (hae : 0 < (e : ℝ) * a k)
    (hbe : 0 < (e : ℝ) * b k) {ν : ex →₀ ℕ}
    (hlow : ShearAgree k (mutationShift B d k e) (mutationExponent d k e m) (· < offDegree k ν)
      (fun μ => MvPowerSeries.coeff μ (thetaTransport B 1 F m base a))
      fun μ => MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
        (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) a))) :
    MvPowerSeries.coeff ν (thetaTransport B 1 F m base b) -
        shearExtend k (mutationShift B d k e) (mutationExponent d k e m) (fun μ =>
          MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
            (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) b))) ν =
      MvPowerSeries.coeff ν (thetaTransport B 1 F m base a) -
        shearExtend k (mutationShift B d k e) (mutationExponent d k e m) (fun μ =>
          MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
            (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) a))) ν := by
  set c := mutationShift B d k e
  set m' := mutationPoint B d k e m with hm'
  set s := mutationExponent d k e m
  have h := coeff_crossingComp_sub_shearExtend_of_agree (k := k) (c := c) (s := s) (m := m)
    (m' := m') (D := offDegree k ν)
    (Y := fun _ => thetaTransport B 1 F m base a)
    (Y' := fun _ => thetaTransport (shearMatrix B k c) 1 F' m' base' (shearPoint (k : ι) c a))
    (Θ := pathTransport B 1 F a b)
    (Θ' := pathTransport (shearMatrix B k c) 1 F' (shearPoint (k : ι) c a)
      (shearPoint (k : ι) c b))
    hF.skew (mutationShift_self hF.skew d k e) (by rw [hm']; rfl) hlow
    (hF.mapShearAgree_pathTransport he hF' _ ha hb hae hbe)
    (fun _ => hF.consistent.coeff_pathTransport_zero ha hb _) (ν := ν) rfl
  refine Eq.trans ?_ h
  have h₁ : MvPowerSeries.coeff ν (thetaTransport B 1 F m base b) =
      MvPowerSeries.coeff ν (crossingComp B (pathTransport B 1 F a b)
        (fun _ => thetaTransport B 1 F m base a) m) := by
    rw [hF.consistent.coeff_thetaTransport_trans hF.skew hbase ha hb, coeff_crossingComp]
  have h₂ : (fun μ => MvPowerSeries.coeff μ
        (thetaTransport (shearMatrix B k c) 1 F' m' base' (shearPoint (k : ι) c b))) =
      fun μ => MvPowerSeries.coeff μ (crossingComp (shearMatrix B k c)
        (pathTransport (shearMatrix B k c) 1 F' (shearPoint (k : ι) c a) (shearPoint (k : ι) c b))
        (fun _ => thetaTransport (shearMatrix B k c) 1 F' m' base' (shearPoint (k : ι) c a))
        m') := funext fun μ => by
    rw [hF'.consistent.coeff_thetaTransport_trans hF'.skew hbase' (ha.shear_zero _ c)
      (hb.shear_zero _ c), coeff_crossingComp]
  rw [h₁, h₂]

/-- If `m + p*(ν)` is on the closed side, the series agree at `ν`. -/
theorem coeff_thetaTransport_shear_of_incoming (hF : IsClusterFamily B d F)
    (he : e = 1 ∨ e = -1) (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F')
    (hm : IsMultiplierExponent d m) (hbase : IsGenericOn 0 base) (hbase' : IsGenericOn 0 base')
    {ν : ex →₀ ℕ}
    (hlow : ∀ a : ι → ℝ, IsGenericOn 0 a → 0 < (e : ℝ) * a k → ShearAgree k (mutationShift B d k e)
      (mutationExponent d k e m) (· < offDegree k ν)
      (fun μ => MvPowerSeries.coeff μ (thetaTransport B 1 F m base a))
      fun μ => MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
        (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) a)))
    (hr : 0 ≤ e * (m + wallExponent B ν) k) {z : ι → ℝ} (hz : IsGenericOn 0 z)
    (hze : 0 < (e : ℝ) * z k) :
    MvPowerSeries.coeff ν (thetaTransport B 1 F m base z) =
      shearExtend k (mutationShift B d k e) (mutationExponent d k e m) (fun μ =>
        MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
          (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) z))) ν := by
  classical
  set c := mutationShift B d k e
  set m' := mutationPoint B d k e m with hm'
  set s := mutationExponent d k e m with hs
  set B' := shearMatrix B k c
  have hck : c k = 0 := mutationShift_self hF.skew d k e
  have heR : (e : ℝ) ≠ 0 := by rcases he with h | h <;> simp [h]
  set r := m + wallExponent B ν with hrdef
  set ν' := shearDegree k c s ν with hν'
  let S : Finset (ι → ℤ) := (Finset.Iic ν).image (fun p => (wallNormal p : ι → ℤ)) ∪
    (Finset.Iic ν').image fun p => shearCovector (k : ι) c (wallNormal p)
  obtain ⟨w, hw, hwe, hwS⟩ := exists_isGenericOn_zero_side (k := k) (x := fun i => (r i : ℝ))
    (e := (e : ℝ)) (by exact_mod_cast hr) heR S
  have hpair : ∀ (p : ex →₀ ℕ) (v : ι → ℤ),
      intPairing (wallNormal p) (fun i => (v i : ℝ)) = (wallHeight p v : ℝ) := fun p v => by
    rw [intPairing_intCast, dotProduct_comm]
    rfl
  have hfar : IsFarPoint w r ν := fun p hp hne => by
    have h := hwS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 hp)))
      (by rw [hpair]; exact Int.cast_ne_zero.2 hne)
    rwa [hpair, mul_comm] at h
  have hfar' : ν k ≤ shearBound c ν + s →
      IsFarPoint (shearPoint (k : ι) c w) (m' + wallExponent B' ν') ν' := fun hle p hp hne => by
    rw [hν', ← shearPoint_add_wallExponent hF.skew hck (s := s) (m := m) (m' := m')
      (by rw [hm']; rfl) hle, ← hrdef] at hne ⊢
    have key : ∀ v : ι → ℝ, intPairing (wallNormal p) (shearPoint (k : ι) c v) =
        intPairing (shearCovector (k : ι) c (wallNormal p)) v := fun v => by
      rw [← intPairing_shearCovector (k : ι) c (shearCovector (k : ι) c (wallNormal p)),
        shearCovector_shearCovector]
    have hr' : (wallHeight p (shearPoint (k : ι) c r) : ℝ) =
        intPairing (shearCovector (k : ι) c (wallNormal p)) fun i => (r i : ℝ) := by
      rw [← key, shearPoint_intCast, hpair]
    rw [hr', key, mul_comm]
    exact hwS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 hp)))
      (by rw [← hr']; exact Int.cast_ne_zero.2 hne)
  rw [← sub_eq_zero, hF.coeff_thetaTransport_sub_congr he hF' hbase hbase' hw hz hwe hze
    (hlow w hw hwe), hF.consistent.coeff_thetaTransport_of_isFarPoint hF.skew hbase hw hfar,
    sub_eq_zero, shearExtend]
  -- at the degree zero of either family the reflection is trivial
  have hzero : ν = 0 ∨ (ν k ≤ shearBound c ν + s ∧ ν' = 0) → s = 0 := by
    intro h
    have hP : wallExponent B ν k = 0 := by
      rcases h with rfl | ⟨-, h⟩
      · simp [wallExponent_zero]
      · rw [← wallExponent_update_self hF.skew ν (shearBound c ν + s - ν k),
          show ν.update k (shearBound c ν + s - ν k) = ν' from rfl, h, wallExponent_zero,
          Pi.zero_apply]
    rw [hrdef, Pi.add_apply, hP, add_zero] at hr
    rw [hs, mutationExponent, Int.toNat_eq_zero, neg_mul, Left.neg_nonpos_iff]
    obtain ⟨u, hu⟩ := hm k
    have hD : (0 : ℤ) < multiplierLcm d :=
      Int.natCast_pos.2 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
    rw [hu, Int.mul_ediv_cancel_left _ hD.ne']
    have h2 : (multiplierLcm d : ℤ) * (e * u) = (d k : ℕ) * (e * m k) := by
      linear_combination -e * hu
    nlinarith [mul_nonneg (Int.natCast_nonneg (d k : ℕ)) hr]
  split_ifs with hν0 hle hle
  · have hs0 := hzero (Or.inl hν0)
    have h' := (hfar' hle)
    rw [hF'.consistent.coeff_thetaTransport_of_isFarPoint hF'.skew hbase' (hw.shear_zero _ c) h',
      if_pos]
    rw [hν', hν0, hs0, shearDegree_zero]
  · exact absurd (by simp [hν0]) hle
  · have h' := (hfar' hle)
    rw [hF'.consistent.coeff_thetaTransport_of_isFarPoint hF'.skew hbase' (hw.shear_zero _ c) h',
      if_neg fun h0 => hν0 ?_]
    rw [← shearDegree_shearDegree hck hle, ← hν', h0]
    change shearDegree k c s 0 = 0
    rw [hzero (Or.inr ⟨hle, h0⟩), shearDegree_zero]
  · rfl

/-- The series of an exponent on a side is the sheared series of the exponent in the mutated
seed. -/
theorem coeff_thetaTransport_shear (hF : IsClusterFamily B d F) (k : ex) {e : ℤ}
    (he : e = 1 ∨ e = -1) (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F')
    (hm : IsMultiplierExponent d m) (hbase : IsGenericOn 0 base) (hbase' : IsGenericOn 0 base')
    {z : ι → ℝ} (hz : IsGenericOn 0 z) (hze : 0 < (e : ℝ) * z k) (ν : ex →₀ ℕ) :
    MvPowerSeries.coeff ν (thetaTransport B 1 F m base z) =
      if ν k ≤ shearBound (mutationShift B d k e) ν + mutationExponent d k e m then
        MvPowerSeries.coeff
          (shearDegree k (mutationShift B d k e) (mutationExponent d k e m) ν)
          (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
            (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) z))
      else 0 := by
  suffices h : ∀ D, ∀ {B : Matrix ι ex ℤ} {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K} {e : ℤ}
      {m : ι → ℤ} {base base' z : ι → ℝ}, IsClusterFamily B d F → (e = 1 ∨ e = -1) →
      IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F' →
      IsMultiplierExponent d m → IsGenericOn 0 base → IsGenericOn 0 base' → IsGenericOn 0 z →
      0 < (e : ℝ) * z k → ∀ ν, offDegree k ν = D →
        MvPowerSeries.coeff ν (thetaTransport B 1 F m base z) =
          shearExtend k (mutationShift B d k e) (mutationExponent d k e m) (fun μ =>
            MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
              (mutationPoint B d k e m) base' (shearPoint (k : ι) (mutationShift B d k e) z))) ν by
    exact h _ hF he hF' hm hbase hbase' hz hze ν rfl
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
  intro B F F' e m base base' z hF he hF' hm hbase hbase' hz hze ν hν
  have hskew := hF.skew
  have hd := hF.multipliers
  -- both families agree in the lower layers, on each side
  have hlow : ∀ f : ℤ, f = 1 ∨ f = -1 →
      IsClusterFamily (shearMatrix B k (mutationShift B d k f)) d F' →
      ∀ a : ι → ℝ, IsGenericOn 0 a → 0 < (f : ℝ) * a k → ShearAgree k (mutationShift B d k f)
        (mutationExponent d k f m) (· < D)
        (fun μ => MvPowerSeries.coeff μ (thetaTransport B 1 F m base a))
        fun μ => MvPowerSeries.coeff μ (thetaTransport (shearMatrix B k (mutationShift B d k f)) 1
          F' (mutationPoint B d k f m) base' (shearPoint (k : ι) (mutationShift B d k f) a)) := by
    intro f hf hG a ha hae μ hμ
    refine ⟨ih _ hμ hF hf hG hm hbase hbase' ha hae μ rfl, ?_⟩
    have h := @ih _ hμ (shearMatrix B k (mutationShift B d k f)) F' F (-f) (mutationPoint B d k f m)
      base' base (shearPoint (k : ι) (mutationShift B d k f) a) hG (by omega)
      (by rwa [mutationShift_shearMatrix hd, shearMatrix_shearMatrix])
      (isMultiplierExponent_mutationPoint hd hm) hbase' hbase (ha.shear_zero _ _)
      (by rw [shearPoint_self, Int.cast_neg]; linarith) μ rfl
    rwa [mutationShift_shearMatrix hd, mutationExponent_mutationPoint hskew hm,
      mutationPoint_mutationPoint hskew hd hm, shearMatrix_shearMatrix, shearPoint_shearPoint] at h
  rcases le_or_gt 0 (e * (m + wallExponent B ν) k) with hr | hr
  · exact hF.coeff_thetaTransport_shear_of_incoming he hF' hm hbase hbase'
      (fun a ha hae => hν ▸ hlow e he hF' a ha hae) hr hz hze
  -- cross the hyperplane of `e k` from the other side
  set f := -e with hfe
  have hf : f = 1 ∨ f = -1 := by omega
  set ce := mutationShift B d k e with hce
  set cf := mutationShift B d k f with hcf
  set se := mutationExponent d k e m with hse
  set sf := mutationExponent d k f m with hsf
  have hcek : ce k = 0 := mutationShift_self hskew d k e
  have hcfk : cf k = 0 := mutationShift_self hskew d k f
  have hM : shearMatrix B k cf = shearMatrix B k ce := shearMatrix_mutationShift_neg hskew hd k e
  have hmp : mutationPoint B d k f m = mutationPoint B d k e m :=
    mutationPoint_neg hskew hd k e hm
  set B' := shearMatrix B k ce with hB'def
  set m' := mutationPoint B d k e m with hm'
  set R := (m + wallExponent B ν) k with hR
  have hRf : 0 < f * R := by rw [hfe, neg_mul]; linarith
  have hline : ∀ a, (m + wallExponent B (ν.update k a)) k = R := fun a => by
    rw [hR, Pi.add_apply, Pi.add_apply, wallExponent_update_self hskew]
  have hline' : ∀ a, (m' + wallExponent B' (ν.update k a)) k = -R := fun a => by
    rw [Pi.add_apply, hm', mutationPoint_self hskew, wallExponent, hB'def,
      shearMatrix_mulVec hskew hcek, if_pos rfl, ← neg_add, ← hline a]
    rfl
  set C := shearBound cf ν + sf
  have hbd := shearBound_mutationShift_sub hskew hd k f ν
  have hsd := mutationExponent_sub d k f m
  rw [show -f = e by rw [hfe, neg_neg], ← hce, ← hcf] at hbd
  rw [show -f = e by rw [hfe, neg_neg], ← hse, ← hsf] at hsd
  obtain ⟨u, hu⟩ := hm k
  have hDpos : (0 : ℤ) < multiplierLcm d :=
    Int.natCast_pos.2 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
  rw [hu, Int.mul_ediv_cancel_left _ hDpos.ne'] at hsd
  obtain ⟨H, hH⟩ : ∃ H : ℕ, shearBound ce ν + se = C + H := by
    refine ⟨shearBound ce ν + se - C, (Nat.add_sub_cancel' ?_).symm⟩
    have h2 : 0 ≤ (multiplierLcm d : ℤ) * (((shearBound ce ν + se : ℕ) : ℤ) - C) := by
      have h3 : (multiplierLcm d : ℤ) * (((shearBound ce ν + se : ℕ) : ℤ) - C) =
          (d k : ℕ) * (f * R) := by
        simp only [C, hR, Pi.add_apply]
        push_cast
        linear_combination hbd + (multiplierLcm d : ℤ) * hsd - f * hu
      rw [h3]
      exact mul_nonneg (Int.natCast_nonneg _) hRf.le
    have := nonneg_of_mul_nonneg_right h2 hDpos
    omega
  have hH₁ : (multiplierLcm d : ℤ) * H = f * ((d k : ℕ) * R) := by
    have : (H : ℤ) = ((shearBound ce ν : ℤ) + se) - ((shearBound cf ν : ℤ) + sf) := by omega
    rw [this, hR, Pi.add_apply]
    linear_combination hbd + (multiplierLcm d : ℤ) * hsd - f * hu
  have hexp : ((d k : ℕ) : ℚ) / multiplierLcm d * ((f * R : ℤ) : ℚ) = H := by
    have hD : (multiplierLcm d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)
    have hH' : (multiplierLcm d : ℚ) * H = f * ((d k : ℕ) * R) := by exact_mod_cast hH₁
    rw [div_mul_eq_mul_div, div_eq_iff hD]
    push_cast
    linear_combination -hH'
  have hr1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries K) = 1 := by simp
  have hbinom : ∀ l, PowerSeries.coeff l (ratPower (1 + PowerSeries.X : PowerSeries K) (H : ℚ)) =
      (H.choose l : K) := fun l => by
    rw [ratPower_natCast hr1, ← Polynomial.coeff_one_add_X_pow K H l, ← Polynomial.coeff_coe,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  -- a point of the hyperplane and its neighbours
  set M := ν.update k (ν k + (C + H))
  set ν' := ν.update k (C + H - ν k) with hν'
  have hνM : ν ≤ M := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simp [M]
    · simp [M, Function.update_of_ne hi]
  have hν'M : ν' ≤ M := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simp [M, hν']
      omega
    · simp [M, hν', Function.update_of_ne hi]
  set S : Finset (ι → ℤ) := (Finset.Iic M).image (fun p => (wallNormal p : ι → ℤ)) ∪
    ((Finset.Iic M).image (fun p => shearCovector (k : ι) cf (wallNormal p)) ∪
      (Finset.Iic M).image fun p => shearCovector (k : ι) ce (wallNormal p))
  obtain ⟨x, -, hx⟩ := exists_isGenericOn_nhds (wallNormal (Finsupp.single k 1 : ex →₀ ℕ))
    (y := (0 : ι → ℝ)) (by simp [intPairing]) Filter.univ_mem
  have hxk : x k = 0 := (intPairing_wallNormal_single k _).symm.trans hx.1
  have hfR : (f : ℝ) ≠ 0 := by rcases hf with h | h <;> simp [h]
  have heR : (e : ℝ) ≠ 0 := by rcases he with h | h <;> simp [h]
  have hef : (f : ℝ) = -(e : ℝ) := by rw [hfe, Int.cast_neg]
  obtain ⟨a, ha, hak, haS⟩ := exists_isGenericOn_zero_side (k := k) (x := x)
    (by rw [hxk, mul_zero]) hfR S
  obtain ⟨b, hb, hbk, hbS⟩ := exists_isGenericOn_zero_side (k := k) (x := x)
    (by rw [hxk, mul_zero]) heR S
  -- the crossing in the first family
  have hrel := hF.coeff_thetaTransport_cross (m := m) k hf hbase ha hb hx hak
    (by rw [hef]; linarith) ν fun p hp h =>
      have hpS : (wallNormal p : ι → ℤ) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (hp.trans hνM)))
      ⟨haS _ hpS h, hbS _ hpS h⟩
  rw [← hR, hexp] at hrel
  simp only [hbinom] at hrel
  -- the crossing in the second family
  have hx' : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ))
      (shearPoint (k : ι) ce x) :=
    (hx.shear (k : ι) ce).of_intPairing_eq_zero (wallNormal_ne_zero (by simp))
      (by rw [intPairing_wallNormal_single, shearPoint_self, hxk, neg_zero])
  have hrel' := hF'.coeff_thetaTransport_cross (m := m') k he hbase' (ha.shear_zero _ cf)
    (hb.shear_zero _ ce) hx' (a := shearPoint (k : ι) cf a) (b := shearPoint (k : ι) ce b)
    (by rw [shearPoint_self]; rw [hef] at hak; linarith)
    (by rw [shearPoint_self]; linarith) ν' fun p hp h => by
      have key : ∀ (c : ι → ℕ) (w : ι → ℝ), intPairing (wallNormal p) (shearPoint (k : ι) c w) =
          intPairing (shearCovector (k : ι) c (wallNormal p)) w := fun c w => by
        rw [← intPairing_shearCovector (k : ι) c (shearCovector (k : ι) c (wallNormal p)),
          shearCovector_shearCovector]
      have hpM : p ∈ Finset.Iic M := Finset.mem_Iic.2 (hp.trans hν'M)
      constructor
      · rw [shearPoint_congr (k : ι) ce cf hxk, key, key] at *
        exact haS _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpM))) h
      · rw [key] at h
        rw [key, key]
        exact hbS _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpM))) h
  rw [hν', hline', ← hν', show e * -R = f * R by rw [hfe]; ring, hexp] at hrel'
  simp only [hbinom] at hrel'
  -- the agreement on the side `f` along the layer
  have hupd : ∀ l l' : ℕ, (ν.update k l).update k l' = ν.update k l' := fun l l' => by
    ext i
    rcases eq_or_ne i k with rfl | hi <;> simp [*]
  have hoff : ∀ l, offDegree k (ν.update k l) = D := fun l => by
    rw [← hν]
    simp [offDegree]
  have hFf : IsClusterFamily (shearMatrix B k cf) d F' := by rwa [hM]
  have hin : ∀ l, MvPowerSeries.coeff (ν.update k l) (thetaTransport B 1 F m base a) =
      if l ≤ C then MvPowerSeries.coeff (ν.update k (C - l))
        (thetaTransport B' 1 F' m' base' (shearPoint (k : ι) cf a)) else 0 := by
    intro l
    rw [hF.coeff_thetaTransport_shear_of_incoming (k := k) (e := f) (ν := ν.update k l) hf hFf hm
      hbase hbase' (fun a ha hae => (hoff l).symm ▸ hlow f hf hFf a ha hae)
      (by rw [hline]; exact hRf.le) ha hak, ← hcf, ← hsf, hM, hmp]
    simp only [shearExtend, shearBound_update hcfk, shearDegree, Finsupp.coe_update,
      Function.update_self, hupd]
    rfl
  have hshift : mutationShift B' d k (-f) = cf := by
    rw [← hM, mutationShift_shearMatrix hd]
  have hexp' : mutationExponent d k (-f) m' = sf := by
    rw [← hmp, mutationExponent_mutationPoint hskew hm]
  have hback : mutationPoint B' d k (-f) m' = m := by
    rw [← hmp, ← hM, mutationPoint_mutationPoint hskew hd hm]
  have hin' : ∀ l, MvPowerSeries.coeff (ν.update k l)
        (thetaTransport B' 1 F' m' base' (shearPoint (k : ι) cf a)) =
      if l ≤ C then MvPowerSeries.coeff (ν.update k (C - l)) (thetaTransport B 1 F m base a)
      else 0 := by
    intro l
    have hback' : shearMatrix B' k cf = B := by rw [← hM, shearMatrix_shearMatrix]
    rw [hF'.coeff_thetaTransport_shear_of_incoming (k := k) (e := -f) (F' := F) (ν := ν.update k l)
      (m := m') (base := base') (base' := base) (z := shearPoint (k : ι) cf a) (by omega)
      (by rwa [hshift, hback']) (hm' ▸ isMultiplierExponent_mutationPoint hd hm) hbase' hbase
      (fun w hw hwe => ?_) (by rw [hline', neg_mul_neg]; exact hRf.le) (ha.shear_zero _ cf)
      (by rw [shearPoint_self, Int.cast_neg]; linarith), hshift, hexp', hback, hback',
      shearPoint_shearPoint]
    · simp only [shearExtend, shearBound_update hcfk, shearDegree, Finsupp.coe_update,
        Function.update_self, hupd]
      rfl
    · have h := hlow f hf hFf (shearPoint (k : ι) cf w) (hw.shear_zero _ cf)
        (by rw [shearPoint_self]; rw [Int.cast_neg] at hwe; linarith)
      rw [← hcf, ← hsf, hM, hmp, shearPoint_shearPoint] at h
      rw [hoff, hshift, hexp', hback, hback']
      exact h.symm
  -- reflect and compare
  have hrefl := reflect_binomial_layer C H
    (fun l => MvPowerSeries.coeff (ν.update k l) (thetaTransport B 1 F m base a))
    (fun l => MvPowerSeries.coeff (ν.update k l)
      (thetaTransport B' 1 F' m' base' (shearPoint (k : ι) cf a)))
    _ _ (fun _ => rfl) (fun _ => rfl) hin hin' (ν k)
  rw [← sub_eq_zero, hF.coeff_thetaTransport_sub_congr he hF' hbase hbase' hb hz hbk hze
    (hν ▸ hlow e he hF' b hb hbk), sub_eq_zero, hrel, hrefl, shearExtend, shearDegree, ← hce,
    ← hse, hH]
  refine if_congr Iff.rfl ?_ rfl
  rw [← hν', hrel', show ν' k = C + H - ν k by simp [hν']]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hν', hupd]

end IsClusterFamily

end Cluster
