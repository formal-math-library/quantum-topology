/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.Events
import Canon.Lemmas.Cluster.Scattering.PathTransport

/-!
# Transports on one side under a shear

Let a generic path stay on one side of the hyperplane of `e k`, and let two families agree under
the shear below a layer at the points of this side. Then their transports along the path and its
shear agree below the layer, and their discrepancy at `j • n` in it is the signed sum of those of
the series at the crossings with the hyperplane of `n`.

## Main definitions

* `Cluster.wallDiscrepancy`, `Cluster.WallsAgree`.

## Main statements

* `Cluster.exists_shearDegree_eq`;
* `Cluster.IsConsistentFamily.pathTransport_shearAgree`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {K : Type*} [Field K]
  [CharZero K] {k : ex} {c : ι → ℕ} {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

/-- The coefficient of a family minus that of the other family at the reflected normal and the
sheared point, which is zero beyond the bound. -/
def wallDiscrepancy (k : ex) (c : ι → ℕ) (F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K)
    (n : ex →₀ ℕ) (j : ℕ) (x : ι → ℝ) : K :=
  PowerSeries.coeff j (F n x) -
    if n k ≤ shearBound c n then
      PowerSeries.coeff j (F' (shearDegree k c 0 n) (shearPoint (k : ι) c x))
    else 0

/-- The families agree in the layers `< D` at the generic points of the side `e` of the
hyperplane of `e k`. -/
def WallsAgree (k : ex) (c : ι → ℕ) (e : ℝ) (D : ℕ)
    (F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K) : Prop :=
  ∀ (n : ex →₀ ℕ) (j : ℕ) (x : ι → ℝ), Finset.univ.gcd n = 1 → IsGenericOn (wallNormal n) x →
    0 < e * x k → 0 < j → offDegree k (j • n) < D → wallDiscrepancy k c F F' n j x = 0

omit [Fintype ι] [DecidableEq ι] in
/-- A primitive degree in the layer zero is the unit vector. -/
theorem eq_single_of_offDegree_eq_zero {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (h : offDegree k n = 0) : n = Finsupp.single k 1 := by
  have he := offDegree_eq_zero_iff.1 h
  have h1 : n k ∣ 1 := hn ▸ Finset.dvd_gcd fun i _ => by
    rcases eq_or_ne i k with rfl | hi
    · exact dvd_rfl
    · rw [he, Finsupp.single_eq_of_ne hi]
      exact dvd_zero _
  rw [he, Nat.dvd_one.1 h1]

/-- A primitive normal through a point off the hyperplane of `e k` is not in the layer zero. -/
theorem offDegree_pos_of_intPairing_eq_zero {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : intPairing (wallNormal n) x = 0) (hxk : x k ≠ 0) : 0 < offDegree k n := by
  refine Nat.pos_of_ne_zero fun h => hxk ?_
  rw [eq_single_of_offDegree_eq_zero hn h] at hx
  have hw : ∀ i : ι, wallNormal (Finsupp.single k 1 : ex →₀ ℕ) i = if i = k then 1 else 0 := by
    intro i
    by_cases hi : i ∈ ex
    · lift i to ex using hi
      rw [wallNormal_coe]
      rcases eq_or_ne i k with rfl | hik
      · simp
      · rw [Finsupp.single_eq_of_ne hik, if_neg fun e => hik (Subtype.ext e)]
        rfl
    · rw [wallNormal_of_notMem _ hi, if_neg fun e => hi (by rw [e]; exact k.2)]
  simpa [intPairing, dotProduct, hw] using hx

/-- If the hyperplanes of two primitive degrees meet at a generic point and its shear, the degrees
correspond. -/
theorem exists_shearDegree_eq (hck : c k = 0) {n n' : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hn' : Finset.univ.gcd n' = 1) (hoff : 0 < offDegree k n) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x)
    (h0 : intPairing (wallNormal n') (shearPoint (k : ι) c x) = 0) :
    n k ≤ shearBound c n ∧ n' = shearDegree k c 0 n := by
  rw [← shearCovector_shearCovector (k : ι) c (wallNormal n'), intPairing_shearCovector] at h0
  obtain ⟨a, b, ha, hab⟩ := hx.2 _ h0
  have hcoord : ∀ i : ex, i ≠ k → a * (n' i : ℤ) = b * n i := fun i hi => by
    have h := congrFun hab (i : ι)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, shearCovector,
      Function.update_of_ne (fun e => hi (Subtype.ext e)), wallNormal_coe, wallNormal_coe] at h
    exact h
  obtain ⟨i₀, hi₀, hi₀k⟩ : ∃ i, n i ≠ 0 ∧ i ≠ k := by
    by_contra! h
    refine hoff.ne' ?_
    rw [offDegree_eq_zero_iff]
    ext i
    rcases eq_or_ne i k with rfl | hi
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      by_contra hne
      exact hi (h i hne)
  have hb : b ≠ 0 := fun hb => by
    have hz : ∀ i : ex, i ≠ k → n' i = 0 := fun i hi => by
      have := hcoord i hi
      rw [hb, zero_mul, mul_eq_zero] at this
      exact_mod_cast this.resolve_left ha
    have h := congrFun hab (k : ι)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hb, zero_mul, mul_eq_zero] at h
    have hk := h.resolve_left ha
    rw [shearCovector, Function.update_self, Finset.sum_eq_zero fun i hi => ?_, zero_sub,
      neg_eq_zero, wallNormal_coe] at hk
    · exact ne_zero_of_gcd_eq_one hn' (Finsupp.ext fun i => (eq_or_ne i k).elim
        (fun e => by subst e; exact_mod_cast hk) (hz i))
    · by_cases hie : i ∈ ex
      · lift i to ex using hie
        rw [wallNormal_coe, hz i fun e => Finset.ne_of_mem_erase hi (congrArg Subtype.val e)]
        simp
      · rw [wallNormal_of_notMem _ hie, zero_mul]
  have hsign : 0 < a * b := by
    have h := hcoord i₀ hi₀k
    have h1 : 0 < (n i₀ : ℤ) * (b * b) :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi₀) (mul_self_pos.2 hb)
    have h2 : 0 < (a * b) * (n' i₀ : ℤ) := by
      rw [show (a * b) * (n' i₀ : ℤ) = (n i₀ : ℤ) * (b * b) by linear_combination b * h]
      exact h1
    exact (pos_iff_pos_of_mul_pos h2).2
      (lt_of_le_of_ne (Int.natCast_nonneg _) fun e => by rw [← e] at h2; simp at h2)
  have hk' : n' k ≤ shearBound c n' := by
    have h := congrFun hab (k : ι)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, shearCovector,
      Function.update_self, wallNormal_coe, wallNormal_coe] at h
    have hS : ∑ i ∈ Finset.univ.erase (k : ι), wallNormal n' i * (c i : ℤ) =
        (shearBound c n' : ℤ) := by
      rw [Finset.sum_erase _ (by simp [hck]), shearBound, Nat.cast_sum]
      have h1 := dotProduct_wallNormal_eq n' fun i => (c i : ℤ)
      simp only [dotProduct] at h1
      rw [Finset.sum_congr rfl fun i _ => mul_comm (wallNormal n' i) (c i : ℤ), h1]
      exact Finset.sum_congr rfl fun i _ => (Nat.cast_mul _ _).symm
    rw [hS] at h
    by_contra hlt
    have h1 : (shearBound c n' : ℤ) - n' k < 0 := by omega
    have h2 : a * b * ((shearBound c n' : ℤ) - n' k) = b * b * (n k : ℤ) := by
      linear_combination b * h
    nlinarith [mul_nonneg (mul_self_nonneg b) (Int.natCast_nonneg (n k)),
      mul_pos hsign (neg_pos.2 h1)]
  rw [← wallNormal_shearDegree hck hk'] at hab
  have he := eq_of_zsmul_wallNormal (n := n) (n' := shearDegree k c 0 n') hn
    (gcd_shearDegree hck hk' hn') ha hab
  subst he
  exact ⟨by simpa using shearDegree_le (s := 0) hck n',
    (shearDegree_shearDegree hck (by simpa using hk')).symm⟩

variable {B : Matrix ι ex ℤ}

omit [CharZero K] in
/-- The map of a crossing at one of the times, the identity at the others. -/
theorem eventProduct_filter_cons {q : Kˣ} (P : ℝ → Bool)
    (ev : ℝ → (ex →₀ ℕ) × PowerSeries K × SignType) (t : ℝ) (l : List ℝ) :
    eventProduct B q (((t :: l).filter P).map ev) =
      crossingComp B (eventProduct B q ((l.filter P).map ev))
        (if P t then wallAutomorphism q (ev t).1 (ev t).2.1 (ev t).2.2 else fun _ => 1) := by
  cases hP : P t
  · rw [List.filter_cons_of_neg (by simp [hP]), if_neg (by simp), crossingComp_one_right]
  · rw [List.filter_cons_of_pos (by simp [hP]), List.map_cons, eventProduct, if_pos rfl]

omit [CharZero K] in
/-- Products of crossings at times at which the maps agree below a layer agree there, with the
discrepancies in the layer added. -/
theorem eventProduct_shearAgree (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0) {D : ℕ}
    (hD : 0 < D) (P P' : ℝ → Bool)
    (ev ev' : ℝ → (ex →₀ ℕ) × PowerSeries K × SignType) (T : List ℝ)
    (hev : ∀ t ∈ T, P t = true → (ev t).1 ≠ 0 ∧ PowerSeries.constantCoeff (ev t).2.1 = 1)
    (h : ∀ t ∈ T, MapShearAgree k c (· < D)
        (if P t then wallAutomorphism (1 : Kˣ) (ev t).1 (ev t).2.1 (ev t).2.2 else fun _ => 1)
        (if P' t then wallAutomorphism (1 : Kˣ) (ev' t).1 (ev' t).2.1 (ev' t).2.2
          else fun _ => 1)) :
    MapShearAgree k c (· < D) (eventProduct B (1 : Kˣ) ((T.filter P).map ev))
        (eventProduct (shearMatrix B k c) (1 : Kˣ) ((T.filter P').map ev')) ∧
      ∀ (ν : ex →₀ ℕ), offDegree k ν = D → ∀ (m : ι → ℤ) (term : ℝ → K),
        (∀ t ∈ T, MvPowerSeries.coeff ν
            ((if P t then wallAutomorphism (1 : Kˣ) (ev t).1 (ev t).2.1 (ev t).2.2
              else fun _ => 1) m) -
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ
            ((if P' t then wallAutomorphism (1 : Kˣ) (ev' t).1 (ev' t).2.1 (ev' t).2.2
              else fun _ => 1) (shearPoint (k : ι) c m))) ν = term t) →
        MvPowerSeries.coeff ν (eventProduct B (1 : Kˣ) ((T.filter P).map ev) m) -
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (eventProduct (shearMatrix B k c)
            (1 : Kˣ) ((T.filter P').map ev') (shearPoint (k : ι) c m))) ν =
          (T.map term).sum := by
  classical
  induction T with
  | nil =>
    refine ⟨mapShearAgree_one hck _, fun ν hν m term _ => ?_⟩
    have hone := (mapShearAgree_one (K := K) hck (fun _ => True) m ν trivial).1
    exact sub_eq_zero.2 hone
  | cons t T ih =>
    obtain ⟨hA, hT⟩ := ih (fun s hs => hev s (List.mem_cons_of_mem t hs))
      fun s hs => h s (List.mem_cons_of_mem t hs)
    have he := h t List.mem_cons_self
    rw [eventProduct_filter_cons, eventProduct_filter_cons]
    have h0 : ∀ m₁, MvPowerSeries.coeff 0 ((if P t then
        wallAutomorphism (1 : Kˣ) (ev t).1 (ev t).2.1 (ev t).2.2 else fun _ => 1) m₁) = 1 := by
      intro m₁
      split_ifs with hP
      · obtain ⟨h1, h2⟩ := hev t List.mem_cons_self hP
        exact coeff_wallAutomorphism_zero _ h1 h2 _ _
      · simp
    have h1 : ∀ m₁, MvPowerSeries.coeff 0
        (eventProduct B (1 : Kˣ) ((T.filter P).map ev) m₁) = 1 := fun m₁ =>
      coeff_eventProduct_zero _ (fun e he => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
        obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
        exact hev s (List.mem_cons_of_mem t hs1) hs2) m₁
    obtain ⟨hA', hT'⟩ := MapShearAgree.crossingComp hB hck hD he hA h0 h1
    refine ⟨hA', fun ν hν m term hterm => ?_⟩
    rw [hT' m ν hν, hterm t List.mem_cons_self,
      hT ν hν m term fun s hs => hterm s (List.mem_cons_of_mem t hs), List.map_cons, List.sum_cons]

namespace IsConsistentFamily

/-- The events of two families at a time of a path on one side agree below the layer, with the
discrepancy of the series in it. -/
theorem event_shearAgree (hck : c k = 0) (hF : ∀ n y, PowerSeries.constantCoeff (F n y) = 1)
    (hF' : ∀ n y, PowerSeries.constantCoeff (F' n y) = 1) {e : ℝ} {D : ℕ}
    (hside : WallsAgree k c e D F F') {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {N : ℕ}
    (hN : D + (∑ i : ex, c i) * D ≤ N) {ts ts' : List ℝ} {Ns Ns' : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ N ts Ns)
    (hts' : IsCrossingTimes (fun t => shearPoint (k : ι) c (γ t)) N ts' Ns') {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hγe : 0 < e * γ t k) (m : ι → ℤ) :
    (∀ ν, offDegree k ν < D → MvPowerSeries.coeff ν
        ((if decide (t ∈ ts) then wallAutomorphism (1 : Kˣ) (crossingEvent F γ Ns t).1
          (crossingEvent F γ Ns t).2.1 (crossingEvent F γ Ns t).2.2 else fun _ => 1) m) =
      shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ
        ((if decide (t ∈ ts') then wallAutomorphism (1 : Kˣ)
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).1
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).2.1
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).2.2
          else fun _ => 1) (shearPoint (k : ι) c m))) ν) ∧
    ∀ (n : ex →₀ ℕ) (j : ℕ), Finset.univ.gcd n = 1 → 0 < j → offDegree k (j • n) = D →
      n.degree ≤ N → MvPowerSeries.coeff (j • n)
        ((if decide (t ∈ ts) then wallAutomorphism (1 : Kˣ) (crossingEvent F γ Ns t).1
          (crossingEvent F γ Ns t).2.1 (crossingEvent F γ Ns t).2.2 else fun _ => 1) m) -
      shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ
        ((if decide (t ∈ ts') then wallAutomorphism (1 : Kˣ)
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).1
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).2.1
          (crossingEvent F' (fun t => shearPoint (k : ι) c (γ t)) Ns' t).2.2
          else fun _ => 1) (shearPoint (k : ι) c m))) (j • n) =
      if intPairing (wallNormal n) (γ t) = 0 then
        -(((SignType.sign (intPairing (wallNormal n) (deriv γ t)) : ℤ) * wallHeight n m : ℤ) : K) *
          wallDiscrepancy k c F F' n j (γ t)
      else 0 := by
  classical
  set γ' := fun t => shearPoint (k : ι) c (γ t) with hγ'def
  have hγ' : IsGenericPath γ' := hγ.shear (k : ι) c
  have hγk : γ t k ≠ 0 := right_ne_zero_of_mul hγe.ne'
  have hγk' : γ' t k ≠ 0 := by simp [hγ'def, hγk]
  have hgen : ∀ n : ex →₀ ℕ, n ≠ 0 → intPairing (wallNormal n) (γ t) = 0 →
      IsGenericOn (wallNormal n) (γ t) := fun n hn h0 =>
    (hγ.2.2.2.2 t ht _ (wallNormal_ne_zero hn) h0).1
  have hgen' : ∀ n : ex →₀ ℕ, n ≠ 0 → intPairing (wallNormal n) (γ' t) = 0 →
      IsGenericOn (wallNormal n) (γ' t) := fun n hn h0 =>
    (hγ'.2.2.2.2 t ht _ (wallNormal_ne_zero hn) h0).1
  have hone : ∀ ν : ex →₀ ℕ, MvPowerSeries.coeff ν (1 : MvPowerSeries ex K) =
      shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (1 : MvPowerSeries ex K)) ν := fun ν =>
    (mapShearAgree_one (K := K) hck (fun _ => True) m ν trivial).1
  have hext : ∀ {n : ex →₀ ℕ}, ¬ n k ≤ shearBound c n → ∀ (g : (ex →₀ ℕ) → K) (j : ℕ), 0 < j →
      shearExtend k c 0 g (j • n) = 0 := by
    intro n hQ g j hj
    rw [shearExtend, if_neg]
    simp only [Finsupp.smul_apply, smul_eq_mul, shearBound_nsmul, add_zero]
    exact fun h => hQ (Nat.le_of_mul_le_mul_left h hj)
  have hdiscQ : ∀ {n : ex →₀ ℕ}, ¬ n k ≤ shearBound c n → ∀ (j : ℕ) (x : ι → ℝ),
      wallDiscrepancy k c F F' n j x = PowerSeries.coeff j (F n x) := fun hQ j x => by
    rw [wallDiscrepancy, if_neg hQ, sub_zero]
  have hdeg : ∀ n : ex →₀ ℕ, offDegree k n ≤ D → n k ≤ shearBound c n → n.degree ≤ N := by
    intro n hn hQ
    have h1 := shearBound_le (k := k) hck n
    have h2 := Nat.mul_le_mul_left (∑ i : ex, c i) hn
    rw [degree_eq_offDegree_add k]
    omega
  have hnorm : ∀ {n n₀ : ex →₀ ℕ}, Finset.univ.gcd n = 1 → Finset.univ.gcd n₀ = 1 →
      intPairing (wallNormal n) (γ t) = 0 → intPairing (wallNormal n₀) (γ t) = 0 → n₀ = n :=
    fun {n n₀} hn hn₀ h1 h2 =>
      (hgen n (ne_zero_of_gcd_eq_one hn) h1).normal_eq hn hn₀ h2
  by_cases h1 : t ∈ ts <;> by_cases h2 : t ∈ ts'
  · -- corresponding crossings
    obtain ⟨-, hn, -, hz⟩ := hts.2.1 t h1
    obtain ⟨-, hn', -, hz'⟩ := hts'.2.1 t h2
    have hoff := offDegree_pos_of_intPairing_eq_zero (k := k) hn hz hγk
    obtain ⟨hQ, he⟩ := exists_shearDegree_eq hck hn hn' hoff
      (hgen _ (ne_zero_of_gcd_eq_one hn) hz) hz'
    set n₀ := Ns t
    have hsign : SignType.sign (intPairing (wallNormal (Ns' t)) (deriv γ' t)) =
        SignType.sign (intPairing (wallNormal n₀) (deriv γ t)) := by
      set L : (ι → ℝ) →L[ℝ] ι → ℝ := LinearMap.toContinuousLinearMap (shearMap (k : ι) c)
      have hd : deriv γ' t = shearPoint (k : ι) c (deriv γ t) :=
        (L.hasFDerivAt.comp_hasDerivAt t ((hγ.1.differentiable (by simp)) t).hasDerivAt).deriv
      rw [hd, he, wallNormal_shearDegree hck hQ, intPairing_shearCovector]
    have hσ := hts.sign_ne_zero hγ h1
    obtain ⟨hjn, hoth⟩ := coeff_wallAutomorphism_sub_shearExtend hck (ne_zero_of_gcd_eq_one hn)
      hQ hoff (hF n₀ (γ t)) (hF' (shearDegree k c 0 n₀) (γ' t)) hσ (D := D) (fun i hi hiD => by
        have h := hside n₀ i (γ t) hn (hgen _ (ne_zero_of_gcd_eq_one hn) hz) hγe hi hiD
        rwa [wallDiscrepancy, if_pos hQ, sub_eq_zero] at h) m
    have hev' : crossingEvent F' γ' Ns' t = (shearDegree k c 0 n₀,
        F' (shearDegree k c 0 n₀) (γ' t),
        SignType.sign (intPairing (wallNormal n₀) (deriv γ t))) := by
      rw [crossingEvent, hsign, he]
    simp only [decide_eq_true_eq, if_pos h1, if_pos h2, hev']
    simp only [crossingEvent]
    refine ⟨fun ν hν => ?_, fun n j hn₁ hj hjD _ => ?_⟩
    · by_cases hmul : ∃ j, 0 < j ∧ ν = j • n₀
      · obtain ⟨j, hj, rfl⟩ := hmul
        rw [← sub_eq_zero, hjn j hj hν.le]
        have h := hside n₀ j (γ t) hn (hgen _ (ne_zero_of_gcd_eq_one hn) hz) hγe hj hν
        rw [wallDiscrepancy, if_pos hQ] at h
        rw [h, mul_zero]
      · push Not at hmul
        exact hoth ν hmul
    · split_ifs with hzero
      · obtain rfl := hnorm hn₁ hn hzero hz
        rw [hjn j hj hjD.le, wallDiscrepancy, if_pos hQ]
      · rw [sub_eq_zero]
        refine hoth _ fun i hi e => hzero ?_
        have h := congrArg (fun ν => intPairing (wallNormal ν) (γ t)) e
        simp only [wallNormal_nsmul, intPairing_zsmul_left] at h
        rw [hz, mul_zero, mul_eq_zero, Int.cast_natCast, Nat.cast_eq_zero] at h
        exact h.resolve_left hj.ne'
  · -- a crossing of the first family only
    obtain ⟨-, hn, -, hz⟩ := hts.2.1 t h1
    have hoff := offDegree_pos_of_intPairing_eq_zero (k := k) hn hz hγk
    set n₀ := Ns t
    have hσ := hts.sign_ne_zero hγ h1
    have hbig : n₀ k ≤ shearBound c n₀ → D < offDegree k n₀ := fun hQ => by
      by_contra hle
      refine h2 (hts'.2.2 t ht (shearDegree k c 0 n₀) ?_ ?_ ?_).1
      · exact ne_zero_of_gcd_eq_one (gcd_shearDegree hck hQ hn)
      · refine hdeg _ ?_ (by simpa using shearDegree_le (s := 0) hck n₀)
        rw [offDegree_shearDegree]
        omega
      · rw [wallNormal_shearDegree hck hQ, intPairing_shearCovector, hz]
    have hlarge : ∀ j, 0 < j → offDegree k (j • n₀) ≤ D → ¬ n₀ k ≤ shearBound c n₀ :=
      fun j hj hjD hQ => by
        have := hbig hQ
        rw [offDegree_nsmul] at hjD
        have := Nat.le_mul_of_pos_left (offDegree k n₀) hj
        omega
    have hlow : ∀ i, 0 < i → offDegree k (i • n₀) < D →
        PowerSeries.coeff i (F n₀ (γ t)) = 0 := fun i hi hiD => by
      rw [← hdiscQ (hlarge i hi hiD.le)]
      exact hside n₀ i (γ t) hn (hgen _ (ne_zero_of_gcd_eq_one hn) hz) hγe hi hiD
    obtain ⟨hjn, hoth⟩ := coeff_wallAutomorphism_sub_one (ne_zero_of_gcd_eq_one hn) hoff
      (hF n₀ (γ t)) hσ hlow m
    simp only [decide_eq_true_eq, if_pos h1, if_neg h2, crossingEvent]
    refine ⟨fun ν hν => ?_, fun n j hn₁ hj hjD _ => ?_⟩
    · by_cases hmul : ∃ j, 0 < j ∧ ν = j • n₀
      · obtain ⟨j, hj, rfl⟩ := hmul
        rw [hjn j hj hν.le, hlow j hj hν, mul_zero, hext (hlarge j hj hν.le) _ j hj]
      · push Not at hmul
        rw [hoth ν hmul]
        exact hone ν
    · split_ifs with hzero
      · obtain rfl := hnorm hn₁ hn hzero hz
        have hQ := hlarge j hj hjD.le
        rw [hjn j hj hjD.le, hext hQ _ j hj, sub_zero, hdiscQ hQ]
      · rw [sub_eq_zero, hoth _ fun i hi e => hzero ?_]
        · exact hone _
        · have h := congrArg (fun ν => intPairing (wallNormal ν) (γ t)) e
          simp only [wallNormal_nsmul, intPairing_zsmul_left] at h
          rw [hz, mul_zero, mul_eq_zero, Int.cast_natCast, Nat.cast_eq_zero] at h
          exact h.resolve_left hj.ne'
  · -- a crossing of the second family only
    obtain ⟨-, hn', -, hz'⟩ := hts'.2.1 t h2
    set n₁ := Ns' t
    have key : ∀ ν : ex →₀ ℕ, offDegree k ν ≤ D → MvPowerSeries.coeff ν (1 : MvPowerSeries ex K) =
        shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (wallAutomorphism (1 : Kˣ) n₁
          (F' n₁ (γ' t)) (SignType.sign (intPairing (wallNormal n₁) (deriv γ' t)))
          (shearPoint (k : ι) c m))) ν := by
      intro ν hν
      rcases eq_or_ne ν 0 with rfl | hν0
      · rw [shearExtend_zero, coeff_wallAutomorphism_zero _ (ne_zero_of_gcd_eq_one hn') (hF' _ _),
          MvPowerSeries.coeff_one, if_pos rfl]
      rw [MvPowerSeries.coeff_one, if_neg hν0, shearExtend]
      split_ifs with hle
      · rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero _ _ _ _ fun i e => ?_]
        have hle' : ν k ≤ shearBound c ν := by simpa using hle
        obtain ⟨g, p, hg, hp, rfl, -⟩ := exists_eq_nsmul_primitive hν0
        have hQ : p k ≤ shearBound c p := by
          simp only [Finsupp.smul_apply, smul_eq_mul, shearBound_nsmul] at hle'
          exact Nat.le_of_mul_le_mul_left hle' hg
        refine h1 (hts.2.2 t ht p (ne_zero_of_gcd_eq_one hp) (hdeg p ?_ hQ) ?_).1
        · rw [offDegree_nsmul] at hν
          exact (Nat.le_mul_of_pos_left _ hg).trans hν
        · have h := congrArg (fun μ => intPairing (wallNormal μ) (γ' t)) e
          simp only [shearDegree_nsmul, wallNormal_nsmul, intPairing_zsmul_left,
            wallNormal_shearDegree hck hQ, hγ'def, intPairing_shearCovector] at h
          simp only [hγ'def] at hz'
          rw [hz', mul_zero, mul_eq_zero, Int.cast_natCast, Nat.cast_eq_zero] at h
          exact h.resolve_left hg.ne'
      · rfl
    simp only [decide_eq_true_eq, if_neg h1, if_pos h2, crossingEvent]
    refine ⟨fun ν hν => key ν hν.le, fun n j hn hj hjD hnN => ?_⟩
    rw [if_neg fun hzero => h1 (hts.2.2 t ht n (ne_zero_of_gcd_eq_one hn) hnN hzero).1,
      sub_eq_zero]
    exact key _ hjD.le
  · -- no crossing
    simp only [decide_eq_true_eq, if_neg h1, if_neg h2]
    refine ⟨fun ν _ => hone ν, fun n j hn hj _ hnN => ?_⟩
    rw [if_neg fun hzero => h1 (hts.2.2 t ht n (ne_zero_of_gcd_eq_one hn) hnN hzero).1,
      sub_eq_zero]
    exact hone _

/-- Along a generic path on one side of the hyperplane of `e k` the transports agree below a layer
in which the series agree, and at `j • n` in it their discrepancy is that of the series at the
crossings with the hyperplane of `n`. -/
theorem pathTransport_shearAgree (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0)
    (hF : IsConsistentFamily B (1 : Kˣ) F)
    (hF' : IsConsistentFamily (shearMatrix B k c) (1 : Kˣ) F') {e : ℝ} {D : ℕ} (hD : 0 < D)
    (hside : WallsAgree k c e D F F') (hside' : WallsAgree k c (-e) D F' F) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath γ) (hne : γ 0 ≠ γ 1) (hγe : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < e * γ t k) :
    MapShearAgree k c (· < D) (pathTransport B 1 F (γ 0) (γ 1))
        (pathTransport (shearMatrix B k c) 1 F' (shearPoint (k : ι) c (γ 0))
          (shearPoint (k : ι) c (γ 1))) ∧
      ∀ (n : ex →₀ ℕ) (j : ℕ), Finset.univ.gcd n = 1 → 0 < j → offDegree k (j • n) = D →
        ∀ T : Finset ℝ,
          (∀ t, t ∈ T ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ intPairing (wallNormal n) (γ t) = 0) →
          ∀ m, MvPowerSeries.coeff (j • n) (pathTransport B 1 F (γ 0) (γ 1) m) -
            shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (pathTransport (shearMatrix B k c) 1
              F' (shearPoint (k : ι) c (γ 0)) (shearPoint (k : ι) c (γ 1))
              (shearPoint (k : ι) c m))) (j • n) =
            ∑ t ∈ T, -(((SignType.sign (intPairing (wallNormal n) (deriv γ t)) : ℤ) *
              wallHeight n m : ℤ) : K) * wallDiscrepancy k c F F' n j (γ t) := by
  classical
  set γ' := fun t => shearPoint (k : ι) c (γ t) with hγ'def
  have hγ' : IsGenericPath γ' := hγ.shear (k : ι) c
  have hne' : γ' 0 ≠ γ' 1 := fun h => hne (by simpa [hγ'def] using congrArg (shearPoint (k : ι) c) h)
  have hγe' : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < -e * γ' t k := fun t ht => by
    simpa [hγ'def] using hγe t ht
  have hγγ : (fun t => shearPoint (k : ι) c (γ' t)) = γ := funext fun t => by simp [hγ'def]
  -- the products up to a degree and the common times
  have key : ∀ (N : ℕ), D + (∑ i : ex, c i) * D ≤ N → ∀ (ts ts' : List ℝ) (Ns Ns' : ℝ → ex →₀ ℕ),
      IsCrossingTimes γ N ts Ns → IsCrossingTimes γ' N ts' Ns' →
      MapShearAgree k c (· < D) (eventProduct B 1 (ts.map (crossingEvent F γ Ns)))
          (eventProduct (shearMatrix B k c) 1 (ts'.map (crossingEvent F' γ' Ns'))) ∧
        ∀ (n : ex →₀ ℕ) (j : ℕ), Finset.univ.gcd n = 1 → 0 < j → offDegree k (j • n) = D →
          n.degree ≤ N → ∀ T : Finset ℝ,
          (∀ t, t ∈ T ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ intPairing (wallNormal n) (γ t) = 0) →
          ∀ m, MvPowerSeries.coeff (j • n) (eventProduct B 1 (ts.map (crossingEvent F γ Ns)) m) -
            shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (eventProduct (shearMatrix B k c) 1
              (ts'.map (crossingEvent F' γ' Ns')) (shearPoint (k : ι) c m))) (j • n) =
            ∑ t ∈ T, -(((SignType.sign (intPairing (wallNormal n) (deriv γ t)) : ℤ) *
              wallHeight n m : ℤ) : K) * wallDiscrepancy k c F F' n j (γ t) := by
    intro N hN ts ts' Ns Ns' hts hts'
    set T₀ := (ts.toFinset ∪ ts'.toFinset).sort (· ≤ ·)
    have hT₀ : ∀ (l : List ℝ), l.Pairwise (· < ·) → (∀ t ∈ l, t ∈ T₀) →
        T₀.filter (fun t => decide (t ∈ l)) = l := fun l hl hmem => by
      refine List.Perm.eq_of_pairwise (fun a b _ _ => le_antisymm)
        ((Finset.pairwise_sort _ _).filter _) (hl.imp fun h => h.le) ?_
      refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
        (hl.imp fun h => h.ne)).2 fun t => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hmem t h, h⟩⟩
    have hmem₀ : ∀ t ∈ T₀, t ∈ Set.Icc (0 : ℝ) 1 := fun t ht => by
      rw [Finset.mem_sort, Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at ht
      rcases ht with h | h
      · exact ⟨(hts.2.1 t h).1.1.le, (hts.2.1 t h).1.2.le⟩
      · exact ⟨(hts'.2.1 t h).1.1.le, (hts'.2.1 t h).1.2.le⟩
    rw [← hT₀ ts hts.1 fun t ht => by simp [T₀, ht],
      ← hT₀ ts' hts'.1 fun t ht => by simp [T₀, ht]]
    have hev : ∀ t ∈ T₀, decide (t ∈ ts) = true → (crossingEvent F γ Ns t).1 ≠ 0 ∧
        PowerSeries.constantCoeff (crossingEvent F γ Ns t).2.1 = 1 := fun t _ h =>
      ⟨ne_zero_of_gcd_eq_one (hts.2.1 t (of_decide_eq_true h)).2.1, hF.1 _ _⟩
    have hts'' : IsCrossingTimes (fun t => shearPoint (k : ι) c (γ' t)) N ts Ns := by
      rwa [hγγ]
    have hA : ∀ t ∈ T₀, MapShearAgree k c (· < D)
        (if decide (t ∈ ts) then wallAutomorphism (1 : Kˣ) (crossingEvent F γ Ns t).1
          (crossingEvent F γ Ns t).2.1 (crossingEvent F γ Ns t).2.2 else fun _ => 1)
        (if decide (t ∈ ts') then wallAutomorphism (1 : Kˣ) (crossingEvent F' γ' Ns' t).1
          (crossingEvent F' γ' Ns' t).2.1 (crossingEvent F' γ' Ns' t).2.2
          else fun _ => 1) := by
      intro t ht m ν hν
      refine ⟨(event_shearAgree hck hF.1 hF'.1 hside hγ hN hts hts' (hmem₀ t ht)
        (hγe t (hmem₀ t ht)) m).1 ν hν, ?_⟩
      have h := (event_shearAgree hck hF'.1 hF.1 hside' hγ' hN hts' hts'' (hmem₀ t ht)
        (hγe' t (hmem₀ t ht)) (shearPoint (k : ι) c m)).1 ν hν
      simp only [hγγ, shearPoint_shearPoint] at h
      exact h
    obtain ⟨hagree, hdisc⟩ := eventProduct_shearAgree hB hck hD _ _ _ _ T₀ hev hA
    refine ⟨hagree, fun n j hn hj hjD hnN T hT m => ?_⟩
    rw [hdisc (j • n) hjD m _ fun t ht => (event_shearAgree hck hF.1 hF'.1 hside hγ hN hts hts'
        (hmem₀ t ht) (hγe t (hmem₀ t ht)) m).2 n j hn hj hjD hnN,
      ← List.sum_toFinset _ (Finset.sort_nodup _ _)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr (Finset.ext fun t => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, hT, List.mem_toFinset]
    refine ⟨fun h => ⟨hmem₀ t h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    simp [(hts.2.2 t h.1 n (ne_zero_of_gcd_eq_one hn) hnN h.2).1]
  refine ⟨fun m ν hν => ?_, fun n j hn hj hjD T hT m => ?_⟩
  · set N := max (max ν.degree (shearDegree k c 0 ν).degree) (D + (∑ i : ex, c i) * D)
    obtain ⟨ts, Ns, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) N
    obtain ⟨ts', Ns', hts'⟩ := hγ'.exists_isCrossingTimes (ex := ex) N
    obtain ⟨h1, h2⟩ := (key N (le_max_right _ _) ts ts' Ns Ns' hts hts').1 m ν hν
    have e1 : ν.degree ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have e2 : (shearDegree k c 0 ν).degree ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    simp only [shearExtend] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · rw [hF.coeff_pathTransport_eq hγ hne hts e1, h1]
      split_ifs
      · exact (hF'.coeff_pathTransport_eq hγ' hne' hts' e2 _).symm
      · rfl
    · rw [hF'.coeff_pathTransport_eq hγ' hne' hts' e1, h2]
      split_ifs
      · exact (hF.coeff_pathTransport_eq hγ hne hts e2 _).symm
      · rfl
  · set N := max (max (j • n).degree (shearDegree k c 0 (j • n)).degree)
      (D + (∑ i : ex, c i) * D)
    obtain ⟨ts, Ns, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) N
    obtain ⟨ts', Ns', hts'⟩ := hγ'.exists_isCrossingTimes (ex := ex) N
    have e1 : (j • n).degree ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have e2 : (shearDegree k c 0 (j • n)).degree ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    rw [← (key N (le_max_right _ _) ts ts' Ns Ns' hts hts').2 n j hn hj hjD
      ((degree_le_degree_nsmul n hj).trans e1) T hT m,
      hF.coeff_pathTransport_eq hγ hne hts e1]
    simp only [shearExtend]
    congr 1
    split_ifs
    · exact hF'.coeff_pathTransport_eq hγ' hne' hts' e2 _
    · rfl

end IsConsistentFamily

end Cluster
