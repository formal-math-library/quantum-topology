/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily

/-!
# A consistent family depends on signs

In a consistent family the coefficient in the degree `N` of the series of a hyperplane depends
only on the signs at the point of the covectors of degree at most `N`: two such points are middle
points of two paths that cross no other hyperplane of these degrees.

## Main statements

* `Cluster.IsConsistentFamily.coeff_eq_of_sign_eq`.
-/

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k] {q : kˣ} {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-- A series of a consistent family depends, to each degree, on the signs to this degree only. -/
theorem IsConsistentFamily.coeff_eq_of_sign_eq (hF : IsConsistentFamily B q F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {y y' : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (hy' : IsGenericOn (wallNormal n) y') {N : ℕ}
    (hs : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → SignType.sign (intPairing (wallNormal ν) y) =
      SignType.sign (intPairing (wallNormal ν) y'))
    {j : ℕ} (hj : j * n.degree ≤ N) :
    PowerSeries.coeff j (F n y) = PowerSeries.coeff j (F n y') := by
  classical
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [hF.1]
    have hn0 := ne_zero_of_gcd_eq_one hn
    have hdeg : (j • n).degree = j * n.degree := by rw [map_nsmul, smul_eq_mul]
    have hfin : {ν : ex →₀ ℕ | ν.degree ≤ N}.Finite :=
      (Finset.finite_toSet (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ex => N))).subset
        fun ν hν => Finset.mem_Iic.2 fun i => (Finsupp.le_degree i ν).trans hν
    obtain ⟨γ, γ', hγ, hγ', h0, h1, he, he', hz, hz', hd, hd', hnear⟩ :=
      exists_isGenericPath_pair_near (wallNormal_ne_zero hn0) hy hy'
        (hfin.toFinset.image wallNormal)
    have hsingle : ∀ (δ : ℝ → ι → ℝ), (∀ ν : ex →₀ ℕ, ν.degree ≤ N →
          intPairing (wallNormal ν) y ≠ 0 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
            intPairing (wallNormal ν) (δ t) ≠ 0) →
        (∀ t, intPairing (wallNormal n) (δ t) = 0 ↔ t = 1 / 2) →
        IsGenericPath δ → ∃ M : ℝ → ex →₀ ℕ, M (1 / 2) = n ∧
          IsCrossingTimes δ (j • n).degree [1 / 2] M := by
      intro δ hne hzero hδ
      obtain ⟨ts, M, hts⟩ := hδ.exists_isCrossingTimes (ex := ex) (j • n).degree
      have hhalf := hts.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ n hn0
        (degree_le_degree_nsmul n (Nat.pos_of_ne_zero hj0)) ((hzero _).2 rfl)
      have honly : ∀ t ∈ ts, t = 1 / 2 := by
        intro t ht
        obtain ⟨⟨ht0, ht1⟩, hprim, hMN, hMt⟩ := hts.2.1 t ht
        have hMy : intPairing (wallNormal (M t)) y = 0 := by_contra fun h =>
          hne _ (hMN.trans (hdeg.le.trans hj)) h t ⟨ht0.le, ht1.le⟩ hMt
        obtain ⟨c, hc⟩ := hy.exists_eq_nsmul hn hMy
        rw [hc, wallNormal_nsmul, intPairing_zsmul_left, mul_eq_zero, Int.cast_eq_zero] at hMt
        refine (hzero t).1 (hMt.resolve_left fun hc0 => ne_zero_of_gcd_eq_one hprim ?_)
        rw [hc, Int.natCast_eq_zero.1 hc0, zero_smul]
      have htsEq : ts = [1 / 2] := by
        refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (hts.1.imp fun h => h.ne)
          (List.nodup_singleton _)).2 fun t => ?_)
        rw [List.mem_singleton]
        exact ⟨honly t, fun h => h ▸ hhalf.1⟩
      obtain ⟨c, hc⟩ := hhalf.2
      refine ⟨M, ?_, htsEq ▸ hts⟩
      exact (eq_of_zsmul_wallNormal (n := M (1 / 2)) (n' := n) (hts.2.1 _ hhalf.1).2.1 hn (a := 1)
        (b := (c : ℤ)) one_ne_zero (by rw [one_smul, hc, wallNormal_nsmul])).symm
    have hcond : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y ≠ 0 →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          intPairing (wallNormal ν) (γ t) ≠ 0 ∧ intPairing (wallNormal ν) (γ' t) ≠ 0 := by
      intro ν hν hne
      refine hnear _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hν)) ?_
      have h := hs ν hν
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [sign_neg hlt, eq_comm, sign_eq_neg_one_iff] at h
        exact mul_pos_of_neg_of_neg hlt h
      · rw [sign_pos hgt, eq_comm, sign_eq_one_iff] at h
        exact mul_pos hgt h
    obtain ⟨M, hMn, hM⟩ := hsingle γ (fun ν hν hne t ht => (hcond ν hν hne t ht).1) hz hγ
    obtain ⟨M', hMn', hM'⟩ := hsingle γ' (fun ν hν hne t ht => (hcond ν hν hne t ht).2) hz' hγ'
    obtain ⟨m, hm⟩ := exists_wallHeight_eq_one hn
    have e := hF.coeff_add_eq hn hj0 hγ hγ' h0 h1 hz hz' hd hd' hM hM' hm
    have htrunc : truncBelow (j • n).degree n (F n y) = truncBelow (j • n).degree n (F n y') := by
      ext i
      rw [coeff_truncBelow, coeff_truncBelow]
      split_ifs with hi
      · rw [hdeg] at hi
        exact ih i (Nat.lt_of_mul_lt_mul_right hi) (hi.le.trans hj)
      · rfl
    simp only [List.map_cons, List.map_nil, crossingEvent, hMn, hMn', he, he', htrunc,
      sign_neg (hd (1 / 2)), sign_neg (hd' (1 / 2))] at e
    exact add_left_cancel e

end Cluster
