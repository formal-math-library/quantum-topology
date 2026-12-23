/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Lemmas.Cluster.Scattering.PolynomialPath

/-!
# The walls of a cluster family and of its mutation

On a side `e` of the hyperplane of `e k` the discrepancy of two cluster families at `j • n` is
constant along the hyperplane of `n` once it vanishes in the lower layers. If `p*(n)` stays on the
side it vanishes, since both families have the far series there. The crossing of the hyperplane of
`e k` multiplies a layer of a transport by a power of `1 + X`, which commutes with the reflection
of the layer, so it vanishes on the other side too.

## Main statements

* `Cluster.IsClusterFamily.wallsAgree`;
* `Cluster.IsClusterFamily.mapShearAgree_pathTransport`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- Points on one side of the hyperplanes of some covectors are joined by a generic path on
that side. -/
theorem exists_isGenericPath_side {a b : ι → ℝ} (hab : a ≠ b) (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) {U : Set (ι → ℝ)} (hU : IsOpen U) (hconv : Convex ℝ U) (haU : a ∈ U)
    (hbU : b ∈ U) :
    ∃ γ : ℝ → ι → ℝ, IsGenericPath γ ∧ γ 0 = a ∧ γ 1 = b ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U :=
  exists_isGenericPath_segment hab ha hb hU fun _ ht =>
    hconv.add_smul_sub_mem haU hbU ht

/-- An open half space of a covector is open and convex. -/
theorem isOpen_convex_setOf_pos (e : ℝ) (c : ι → ℤ) :
    IsOpen {z : ι → ℝ | 0 < e * intPairing c z} ∧
      Convex ℝ {z : ι → ℝ | 0 < e * intPairing c z} := by
  refine ⟨isOpen_lt continuous_const ((continuous_intPairing c).const_smul e),
    convex_halfSpace_gt ?_ 0⟩
  exact ⟨fun x y => by rw [intPairing_add_right, mul_add],
    fun t x => by rw [intPairing_smul_right, smul_eq_mul]; ring⟩

/-- A path that crosses a hyperplane with negative speed starts above it and ends below it. -/
theorem sign_of_deriv_neg {n : ι → ℤ} {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ)
    (hz : ∀ t, intPairing n (γ t) = 0 ↔ t = 1 / 2) (hd : ∀ t, intPairing n (deriv γ t) < 0) :
    0 < intPairing n (γ 0) ∧ intPairing n (γ 1) < 0 := by
  have hanti : StrictAnti fun t => intPairing n (γ t) := strictAnti_of_deriv_neg fun t => by
    rw [(hasDerivAt_intPairing_comp _ ((hγ.1.differentiable (by simp)) t)).deriv]
    exact hd t
  have h0 := hanti (show (0 : ℝ) < 1 / 2 by norm_num)
  have h1 := hanti (show (1 / 2 : ℝ) < 1 by norm_num)
  simp only [(hz (1 / 2)).2 rfl] at h0 h1
  exact ⟨h0, h1⟩

/-- The times at which a generic path meets the hyperplane of a degree form a finite set. -/
theorem IsGenericPath.exists_finset_zero {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {n : ex →₀ ℕ}
    (hn : n ≠ 0) : ∃ T : Finset ℝ,
      ∀ t, t ∈ T ↔ t ∈ Set.Icc (0 : ℝ) 1 ∧ intPairing (wallNormal n) (γ t) = 0 := by
  classical
  obtain ⟨ts, Ns, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) n.degree
  refine ⟨ts.toFinset.filter fun t => intPairing (wallNormal n) (γ t) = 0, fun t => ?_⟩
  rw [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h => ⟨⟨(hts.2.1 t h.1).1.1.le, (hts.2.1 t h.1).1.2.le⟩, h.2⟩,
    fun h => ⟨(hts.2.2 t h.1 n hn le_rfl h.2).1, h.2⟩⟩

variable [DecidableEq ι] {K : Type*} [Field K] [CharZero K] {k : ex} {c : ι → ℕ}
  {B : Matrix ι ex ℤ} {F F' : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries K}

omit [Fintype ι] [DecidableEq ι] in
/-- The pairing of `p*` with `e k` does not see the coordinate at `k`. -/
theorem wallExponent_update_self (hB : ∀ i j : ex, B i j = -B j i) (n : ex →₀ ℕ) (a : ℕ) :
    wallExponent B (n.update k a) k = wallExponent B n k := by
  classical
  have hkk : B k k = 0 := by have := hB k k; omega
  simp only [wallExponent, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i k with rfl | hi
  · simp [hkk]
  · simp [Function.update_of_ne hi]

namespace IsConsistentFamily

variable {e : ℝ} {D : ℕ}

/-- Transports between two points of one side agree below a layer in which the series agree, and
at `j • n` too when no crossing with the hyperplane of `n` on this side has a discrepancy. -/
theorem pathTransport_shearAgree_side (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0)
    (hF : IsConsistentFamily B (1 : Kˣ) F)
    (hF' : IsConsistentFamily (shearMatrix B k c) (1 : Kˣ) F') (hD : 0 < D)
    (hside : WallsAgree k c e D F F') (hside' : WallsAgree k c (-e) D F' F) {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hUe : ∀ z ∈ U, 0 < e * z k) {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (haU : a ∈ U) (hbU : b ∈ U) :
    MapShearAgree k c (· < D) (pathTransport B 1 F a b)
        (pathTransport (shearMatrix B k c) 1 F' (shearPoint (k : ι) c a)
          (shearPoint (k : ι) c b)) ∧
      ∀ (n : ex →₀ ℕ) (j : ℕ), Finset.univ.gcd n = 1 → 0 < j → offDegree k (j • n) = D →
        (∀ x ∈ U, IsGenericOn (wallNormal n) x → wallDiscrepancy k c F F' n j x = 0) →
          ∀ m, MvPowerSeries.coeff (j • n) (pathTransport B 1 F a b m) =
            shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (pathTransport (shearMatrix B k c) 1
              F' (shearPoint (k : ι) c a) (shearPoint (k : ι) c b)
              (shearPoint (k : ι) c m))) (j • n) := by
  rcases eq_or_ne a b with rfl | hab
  · simp only [pathTransport_self]
    exact ⟨mapShearAgree_one hck _, fun n j _ _ _ _ m =>
      (mapShearAgree_one (K := K) hck (fun _ => True) m (j • n) trivial).1⟩
  obtain ⟨γ, hγ, rfl, rfl, hγU⟩ := exists_isGenericPath_side hab ha hb hU hconv haU hbU
  obtain ⟨hagree, hdisc⟩ := hF.pathTransport_shearAgree hB hck hF' hD hside hside' hγ hab
    fun t ht => hUe _ (hγU t ht)
  refine ⟨hagree, fun n j hn hj hjD h m => ?_⟩
  have hn0 := ne_zero_of_gcd_eq_one hn
  obtain ⟨T, hT⟩ := hγ.exists_finset_zero hn0
  rw [← sub_eq_zero, hdisc n j hn hj hjD T hT m]
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨ht, hz⟩ := (hT t).1 ht
  rw [h _ (hγU t ht) (hγ.2.2.2.2 t ht _ (wallNormal_ne_zero hn0) hz).1, mul_zero]

/-- Along a path of one side that crosses the hyperplane of `n` once, the discrepancy of the
transports at `j • n` is the height times that of the series. -/
theorem pathTransport_sub_shearExtend_pair (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0)
    (hF : IsConsistentFamily B (1 : Kˣ) F)
    (hF' : IsConsistentFamily (shearMatrix B k c) (1 : Kˣ) F') (hD : 0 < D)
    (hside : WallsAgree k c e D F F') (hside' : WallsAgree k c (-e) D F' F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {j : ℕ} (hj : 0 < j) (hjD : offDegree k (j • n) = D)
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ)
    (hz : ∀ t, intPairing (wallNormal n) (γ t) = 0 ↔ t = 1 / 2)
    (hd : ∀ t, intPairing (wallNormal n) (deriv γ t) < 0)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t k ≠ 0) (he : 0 < e * γ (1 / 2) k) (m : ι → ℤ) :
    MvPowerSeries.coeff (j • n) (pathTransport B 1 F (γ 0) (γ 1) m) -
        shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (pathTransport (shearMatrix B k c) 1
          F' (shearPoint (k : ι) c (γ 0)) (shearPoint (k : ι) c (γ 1))
          (shearPoint (k : ι) c m))) (j • n) =
      ((wallHeight n m : ℤ) : K) * wallDiscrepancy k c F F' n j (γ (1 / 2)) := by
  have h01 : γ 0 ≠ γ 1 := fun h => by
    obtain ⟨h0, h1⟩ := sign_of_deriv_neg hγ hz hd
    rw [h] at h0
    exact lt_asymm h0 h1
  rw [(hF.pathTransport_shearAgree hB hck hF' hD hside hside' hγ h01
    (pos_of_forall_ne_zero hγ.1.continuous hne he)).2 n j hn hj hjD {1 / 2} ?_ m,
    Finset.sum_singleton, sign_neg (hd _)]
  · simp
  · intro t
    rw [Finset.mem_singleton, hz]
    exact ⟨fun h => ⟨by rw [h]; norm_num, h⟩, fun h => h.2⟩

/-- The discrepancy is constant along the hyperplane of `n` on one side. -/
theorem wallDiscrepancy_eq (hB : ∀ i j : ex, B i j = -B j i) (hck : c k = 0)
    (hF : IsConsistentFamily B (1 : Kˣ) F)
    (hF' : IsConsistentFamily (shearMatrix B k c) (1 : Kˣ) F') (hD : 0 < D)
    (hside : WallsAgree k c e D F F') (hside' : WallsAgree k c (-e) D F' F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {j : ℕ} (hj : 0 < j) (hjD : offDegree k (j • n) = D)
    {x y : ι → ℝ} (hx : IsGenericOn (wallNormal n) x) (hy : IsGenericOn (wallNormal n) y)
    (hxe : 0 < e * x k) (hye : 0 < e * y k) :
    wallDiscrepancy k c F F' n j x = wallDiscrepancy k c F F' n j y := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₂, h0, h1, rfl, rfl, hz₁, hz₂, hd₁, hd₂, hC⟩ :=
    exists_isGenericPath_pair_near (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx hy
      {wallNormal (Finsupp.single k 1 : ex →₀ ℕ)}
  have hne := hC _ (Finset.mem_singleton_self _) (by
    simp only [intPairing_wallNormal_single]
    nlinarith [mul_pos hxe hye, mul_self_nonneg e])
  simp only [intPairing_wallNormal_single] at hne
  obtain ⟨m, hm⟩ := exists_wallHeight_eq_one hn
  have e₁ := hF.pathTransport_sub_shearExtend_pair hB hck hF' hD hside hside' hn hj hjD hγ₁ hz₁
    hd₁ (fun t ht => (hne t ht).1) hxe m
  have e₂ := hF.pathTransport_sub_shearExtend_pair hB hck hF' hD hside hside' hn hj hjD hγ₂ hz₂
    hd₂ (fun t ht => (hne t ht).2) hye m
  rw [h0, h1] at e₁
  rw [hm, Int.cast_one, one_mul] at e₁ e₂
  exact e₁.symm.trans e₂

/-- Between points of one side separated by the hyperplane of `n` the discrepancy of the
transports at `j • n` is the height times that of the series at any point of the side. -/
theorem pathTransport_sub_shearExtend_of_separated (hB : ∀ i j : ex, B i j = -B j i)
    (hck : c k = 0) (hF : IsConsistentFamily B (1 : Kˣ) F)
    (hF' : IsConsistentFamily (shearMatrix B k c) (1 : Kˣ) F') (hD : 0 < D)
    (hside : WallsAgree k c e D F F') (hside' : WallsAgree k c (-e) D F' F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {j : ℕ} (hj : 0 < j) (hjD : offDegree k (j • n) = D)
    {x a b : ι → ℝ} (hx : IsGenericOn (wallNormal n) x) (hxe : 0 < e * x k)
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (hae : 0 < e * a k) (hbe : 0 < e * b k)
    (han : 0 < intPairing (wallNormal n) a) (hbn : intPairing (wallNormal n) b < 0) (m : ι → ℤ) :
    MvPowerSeries.coeff (j • n) (pathTransport B 1 F a b m) -
        shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (pathTransport (shearMatrix B k c) 1
          F' (shearPoint (k : ι) c a) (shearPoint (k : ι) c b)
          (shearPoint (k : ι) c m))) (j • n) =
      ((wallHeight n m : ℤ) : K) * wallDiscrepancy k c F F' n j x := by
  obtain ⟨γ, γ₂, hγ, -, -, -, rfl, -, hz, -, hd, -, hC⟩ :=
    exists_isGenericPath_pair_near (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hx hx
      {wallNormal (Finsupp.single k 1 : ex →₀ ℕ)}
  have hne := hC _ (Finset.mem_singleton_self _) (by
    simp only [intPairing_wallNormal_single]
    exact mul_self_pos.2 (right_ne_zero_of_mul hxe.ne'))
  simp only [intPairing_wallNormal_single] at hne
  have hγe := pos_of_forall_ne_zero hγ.1.continuous (fun t ht => (hne t ht).1) hxe
  obtain ⟨hn0, hn1⟩ := sign_of_deriv_neg hγ hz hd
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  -- the outer pieces do not meet the hyperplane of `n`
  have piece : ∀ σ : ℝ, σ ≠ 0 → ∀ p q : ι → ℝ, IsGenericOn 0 p → IsGenericOn 0 q →
      0 < e * p k → 0 < e * q k → 0 < σ * intPairing (wallNormal n) p →
      0 < σ * intPairing (wallNormal n) q →
      MapShearAgree k c (· < D) (pathTransport B 1 F p q)
          (pathTransport (shearMatrix B k c) 1 F' (shearPoint (k : ι) c p)
            (shearPoint (k : ι) c q)) ∧
        ∀ m, MvPowerSeries.coeff (j • n) (pathTransport B 1 F p q m) =
          shearExtend k c 0 (fun μ => MvPowerSeries.coeff μ (pathTransport (shearMatrix B k c) 1
            F' (shearPoint (k : ι) c p) (shearPoint (k : ι) c q)
            (shearPoint (k : ι) c m))) (j • n) := by
    intro σ hσ p q hp hq hpe hqe hpn hqn
    obtain ⟨hU₁, hV₁⟩ :=
      isOpen_convex_setOf_pos e (wallNormal (Finsupp.single k 1 : ex →₀ ℕ) : ι → ℤ)
    obtain ⟨hU₂, hV₂⟩ := isOpen_convex_setOf_pos σ (wallNormal n : ι → ℤ)
    simp only [intPairing_wallNormal_single] at hU₁ hV₁
    obtain ⟨hlow, htop⟩ := hF.pathTransport_shearAgree_side hB hck hF' hD hside hside'
      (hU₁.inter hU₂) (hV₁.inter hV₂) (fun z hz => hz.1) hp hq ⟨hpe, hpn⟩ ⟨hqe, hqn⟩
    refine ⟨hlow, fun m => htop n j hn hj hjD (fun y hy hyn => ?_) m⟩
    have h : (0 : ℝ) < σ * intPairing (wallNormal n) y := hy.2
    rw [hyn.1, mul_zero] at h
    exact absurd h (lt_irrefl _)
  have hγg0 := hγ.2.2.1
  have hγg1 := hγ.2.2.2.1
  obtain ⟨hA₁, hT₁⟩ := piece 1 one_ne_zero a (γ 0) ha hγg0 hae (hγe 0 h0) (by linarith)
    (by linarith)
  obtain ⟨hA₃, hT₃⟩ := piece (-1) (by norm_num) (γ 1) b hγg1 hb (hγe 1 h1) hbe (by linarith)
    (by linarith)
  have h01 : γ 0 ≠ γ 1 := fun h => by
    rw [h] at hn0
    exact lt_asymm hn0 hn1
  have hA₂ := (hF.pathTransport_shearAgree hB hck hF' hD hside hside' hγ h01 hγe).1
  have hg : ∀ {p q : ι → ℝ}, IsGenericOn 0 p → IsGenericOn 0 q → ∀ m,
      MvPowerSeries.coeff 0 (pathTransport B 1 F p q m) = 1 := fun hp hq =>
    hF.coeff_pathTransport_zero hp hq
  obtain ⟨hA₁₂, hT₁₂⟩ := MapShearAgree.crossingComp hB hck hD hA₁ hA₂ (hg ha hγg0) (hg hγg0 hγg1)
  rw [hF.crossingComp_pathTransport hB ha hγg0 hγg1, hF'.crossingComp_pathTransport
    (shearMatrix_skew hB k c) (ha.shear_zero _ c) (hγg0.shear_zero _ c) (hγg1.shear_zero _ c)]
    at hA₁₂ hT₁₂
  obtain ⟨-, hT⟩ := MapShearAgree.crossingComp hB hck hD hA₁₂ hA₃ (hg ha hγg1) (hg hγg1 hb)
  rw [hF.crossingComp_pathTransport hB ha hγg1 hb, hF'.crossingComp_pathTransport
    (shearMatrix_skew hB k c) (ha.shear_zero _ c) (hγg1.shear_zero _ c) (hb.shear_zero _ c)] at hT
  rw [hT m _ hjD, hT₁₂ m _ hjD, hF.pathTransport_sub_shearExtend_pair hB hck hF' hD hside hside'
    hn hj hjD hγ hz hd (fun t ht => (hne t ht).1) hxe m, sub_eq_zero.2 (hT₁ m),
    sub_eq_zero.2 (hT₃ m)]
  simp

end IsConsistentFamily

namespace IsClusterFamily

variable {d : ι → ℕ+} {e : ℤ} {D : ℕ}

omit [DecidableEq ι] in
/-- There is no shift at an index whose column points to the side. -/
theorem mutationShift_eq_zero (hB : ∀ i j : ex, B i j = -B j i) (hd : HasMultipliers B d) {l : ex}
    (h : 0 ≤ e * B k l) : mutationShift B d k e l = 0 := by
  obtain ⟨a, ha⟩ := (hd l k).2
  have hD : (0 : ℤ) < multiplierLcm d :=
    Int.natCast_pos.2 (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
  rw [mutationShift, ha, Int.mul_ediv_cancel_left _ hD.ne', Int.toNat_eq_zero]
  have h1 : (multiplierLcm d : ℤ) * (e * a) = ((d k : ℕ) : ℤ) * (e * B l k) := by
    linear_combination -e * ha
  rw [hB k l] at h
  nlinarith [mul_nonneg (Int.natCast_nonneg (d k : ℕ)) h]

/-- The far series agree under the shear of a side where `p*(n)` stays. -/
theorem coeff_farSeries_shearDegree (hB : ∀ i j : ex, B i j = -B j i) (hd : HasMultipliers B d)
    {n : ex →₀ ℕ} (hoff : 0 < offDegree k n) (hp : 0 ≤ e * wallExponent B n k) {j : ℕ}
    (hj : 0 < j) :
    PowerSeries.coeff j (farSeries K d n) = if n k ≤ shearBound (mutationShift B d k e) n then
      PowerSeries.coeff j (farSeries K d (shearDegree k (mutationShift B d k e) 0 n)) else 0 := by
  set c := mutationShift B d k e
  have hck : c k = 0 := mutationShift_self hB d k e
  have hl : ∀ {l : ex}, n = Finsupp.single l 1 ∨ shearDegree k c 0 n = Finsupp.single l 1 →
      l ≠ k ∧ shearBound c n = 0 := by
    intro l hl
    obtain ⟨a, ha⟩ : ∃ a, n.update k a = Finsupp.single l 1 := by
      rcases hl with h | h
      · exact ⟨n k, by rw [Finsupp.update_self, h]⟩
      · exact ⟨_, h⟩
    have hlk : l ≠ k := by
      rintro rfl
      refine hoff.ne' (offDegree_eq_zero_iff.2 ?_)
      ext i
      rcases eq_or_ne i l with rfl | hi
      · simp
      · have h := DFunLike.congr_fun ha i
        simpa [Function.update_of_ne hi, Finsupp.single_eq_of_ne hi] using h
    refine ⟨hlk, ?_⟩
    rw [← shearBound_update hck n a, ha]
    have hkl : wallExponent B n k = B k l := by
      rw [← wallExponent_update_self hB n a, ha]
      simp [wallExponent, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    rw [hkl] at hp
    simp [shearBound, Finsupp.single_apply, mutationShift_eq_zero hB hd hp, c]
  by_cases hunit : ∃ l, n = Finsupp.single l 1 ∨ shearDegree k c 0 n = Finsupp.single l 1
  · obtain ⟨l, hl'⟩ := hunit
    obtain ⟨hlk, hb⟩ := hl hl'
    have hnk : n k = 0 ∨ ¬ n k ≤ shearBound c n := by omega
    rcases hl' with h | h
    · have hk0 : n k = 0 := by rw [h, Finsupp.single_eq_of_ne hlk.symm]
      have he : shearDegree k c 0 n = n := by
        ext i
        rcases eq_or_ne i k with rfl | hi
        · simp [hb, hk0]
        · rw [shearDegree_of_ne hi]
      rw [he, if_pos (by omega)]
    · by_cases hk0 : n k = 0
      · have he : shearDegree k c 0 n = n := by
          ext i
          rcases eq_or_ne i k with rfl | hi
          · simp [hb, hk0]
          · rw [shearDegree_of_ne hi]
        rw [he, if_pos (by omega)]
      · rw [if_neg (by omega), farSeries_of_ne, PowerSeries.coeff_one, if_neg hj.ne']
        intro i hi
        exact hk0 (by
          obtain ⟨hik, -⟩ := hl (Or.inl hi)
          rw [hi, Finsupp.single_eq_of_ne hik.symm])
  · push Not at hunit
    rw [farSeries_of_ne d fun i => (hunit i).1, PowerSeries.coeff_one, if_neg hj.ne']
    split_ifs with hQ
    · rw [farSeries_of_ne d fun i => (hunit i).2, PowerSeries.coeff_one, if_neg hj.ne']
    · rfl

/-- If `p*(n)` stays on the side, the series agree there at `j • n`. -/
theorem wallDiscrepancy_eq_zero_of_incoming (hF : IsClusterFamily B d F)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F') (hD : 0 < D)
    (hside : WallsAgree k (mutationShift B d k e) (e : ℝ) D F F')
    (hside' : WallsAgree k (mutationShift B d k e) (-(e : ℝ)) D F' F) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) {j : ℕ} (hj : 0 < j) (hjD : offDegree k (j • n) = D)
    (hp : 0 ≤ e * wallExponent B n k) {x : ι → ℝ} (hx : IsGenericOn (wallNormal n) x)
    (hxe : 0 < (e : ℝ) * x k) :
    wallDiscrepancy k (mutationShift B d k e) F F' n j x = 0 := by
  set c := mutationShift B d k e
  have hck : c k = 0 := mutationShift_self hF.skew d k e
  have hoff := offDegree_pos_of_intPairing_eq_zero (k := k) hn hx.1
    (right_ne_zero_of_mul hxe.ne')
  obtain ⟨T₁, hT₁⟩ := hF.far n hn x j
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℝ, ∀ T ≥ T₂, n k ≤ shearBound c n →
      IsGenericOn (wallNormal n) (x + T • fun i => (wallExponent B n i : ℝ)) →
      PowerSeries.coeff j (F' (shearDegree k c 0 n) (shearPoint (k : ι) c
          (x + T • fun i => (wallExponent B n i : ℝ)))) =
        PowerSeries.coeff j (farSeries K d (shearDegree k c 0 n)) := by
    by_cases hQ : n k ≤ shearBound c n
    · obtain ⟨T₂, hT₂⟩ := hF'.far (shearDegree k c 0 n) (gcd_shearDegree hck hQ hn)
        (shearPoint (k : ι) c x) j
      refine ⟨T₂, fun T hT _ hg => ?_⟩
      have hdir : (fun i => (wallExponent (shearMatrix B k c) (shearDegree k c 0 n) i : ℝ)) =
          shearPoint (k : ι) c fun i => (wallExponent B n i : ℝ) := by
        have h := shearPoint_wallExponent hF.skew hck (s := 0) (n := n) (by simpa using hQ)
        rw [shearPoint_intCast, h]
        simp
      have h' := hg.shear (k : ι) c
      rw [← wallNormal_shearDegree hck hQ, shearPoint_add, shearPoint_smul, ← hdir] at h'
      rw [shearPoint_add, shearPoint_smul, ← hdir]
      exact hT₂ T hT h'
    · exact ⟨0, fun T _ h => absurd h hQ⟩
  have hdir : intPairing (wallNormal n) (fun i => (wallExponent B n i : ℝ)) = 0 := by
    rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hF.skew,
      Int.cast_zero]
  obtain ⟨T, hT, hy⟩ := hx.exists_add_smul_ge hdir (max (max T₁ T₂) 0)
  have hye : 0 < (e : ℝ) * (x + T • fun i => (wallExponent B n i : ℝ)) k := by
    have h1 : (0 : ℝ) ≤ (e : ℝ) * wallExponent B n k := by exact_mod_cast hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg ((le_max_right _ _).trans hT) h1]
  rw [hF.consistent.wallDiscrepancy_eq hF.skew hck hF'.consistent hD hside hside' hn hj hjD hx hy
      hxe hye, wallDiscrepancy, sub_eq_zero,
    hT₁ T (((le_max_left _ _).trans (le_max_left _ _)).trans hT) hy,
    coeff_farSeries_shearDegree hF.skew hF.multipliers hoff hp hj]
  split_ifs with hQ
  · exact (hT₂ T (((le_max_right _ _).trans (le_max_left _ _)).trans hT) hQ hy).symm
  · rfl

/-- In a layer whose `p*` stays on the side the transports of the side agree. -/
theorem coeff_pathTransport_of_incoming (hF : IsClusterFamily B d F)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F') (hD : 0 < D)
    (hside : WallsAgree k (mutationShift B d k e) (e : ℝ) D F F')
    (hside' : WallsAgree k (mutationShift B d k e) (-(e : ℝ)) D F' F) {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (hae : 0 < (e : ℝ) * a k)
    (hbe : 0 < (e : ℝ) * b k) {μ : ex →₀ ℕ} (hμ : offDegree k μ = D)
    (hp : 0 ≤ e * wallExponent B μ k) (m : ι → ℤ) :
    MvPowerSeries.coeff μ (pathTransport B 1 F a b m) =
      shearExtend k (mutationShift B d k e) 0 (fun ν => MvPowerSeries.coeff ν (pathTransport
        (shearMatrix B k (mutationShift B d k e)) 1 F'
        (shearPoint (k : ι) (mutationShift B d k e) a)
        (shearPoint (k : ι) (mutationShift B d k e) b)
        (shearPoint (k : ι) (mutationShift B d k e) m))) μ := by
  obtain ⟨g, n, hg, hn, rfl, -⟩ := exists_eq_nsmul_primitive (k := μ) fun h => by
    rw [h, offDegree, Finsupp.erase_zero, map_zero] at hμ
    omega
  obtain ⟨hU, hV⟩ :=
    isOpen_convex_setOf_pos (e : ℝ) (wallNormal (Finsupp.single k 1 : ex →₀ ℕ) : ι → ℤ)
  simp only [intPairing_wallNormal_single] at hU hV
  refine (hF.consistent.pathTransport_shearAgree_side hF.skew (mutationShift_self hF.skew d k e)
    hF'.consistent hD hside hside' hU hV (fun _ h => h) ha hb hae hbe).2 n g hn hg hμ
    (fun x hxU hx => hF.wallDiscrepancy_eq_zero_of_incoming hF' hD hside hside' hn hg hμ ?_ hx hxU)
    m
  rw [wallExponent_nsmul, Pi.smul_apply, nsmul_eq_mul] at hp
  exact nonneg_of_mul_nonneg_right (by rwa [mul_left_comm] at hp) (by exact_mod_cast hg)

/-- The crossing of the hyperplane of `e k` multiplies a layer of a transport, for an exponent
without coordinate at `k`, by a power of `1 + X`. -/
theorem coeff_pathTransport_layer_cross (hF : IsClusterFamily B d F) {f : ℤ}
    (hf : f = 1 ∨ f = -1) {zA zB Af Ae Bf Be : ι → ℝ}
    (hzA : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) zA)
    (hzB : IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) zB)
    (hAf : IsGenericOn 0 Af) (hAe : IsGenericOn 0 Ae) (hBf : IsGenericOn 0 Bf)
    (hBe : IsGenericOn 0 Be) (hAfk : 0 < (f : ℝ) * Af k) (hAek : (f : ℝ) * Ae k < 0)
    (hBfk : 0 < (f : ℝ) * Bf k) (hBek : (f : ℝ) * Be k < 0) {ν : ex →₀ ℕ}
    (hA : ∀ p ≤ ν, intPairing (wallNormal p) zA ≠ 0 →
      0 < intPairing (wallNormal p) Af * intPairing (wallNormal p) zA ∧
      0 < intPairing (wallNormal p) Ae * intPairing (wallNormal p) zA)
    (hB : ∀ p ≤ ν, intPairing (wallNormal p) zB ≠ 0 →
      0 < intPairing (wallNormal p) Bf * intPairing (wallNormal p) zB ∧
      0 < intPairing (wallNormal p) Be * intPairing (wallNormal p) zB)
    {m : ι → ℤ} (hm : m k = 0) {H : ℕ}
    (hH : (multiplierLcm d : ℤ) * H = f * ((d k : ℕ) * wallExponent B ν k)) :
    MvPowerSeries.coeff ν (pathTransport B 1 F Ae Be m) =
      ∑ l ∈ Finset.range (ν k + 1), (H.choose l : K) *
        MvPowerSeries.coeff (ν.update k (ν k - l)) (pathTransport B 1 F Af Bf m) := by
  classical
  have hcomm : crossingComp B (pathTransport B 1 F Bf Be) (pathTransport B 1 F Af Bf) m =
      crossingComp B (pathTransport B 1 F Ae Be) (pathTransport B 1 F Af Ae) m := by
    rw [hF.consistent.crossingComp_pathTransport hF.skew hAf hBf hBe,
      hF.consistent.crossingComp_pathTransport hF.skew hAf hAe hBe]
  have hr : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries K) = 1 := by simp
  have h := congrArg (MvPowerSeries.coeff ν) hcomm
  rw [coeff_crossingComp, coeff_crossingComp] at h
  -- only the degree zero of the crossing at `A` contributes
  rw [Finset.sum_eq_single_of_mem (f := fun p => MvPowerSeries.coeff p.1
    (pathTransport B 1 F Af Ae m) * MvPowerSeries.coeff p.2
      (pathTransport B 1 F Ae Be (m + wallExponent B p.1))) (0, ν)
    (mem_antidiagonal.2 (zero_add ν)) fun p hp hne => ?_] at h
  swap
  · rw [hF.coeff_pathTransport_cross_single k hf hzA hAf hAe hAfk hAek hA m
      ((mem_antidiagonal.1 hp) ▸ le_self_add : p.1 ≤ ν), hm]
    split_ifs with h0
    · rw [mul_zero, Int.cast_zero, mul_zero, ratPower_zero hr, PowerSeries.coeff_one, if_neg,
        zero_mul]
      intro hk
      refine hne (Prod.ext ?_ ?_)
      · rw [offDegree_eq_zero_iff.1 h0, hk, Finsupp.single_zero]
      · rw [← mem_antidiagonal.1 hp, offDegree_eq_zero_iff.1 h0, hk, Finsupp.single_zero, zero_add]
    · exact zero_mul _
  rw [wallExponent_zero, add_zero, hF.consistent.coeff_pathTransport_zero hAf hAe, one_mul] at h
  rw [← h]
  -- the crossing at `B` has degrees along `e k` only
  rw [sum_antidiagonal_eq_sum_single k _ ν fun p hp h0 => ?_]
  swap
  · rw [hF.coeff_pathTransport_cross_single k hf hzB hBf hBe hBfk hBek hB _
      ((mem_antidiagonal.1 hp) ▸ le_add_self : p.2 ≤ ν), if_neg h0, mul_zero]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hle : (Finsupp.single k l : ex →₀ ℕ) ≤ ν := Finsupp.single_le_iff.2 (by omega)
    rw [mul_comm]
    congr 1
    rw [hF.coeff_pathTransport_cross_single k hf hzB hBf hBe hBfk hBek hB _ hle,
      if_pos (by simp [offDegree]), Finsupp.single_eq_same, Pi.add_apply, hm, zero_add,
      wallExponent_update_self hF.skew]
    have hexp : ((d k : ℕ) : ℚ) / multiplierLcm d * ((f * wallExponent B ν k : ℤ) : ℚ) = H := by
      have hD : (multiplierLcm d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (multiplierLcm_ne_zero d)
      have hH' : (multiplierLcm d : ℚ) * H = f * ((d k : ℕ) * wallExponent B ν k) := by
        exact_mod_cast hH
      rw [div_mul_eq_mul_div, div_eq_iff hD]
      push_cast
      linear_combination -hH'
    rw [hexp, ratPower_natCast hr, ← Polynomial.coeff_one_add_X_pow K H l, ← Polynomial.coeff_coe,
      Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]

/-- If `p*(n)` leaves the side, the series agree there at `j • n`. -/
theorem wallDiscrepancy_eq_zero_of_outgoing (hF : IsClusterFamily B d F) (he : e = 1 ∨ e = -1)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F') (hD : 0 < D)
    (hside : ∀ f : ℤ, f = 1 ∨ f = -1 → WallsAgree k (mutationShift B d k f) (f : ℝ) D F F')
    (hside' : ∀ f : ℤ, f = 1 ∨ f = -1 → WallsAgree k (mutationShift B d k f) (-(f : ℝ)) D F' F)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {j : ℕ} (hj : 0 < j)
    (hjD : offDegree k (j • n) = D) (hp : e * wallExponent B n k < 0) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (hxe : 0 < (e : ℝ) * x k) :
    wallDiscrepancy k (mutationShift B d k e) F F' n j x = 0 := by
  classical
  set f := -e with hfe
  have hf : f = 1 ∨ f = -1 := by omega
  set ce := mutationShift B d k e with hce
  set cf := mutationShift B d k f with hcf
  have hB := hF.skew
  have hd := hF.multipliers
  have hcek : ce k = 0 := mutationShift_self hB d k e
  have hcfk : cf k = 0 := mutationShift_self hB d k f
  have hM : shearMatrix B k cf = shearMatrix B k ce := shearMatrix_mutationShift_neg hB hd k e
  set B' := shearMatrix B k ce with hB'def
  have hB' : ∀ i l : ex, B' i l = -B' l i := shearMatrix_skew hB k ce
  set ν := j • n with hνdef
  set P := wallExponent B ν k with hPdef
  have hP : 0 < f * P := by
    rw [hPdef, hνdef, wallExponent_nsmul, Pi.smul_apply, nsmul_eq_mul, hfe]
    nlinarith [mul_neg_of_pos_of_neg (Int.natCast_pos.2 hj) hp]
  have hlineP : ∀ a, wallExponent B (ν.update k a) k = P := fun a =>
    wallExponent_update_self hB ν a
  have hlineP' : ∀ a, wallExponent B' (ν.update k a) k = -P := fun a => by
    rw [wallExponent, hB'def, shearMatrix_mulVec hB hcek, if_pos rfl]
    exact congrArg Neg.neg (hlineP a)
  set C := shearBound cf ν
  have hbd := shearBound_mutationShift_sub hB hd k f ν
  rw [show mutationShift B d k (-f) = ce by rw [hfe, neg_neg], ← hcf, ← hPdef] at hbd
  obtain ⟨H, hH⟩ : ∃ H : ℕ, shearBound ce ν = C + H := by
    refine ⟨shearBound ce ν - C, (Nat.add_sub_cancel' ?_).symm⟩
    have h1 : 0 < (multiplierLcm d : ℤ) := Int.natCast_pos.2
      (Nat.pos_of_ne_zero (multiplierLcm_ne_zero d))
    have h2 : 0 ≤ (multiplierLcm d : ℤ) * ((shearBound ce ν : ℤ) - C) := by
      rw [hbd, mul_left_comm]
      exact mul_nonneg (Int.natCast_nonneg _) hP.le
    have := nonneg_of_mul_nonneg_right h2 h1
    omega
  have hH₁ : (multiplierLcm d : ℤ) * H = f * ((d k : ℕ) * P) := by
    rw [← hbd, hH]
    push_cast
    ring
  -- the degrees whose signs the auxiliary points keep
  set M := ν.update k (ν k + (C + H))
  set S : Finset (ι → ℤ) := (Finset.Iic M).image (fun p => (wallNormal p : ι → ℤ)) ∪
    ((Finset.Iic M).image (fun p => shearCovector (k : ι) cf (wallNormal p)) ∪
      (Finset.Iic M).image fun p => shearCovector (k : ι) ce (wallNormal p))
  have hνM : ν ≤ M := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simp [M]
    · simp [M, Function.update_of_ne hi]
  have hν'M : ν.update k (C + H - ν k) ≤ M := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · simp [M]
      omega
    · simp [M, Function.update_of_ne hi]
  obtain ⟨i₀, hi₀, hi₀k⟩ : ∃ i, n i ≠ 0 ∧ i ≠ k := by
    by_contra! h
    have : offDegree k n = 0 := by
      rw [offDegree_eq_zero_iff]
      ext i
      rcases eq_or_ne i k with rfl | hi
      · simp
      · rw [Finsupp.single_eq_of_ne hi]
        by_contra hne
        exact hi (h i hne)
    rw [offDegree_nsmul, this, mul_zero] at hjD
    omega
  set m : ι → ℤ := Pi.single (i₀ : ι) 1
  have hi₀k' : (k : ι) ≠ i₀ := fun h => hi₀k (Subtype.ext h.symm)
  have hm : m k = 0 := Pi.single_eq_of_ne hi₀k' _
  have hheight : wallHeight n m = n i₀ := by
    rw [wallHeight_eq_sum, Finset.sum_eq_single i₀
      (fun i _ hi => by simp [m, Pi.single_eq_of_ne fun e => hi (Subtype.ext e)]) (by simp)]
    simp [m]
  -- generic points of the hyperplane of `e k` on both sides of the hyperplane of `n`
  have hz : ∀ σ : ℝ, σ ≠ 0 → ∃ z : ι → ℝ,
      IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) z ∧
        0 < σ * intPairing (wallNormal n) z := by
    intro σ hσ
    have hw0 : intPairing (wallNormal (Finsupp.single k 1 : ex →₀ ℕ))
        (σ • Pi.single (i₀ : ι) (1 : ℝ)) = 0 := by
      rw [intPairing_wallNormal_single]
      simp [Pi.single_eq_of_ne hi₀k']
    have hopen := (isOpen_convex_setOf_pos σ (wallNormal n : ι → ℤ)).1
    obtain ⟨z, hz, hzg⟩ := exists_isGenericOn_nhds _ hw0 (hopen.mem_nhds (by
      change 0 < σ * intPairing (wallNormal n) (σ • Pi.single (i₀ : ι) (1 : ℝ))
      rw [intPairing_smul_right, ← mul_assoc]
      refine mul_pos (mul_self_pos.2 hσ) ?_
      simpa [intPairing, dotProduct, Pi.single_apply, wallNormal_coe] using Nat.pos_of_ne_zero hi₀))
    exact ⟨z, hzg, hz⟩
  obtain ⟨zA, hzA, hzAn⟩ := hz 1 one_ne_zero
  obtain ⟨zB, hzB, hzBn⟩ := hz (-1) (by norm_num)
  rw [one_mul] at hzAn
  have hzk : ∀ {z : ι → ℝ}, IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) z →
      z k = 0 := fun h => (intPairing_wallNormal_single k _).symm.trans h.1
  have hz0 : ∀ {z : ι → ℝ} (r : ℝ), z k = 0 → 0 ≤ r * z k := fun _ h => by rw [h, mul_zero]
  have hfR : (f : ℝ) ≠ 0 := by rcases hf with h | h <;> simp [h]
  have heR : (e : ℝ) ≠ 0 := by rcases he with h | h <;> simp [h]
  have hef : (f : ℝ) = -(e : ℝ) := by rw [hfe, Int.cast_neg]
  obtain ⟨Af, hAf, hAfk, hAfS⟩ := exists_isGenericOn_zero_side (hz0 _ (hzk hzA)) hfR S
  obtain ⟨Ae, hAe, hAek, hAeS⟩ := exists_isGenericOn_zero_side (hz0 _ (hzk hzA)) heR S
  obtain ⟨Bf, hBf, hBfk, hBfS⟩ := exists_isGenericOn_zero_side (hz0 _ (hzk hzB)) hfR S
  obtain ⟨Be, hBe, hBek, hBeS⟩ := exists_isGenericOn_zero_side (hz0 _ (hzk hzB)) heR S
  -- the relation of the two sides in the first family
  have hrel : MvPowerSeries.coeff ν (pathTransport B 1 F Ae Be m) =
      ∑ l ∈ Finset.range (ν k + 1), (H.choose l : K) *
        MvPowerSeries.coeff (ν.update k (ν k - l)) (pathTransport B 1 F Af Bf m) := by
    refine hF.coeff_pathTransport_layer_cross hf hzA hzB hAf hAe hBf hBe hAfk
      (by rw [hef]; linarith) hBfk (by rw [hef]; linarith) (fun p hp h => ?_) (fun p hp h => ?_)
      hm hH₁
    all_goals
      have hpS : (wallNormal p : ι → ℤ) ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.2 (hp.trans hνM)))
    · exact ⟨hAfS _ hpS h, hAeS _ hpS h⟩
    · exact ⟨hBfS _ hpS h, hBeS _ hpS h⟩
  -- the relation in the second family
  set ν' := ν.update k (C + H - ν k)
  have hshear : ∀ z : ι → ℝ, z k = 0 → shearPoint (k : ι) ce z = shearPoint (k : ι) cf z :=
    fun z hz => shearPoint_congr _ _ _ hz
  have hm' : shearPoint (k : ι) ce m = m ∧ shearPoint (k : ι) cf m = m := by
    constructor <;>
    · funext i
      rcases eq_or_ne i (k : ι) with rfl | hi
      · simp [hm]
      · simp [shearPoint_of_ne hi, hm]
  have hgen' : ∀ {z : ι → ℝ}, IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) z →
      IsGenericOn (wallNormal (Finsupp.single k 1 : ex →₀ ℕ)) (shearPoint (k : ι) ce z) := by
    intro z hz
    exact (hz.shear (k : ι) ce).of_intPairing_eq_zero
      (wallNormal_ne_zero (by simp)) (by rw [intPairing_wallNormal_single, shearPoint_self,
        hzk hz, neg_zero])
  have hsign : ∀ p ≤ ν', ∀ z : ι → ℝ, z k = 0 → ∀ af ae : ι → ℝ,
      (∀ q ∈ S, intPairing q z ≠ 0 → 0 < intPairing q af * intPairing q z) →
      (∀ q ∈ S, intPairing q z ≠ 0 → 0 < intPairing q ae * intPairing q z) →
      intPairing (wallNormal p) (shearPoint (k : ι) ce z) ≠ 0 →
      0 < intPairing (wallNormal p) (shearPoint (k : ι) cf af) *
          intPairing (wallNormal p) (shearPoint (k : ι) ce z) ∧
        0 < intPairing (wallNormal p) (shearPoint (k : ι) ce ae) *
          intPairing (wallNormal p) (shearPoint (k : ι) ce z) := by
    intro p hp z hz af ae haf hae h
    have key : ∀ (c : ι → ℕ) (w : ι → ℝ), intPairing (wallNormal p) (shearPoint (k : ι) c w) =
        intPairing (shearCovector (k : ι) c (wallNormal p)) w := fun c w => by
      rw [← intPairing_shearCovector (k : ι) c (shearCovector (k : ι) c (wallNormal p)),
        shearCovector_shearCovector]
    have hpM : p ∈ Finset.Iic M := Finset.mem_Iic.2 (hp.trans hν'M)
    constructor
    · rw [hshear z hz, key, key] at *
      exact haf _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpM))) h
    · rw [key] at h
      rw [key, key]
      exact hae _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpM))) h
  have hrel' : MvPowerSeries.coeff ν' (pathTransport B' 1 F' (shearPoint (k : ι) ce Ae)
        (shearPoint (k : ι) ce Be) m) =
      ∑ l ∈ Finset.range (ν' k + 1), (H.choose l : K) * MvPowerSeries.coeff (ν'.update k (ν' k - l))
        (pathTransport B' 1 F' (shearPoint (k : ι) cf Af) (shearPoint (k : ι) cf Bf) m) := by
    refine hF'.coeff_pathTransport_layer_cross he (hgen' hzA) (hgen' hzB) (hAf.shear_zero _ cf)
      (hAe.shear_zero _ ce) (hBf.shear_zero _ cf) (hBe.shear_zero _ ce) ?_ ?_ ?_ ?_
      (fun p hp h => ?_) (fun p hp h => ?_) hm ?_
    · rw [shearPoint_self]
      rw [hef] at hAfk
      linarith
    · rw [shearPoint_self]
      linarith
    · rw [shearPoint_self]
      rw [hef] at hBfk
      linarith
    · rw [shearPoint_self]
      linarith
    · exact ⟨(hsign p hp zA (hzk hzA) Af Ae hAfS hAeS h).1,
        (hsign p hp zA (hzk hzA) Af Ae hAfS hAeS h).2⟩
    · exact ⟨(hsign p hp zB (hzk hzB) Bf Be hBfS hBeS h).1,
        (hsign p hp zB (hzk hzB) Bf Be hBfS hBeS h).2⟩
    · rw [hlineP', hH₁, hfe]
      ring
  -- the agreement on the side `f` in the layer
  have hinF : ∀ l, MvPowerSeries.coeff (ν.update k l) (pathTransport B 1 F Af Bf m) =
      if l ≤ C then MvPowerSeries.coeff (ν.update k (C - l))
        (pathTransport B' 1 F' (shearPoint (k : ι) cf Af) (shearPoint (k : ι) cf Bf) m)
      else 0 := by
    intro l
    rw [hF.coeff_pathTransport_of_incoming (k := k) (e := f) (by rwa [← hcf, hM]) hD
      (hside f hf) (hside' f hf) hAf hBf hAfk hBfk (μ := ν.update k l)
      (by rw [← hjD]; simp [offDegree]) (by rw [hlineP]; exact hP.le) m, ← hcf, hM, hm'.2]
    simp only [shearExtend, shearBound_update hcfk, shearDegree, add_zero, Finsupp.coe_update,
      Function.update_self]
    have e1 : (ν.update k l).update k (C - l) = ν.update k (C - l) := by
      ext i
      rcases eq_or_ne i k with rfl | hi <;> simp [*]
    rw [e1]
  have hM' : shearMatrix B' k cf = B := by
    rw [← hM, shearMatrix_shearMatrix]
  have hshift : mutationShift B' d k (-f) = cf := by
    rw [← hM, mutationShift_shearMatrix hd]
  have hinF' : ∀ l, MvPowerSeries.coeff (ν.update k l)
        (pathTransport B' 1 F' (shearPoint (k : ι) cf Af) (shearPoint (k : ι) cf Bf) m) =
      if l ≤ C then MvPowerSeries.coeff (ν.update k (C - l)) (pathTransport B 1 F Af Bf m)
      else 0 := by
    intro l
    have hcast : (((-f : ℤ)) : ℝ) = -(f : ℝ) := Int.cast_neg f
    rw [hF'.coeff_pathTransport_of_incoming (k := k) (e := -f) (by rwa [hshift, hM']) hD
      (by rw [hshift, hcast]; exact hside' f hf)
      (by rw [hshift, hcast, neg_neg]; exact hside f hf)
      (hAf.shear_zero _ cf) (hBf.shear_zero _ cf)
      (by rw [hcast, shearPoint_self]; linarith) (by rw [hcast, shearPoint_self]; linarith)
      (μ := ν.update k l) (by rw [← hjD]; simp [offDegree])
      (by rw [hlineP', neg_mul_neg]; exact hP.le) m, hshift, hM', hm'.2]
    simp only [shearExtend, shearBound_update hcfk, shearDegree, add_zero, Finsupp.coe_update,
      Function.update_self, shearPoint_shearPoint]
    have e1 : (ν.update k l).update k (C - l) = ν.update k (C - l) := by
      ext i
      rcases eq_or_ne i k with rfl | hi <;> simp [*]
    rw [e1]
  -- reflect the layer and compare
  have hrefl := reflect_binomial_layer C H
    (fun l => MvPowerSeries.coeff (ν.update k l) (pathTransport B 1 F Af Bf m))
    (fun l => MvPowerSeries.coeff (ν.update k l)
      (pathTransport B' 1 F' (shearPoint (k : ι) cf Af) (shearPoint (k : ι) cf Bf) m))
    _ _ (fun _ => rfl) (fun _ => rfl) hinF hinF' (ν k)
  have hdisc : MvPowerSeries.coeff ν (pathTransport B 1 F Ae Be m) =
      shearExtend k ce 0 (fun μ => MvPowerSeries.coeff μ (pathTransport B' 1 F'
        (shearPoint (k : ι) ce Ae) (shearPoint (k : ι) ce Be) (shearPoint (k : ι) ce m))) ν := by
    rw [hrel, hrefl, shearExtend, shearDegree, add_zero, hH, hm'.1]
    refine if_congr Iff.rfl ?_ rfl
    rw [show ν.update k (C + H - ν k) = ν' from rfl, hrel']
    have e1 : ν' k = C + H - ν k := by simp [ν']
    rw [e1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e2 : ν'.update k (C + H - ν k - l) = ν.update k (C + H - ν k - l) := by
      ext i
      rcases eq_or_ne i k with rfl | hi <;> simp [ν', *]
    rw [e2]
  -- the discrepancy at `n` on the side `e`
  have hnS : (wallNormal n : ι → ℤ) ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_Iic.2 (le_trans (le_self_nsmul (zero_le (a := n)) hj.ne') hνM)))
  have han : 0 < intPairing (wallNormal n) Ae :=
    pos_of_mul_pos_left (hAeS _ hnS hzAn.ne') hzAn.le
  have hbn : intPairing (wallNormal n) Be < 0 := by
    have h := hBeS _ hnS (by linarith)
    nlinarith
  have h := hF.consistent.pathTransport_sub_shearExtend_of_separated hB hcek hF'.consistent hD
    (hside e he) (hside' e he) hn hj hjD hx hxe hAe hBe hAek hBek han hbn m
  rw [← hνdef, ← hB'def, hdisc, sub_self, hheight] at h
  refine (mul_eq_zero.1 h.symm).resolve_left ?_
  simpa using hi₀

/-- The walls of a cluster family and of its mutation agree on each side of the hyperplane of
`e k`. -/
theorem wallsAgree (hF : IsClusterFamily B d F) (he : e = 1 ∨ e = -1)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F') (D : ℕ) :
    WallsAgree k (mutationShift B d k e) (e : ℝ) D F F' := by
  induction D generalizing B F F' e with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ D ih =>
    intro n j x hn hx hxe hj hjD
    have hboth : ∀ f : ℤ, f = 1 ∨ f = -1 →
        WallsAgree k (mutationShift B d k f) (f : ℝ) D F F' ∧
          WallsAgree k (mutationShift B d k f) (-(f : ℝ)) D F' F := by
      intro f hf
      have hM : shearMatrix B k (mutationShift B d k f) =
          shearMatrix B k (mutationShift B d k e) := by
        rcases hf with rfl | rfl <;> rcases he with rfl | rfl
        · rfl
        · exact (shearMatrix_mutationShift_neg hF.skew hF.multipliers k 1).symm
        · exact shearMatrix_mutationShift_neg hF.skew hF.multipliers k 1
        · rfl
      rw [← hM] at hF'
      refine ⟨ih hF hf hF', ?_⟩
      have h := ih hF' (e := -f) (by omega) (F' := F)
        (by rwa [mutationShift_shearMatrix hF.multipliers, shearMatrix_shearMatrix])
      rwa [mutationShift_shearMatrix hF.multipliers, Int.cast_neg] at h
    rcases (Nat.lt_succ_iff.1 hjD).lt_or_eq with hlt | heq
    · exact (hboth e he).1 n j x hn hx hxe hj hlt
    have hD : 0 < D := heq ▸ by
      rw [offDegree_nsmul]
      exact Nat.mul_pos hj
        (offDegree_pos_of_intPairing_eq_zero hn hx.1 (right_ne_zero_of_mul hxe.ne'))
    rcases le_or_gt 0 (e * wallExponent B n k) with hp | hp
    · exact hF.wallDiscrepancy_eq_zero_of_incoming hF' hD (hboth e he).1 (hboth e he).2 hn hj heq
        hp hx hxe
    · exact hF.wallDiscrepancy_eq_zero_of_outgoing he hF' hD (fun f hf => (hboth f hf).1)
        (fun f hf => (hboth f hf).2) hn hj heq hp hx hxe

/-- The transports between points of one side agree under the shear of the side. -/
theorem mapShearAgree_pathTransport (hF : IsClusterFamily B d F) (he : e = 1 ∨ e = -1)
    (hF' : IsClusterFamily (shearMatrix B k (mutationShift B d k e)) d F') (P : ℕ → Prop)
    {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) (hae : 0 < (e : ℝ) * a k)
    (hbe : 0 < (e : ℝ) * b k) :
    MapShearAgree k (mutationShift B d k e) P (pathTransport B 1 F a b)
      (pathTransport (shearMatrix B k (mutationShift B d k e)) 1 F'
        (shearPoint (k : ι) (mutationShift B d k e) a)
        (shearPoint (k : ι) (mutationShift B d k e) b)) := by
  intro m ν _
  have hside' : ∀ D, WallsAgree k (mutationShift B d k e) (-(e : ℝ)) D F' F := fun D => by
    have h := hF'.wallsAgree (k := k) (e := -e) (by omega) (F' := F)
      (by rwa [mutationShift_shearMatrix hF.multipliers, shearMatrix_shearMatrix]) D
    rwa [mutationShift_shearMatrix hF.multipliers, Int.cast_neg] at h
  obtain ⟨hU, hV⟩ :=
    isOpen_convex_setOf_pos (e : ℝ) (wallNormal (Finsupp.single k 1 : ex →₀ ℕ) : ι → ℤ)
  simp only [intPairing_wallNormal_single] at hU hV
  exact (hF.consistent.pathTransport_shearAgree_side hF.skew (mutationShift_self hF.skew d k e)
    hF'.consistent (Nat.succ_pos _) (hF.wallsAgree he hF' _) (hside' _) hU hV (fun _ h => h)
    ha hb hae hbe).1 m ν (Nat.lt_succ_self (offDegree k ν))

end IsClusterFamily

end Cluster
