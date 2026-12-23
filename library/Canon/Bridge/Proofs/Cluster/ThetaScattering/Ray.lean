import Canon.Bridge.Proofs.Cluster.ThetaScattering.Transport
import Canon.Lemmas.Cluster.Scattering.WallAutomorphism
import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankOne

/-!
# Series on a ray and their wall functions

A series `E` supported on the multiples of a normal `n` conjugates the monomials as the wall with
normal `n` and wall function `E (q X) / E (q⁻¹ X)` does, crossed towards its negative side.

## Main definitions

* `Cluster.raySeries`, `Cluster.rayPart`;
* `Cluster.waveSeries`: the wall function of a series.

## Main statements

* `Cluster.IsScalarCompatible.transportFamily_raySeries`;
* `Cluster.coeff_eq_zero_of_coeff_waveSeries`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Canon.QuantumSeed (qUnit seriesPairing seriesExponent seriesMul seriesOne seriesTwist
  transported eq_transported one_seriesMul seriesMul_zero_apply qUnit_zpow_ne_one
  seriesPairing_self)

/-! ### Wall functions -/

section Wave

variable {K : Type*} [CommRing K]

/-- The wall function `E (q X) / E (q⁻¹ X)` of a series. -/
def waveSeries (q : Kˣ) (E : PowerSeries K) : PowerSeries K :=
  PowerSeries.rescale (q : K) E *
    PowerSeries.invOfUnit (PowerSeries.rescale ((q⁻¹ : Kˣ) : K) E) 1

/-- A rescaling keeps the constant term. -/
theorem constantCoeff_rescale' (c : K) (E : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.rescale c E) = PowerSeries.constantCoeff E := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The wall function of a series has constant term one. -/
theorem constantCoeff_waveSeries (q : Kˣ) {E : PowerSeries K}
    (hE : PowerSeries.constantCoeff E = 1) : PowerSeries.constantCoeff (waveSeries q E) = 1 := by
  simp [waveSeries, constantCoeff_rescale', hE, PowerSeries.constantCoeff_invOfUnit]

/-- The defining equation of the wall function. -/
theorem waveSeries_mul (q : Kˣ) {E : PowerSeries K} (hE : PowerSeries.constantCoeff E = 1) :
    waveSeries q E * PowerSeries.rescale ((q⁻¹ : Kˣ) : K) E = PowerSeries.rescale (q : K) E := by
  rw [waveSeries, mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by rw [constantCoeff_rescale', hE, Units.val_one]), mul_one]

/-- The coefficients of the wall function depend only on those of the series up to them. -/
theorem coeff_waveSeries_congr (q : Kˣ) {E E' : PowerSeries K}
    (hE : PowerSeries.constantCoeff E = 1) (hE' : PowerSeries.constantCoeff E' = 1) {J : ℕ}
    (h : ∀ j ≤ J, PowerSeries.coeff j E = PowerSeries.coeff j E') :
    PowerSeries.coeff J (waveSeries q E) = PowerSeries.coeff J (waveSeries q E') := by
  set R : PowerSeries K := PowerSeries.rescale ((q⁻¹ : Kˣ) : K) E with hR
  set R' : PowerSeries K := PowerSeries.rescale ((q⁻¹ : Kˣ) : K) E' with hR'
  have hd : ∀ c : K, PowerSeries.X ^ (J + 1) ∣
      PowerSeries.rescale c E - PowerSeries.rescale c E' := fun c =>
    PowerSeries.X_pow_dvd_iff.2 fun j hj => by
      rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        h j (Nat.lt_succ_iff.1 hj), sub_self]
  have hRu : R * PowerSeries.invOfUnit R 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hR, constantCoeff_rescale', hE, Units.val_one])
  have hRu' : R' * PowerSeries.invOfUnit R' 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [hR', constantCoeff_rescale', hE', Units.val_one])
  have heq : waveSeries q E - waveSeries q E' =
      (PowerSeries.rescale (q : K) E - PowerSeries.rescale (q : K) E') * PowerSeries.invOfUnit R 1 +
        (-PowerSeries.rescale (q : K) E' * PowerSeries.invOfUnit R 1 *
          PowerSeries.invOfUnit R' 1) * (R - R') := by
    rw [waveSeries, waveSeries, ← hR, ← hR']
    linear_combination (PowerSeries.rescale (q : K) E' * PowerSeries.invOfUnit R' 1) * hRu -
      (PowerSeries.rescale (q : K) E' * PowerSeries.invOfUnit R 1) * hRu'
  have hdvd : PowerSeries.X ^ (J + 1) ∣ waveSeries q E - waveSeries q E' := by
    rw [heq]
    exact dvd_add (Dvd.dvd.mul_right (hd _) _) (Dvd.dvd.mul_left (hd _) _)
  have := PowerSeries.X_pow_dvd_iff.1 hdvd J (Nat.lt_succ_self J)
  rwa [map_sub, sub_eq_zero] at this

/-- The wall function of `1` is `1`. -/
theorem waveSeries_one (q : Kˣ) : waveSeries q (1 : PowerSeries K) = 1 := by
  have h := waveSeries_mul q (E := (1 : PowerSeries K)) (by simp)
  simpa using h

/-- Two successive units multiply their exponents. -/
private theorem zpow_mul_zpow_coe (q : Kˣ) (a b c : ℤ) (h : a + b = c) :
    ((q ^ a : Kˣ) : K) * ((q ^ b : Kˣ) : K) = ((q ^ c : Kˣ) : K) := by
  rw [← Units.val_mul, ← zpow_add, h]

/-- Towards the negative side the wall function of `E` multiplies a monomial of height `s` by
`E (X) / E (q ^ (-2 s) X)`. -/
theorem rescale_mul_crossingSeries_waveSeries (q : Kˣ) {E : PowerSeries K}
    (hE : PowerSeries.constantCoeff E = 1) (s : ℤ) :
    PowerSeries.rescale ((q ^ (-2 * s) : Kˣ) : K) E *
      crossingSeries q (waveSeries q E) s (-1) = E := by
  have hf := waveSeries_mul q hE
  have hstep : ∀ e a b : ℤ, e + -1 = a → e + 1 = b →
      PowerSeries.rescale ((q ^ e : Kˣ) : K) (waveSeries q E) *
        PowerSeries.rescale ((q ^ a : Kˣ) : K) E = PowerSeries.rescale ((q ^ b : Kˣ) : K) E := by
    intro e a b ha hb
    have h := congrArg (PowerSeries.rescale ((q ^ e : Kˣ) : K)) hf
    rw [map_mul, PowerSeries.rescale_rescale, PowerSeries.rescale_rescale] at h
    rw [← zpow_mul_zpow_coe q (-1) e a (by omega), ← zpow_mul_zpow_coe q 1 e b (by omega),
      zpow_neg_one, zpow_one]
    exact h
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    rw [crossingSeries, if_neg (by
      rcases n with _ | n
      · simp
      · rw [sign_pos (by positivity)]
        decide), wallFactor, Int.natAbs_natCast]
    suffices h : ∀ k ≤ n, PowerSeries.rescale ((q ^ (-2 * (k : ℤ)) : Kˣ) : K) E *
        (∏ j ∈ Finset.range k, PowerSeries.rescale
          ((q ^ (-(SignType.sign (n : ℤ) : ℤ) * (2 * (j : ℤ) + 1)) : Kˣ) : K) (waveSeries q E)) =
          E from h n le_rfl
    intro k hk
    induction k with
    | zero => simp [PowerSeries.rescale_one]
    | succ k ih =>
      have hsign : SignType.sign (n : ℤ) = 1 := sign_pos (by omega)
      rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range k, _), ← mul_assoc,
        mul_comm (PowerSeries.rescale _ E), hsign,
        hstep _ (-2 * ((k + 1 : ℕ) : ℤ)) (-2 * (k : ℤ)) (by simp; ring) (by simp), ← hsign]
      exact ih (by omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -(n : ℤ) := ⟨s.natAbs, by omega⟩
    have hsign : SignType.sign (-(n : ℤ)) = -1 := sign_neg hs
    rw [crossingSeries, if_pos hsign.symm]
    suffices h : ∀ k ≤ n, PowerSeries.rescale ((q ^ (2 * (k : ℤ)) : Kˣ) : K) E =
        (∏ j ∈ Finset.range k, PowerSeries.rescale
          ((q ^ (-(SignType.sign (-(n : ℤ)) : ℤ) * (2 * (j : ℤ) + 1)) : Kˣ) : K)
            (waveSeries q E)) * E by
      rw [show -2 * -(n : ℤ) = 2 * (n : ℤ) by ring, h n le_rfl, mul_right_comm, wallFactor,
        Int.natAbs_neg, Int.natAbs_natCast,
        PowerSeries.mul_invOfUnit _ 1 ?_, one_mul]
      have := constantCoeff_wallFactor q (constantCoeff_waveSeries q hE) (-(n : ℤ))
      rw [wallFactor, Int.natAbs_neg, Int.natAbs_natCast] at this
      rw [this, Units.val_one]
    intro k hk
    induction k with
    | zero => simp [PowerSeries.rescale_one]
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range k, _), mul_assoc, ← ih (by omega),
        hsign, hstep _ (2 * (k : ℤ)) (2 * ((k + 1 : ℕ) : ℤ)) (by simp) (by simp; ring)]

end Wave

/-- Over `ℚ(v)` a series is trivial up to a degree when its wall function is. -/
theorem coeff_eq_zero_of_coeff_waveSeries {d : ℤ} (hd : d ≠ 0) {E : PowerSeries (RatFunc ℚ)}
    (hE : PowerSeries.constantCoeff E = 1) {J : ℕ}
    (h : ∀ j, j ≠ 0 → j ≤ J → PowerSeries.coeff j (waveSeries (qUnit ^ d) E) = 0) :
    ∀ j, j ≠ 0 → j ≤ J → PowerSeries.coeff j E = 0 := by
  intro j hj0 hjJ
  set q : (RatFunc ℚ)ˣ := qUnit ^ d
  have hdvd : PowerSeries.X ^ (J + 1) ∣ waveSeries q E - 1 :=
    PowerSeries.X_pow_dvd_iff.2 fun i hi => by
      rw [map_sub, PowerSeries.coeff_one]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [constantCoeff_waveSeries q hE]
      · rw [h i hi0 (by omega), if_neg hi0, sub_zero]
  have hdvd2 : PowerSeries.X ^ (J + 1) ∣ PowerSeries.rescale (q : RatFunc ℚ) E -
      PowerSeries.rescale ((q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) E := by
    rw [← waveSeries_mul q hE, ← sub_one_mul]
    exact Dvd.dvd.mul_right hdvd _
  have h2 := PowerSeries.X_pow_dvd_iff.1 hdvd2 j (Nat.lt_succ_iff.2 hjJ)
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ← sub_mul] at h2
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
  rw [sub_eq_zero, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, inv_pow,
    eq_inv_iff_mul_eq_one, ← pow_add, ← zpow_natCast, ← zpow_mul] at h3
  exact qUnit_zpow_ne_one (mul_ne_zero hd (by omega)) h3

/-! ### Series on a ray -/

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The series with the coefficients of `F` at the multiples of `n`. -/
def raySeries (n : ex →₀ ℕ) (F : PowerSeries (RatFunc ℚ)) (ν : ex →₀ ℕ) : RatFunc ℚ :=
  open Classical in
  ∑ j ∈ Finset.range (ν.degree + 1), if ν = j • n then PowerSeries.coeff j F else 0

/-- The coefficients of a series at the multiples of `n`. -/
def rayPart (n : ex →₀ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) : PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun j => f (j • n)

omit [Fintype ι] in
/-- The coefficients of the part of a series on a ray. -/
theorem coeff_rayPart (n : ex →₀ ℕ) (f : (ex →₀ ℕ) → RatFunc ℚ) (j : ℕ) :
    PowerSeries.coeff j (rayPart n f) = f (j • n) :=
  PowerSeries.coeff_mk _ _

omit [Fintype ι] in
/-- The part on a ray of a series with constant term one has constant term one. -/
theorem constantCoeff_rayPart (n : ex →₀ ℕ) {f : (ex →₀ ℕ) → RatFunc ℚ} (hf : f 0 = 1) :
    PowerSeries.constantCoeff (rayPart n f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rayPart, zero_smul, hf]

omit [Fintype ι] in
/-- The value of a ray series at a multiple. -/
theorem raySeries_nsmul {n : ex →₀ ℕ} (hn : n ≠ 0) (F : PowerSeries (RatFunc ℚ)) (j : ℕ) :
    raySeries n F (j • n) = PowerSeries.coeff j F := by
  classical
  rw [raySeries, Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · exact fun i _ hij => if_neg fun h => hij (nsmul_injective_of_ne_zero hn h).symm
  · refine fun h => (h ?_).elim
    rw [Finset.mem_range, map_nsmul, smul_eq_mul, Nat.lt_succ_iff]
    exact Nat.le_mul_of_pos_right j
      (Nat.pos_of_ne_zero fun h0 => hn ((Finsupp.degree_eq_zero_iff n).1 h0))

omit [Fintype ι] in
/-- A ray series lives on its ray. -/
theorem raySeries_eq_zero {n : ex →₀ ℕ} (F : PowerSeries (RatFunc ℚ)) {ν : ex →₀ ℕ}
    (h : ∀ j : ℕ, ν ≠ j • n) : raySeries n F ν = 0 := by
  classical
  exact Finset.sum_eq_zero fun j _ => if_neg (h j)

omit [Fintype ι] in
/-- The constant term of a ray series. -/
theorem raySeries_zero {n : ex →₀ ℕ} (hn : n ≠ 0) (F : PowerSeries (RatFunc ℚ)) :
    raySeries n F 0 = PowerSeries.constantCoeff F := by
  have h := raySeries_nsmul hn F 0
  rwa [zero_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h

omit [Fintype ι] in
/-- A series that lives on a ray up to a degree is the ray series of its part there. -/
theorem raySeries_rayPart {n : ex →₀ ℕ} (hn : n ≠ 0) {f : (ex →₀ ℕ) → RatFunc ℚ} {N : ℕ}
    (hf : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → f ν ≠ 0 → ∃ j : ℕ, ν = j • n) {ν : ex →₀ ℕ}
    (hν : ν.degree ≤ N) : raySeries n (rayPart n f) ν = f ν := by
  by_cases h : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := h
    rw [raySeries_nsmul hn, coeff_rayPart]
  · push Not at h
    rw [raySeries_eq_zero _ h]
    by_contra hne
    obtain ⟨j, hj⟩ := hf ν hν (Ne.symm hne)
    exact h j hj

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {d : ℤ}

omit [Fintype ι] [DecidableEq ι] in
/-- The exponent of the other part of the library is that of the walls. -/
theorem seriesExponent_eq_wallExponent (n : ex →₀ ℕ) : seriesExponent B n = wallExponent B n :=
  rfl

/-- Ray series of one ray multiply as power series. -/
theorem IsScalarCompatible.seriesMul_raySeries (h : IsScalarCompatible B Λ d) {n : ex →₀ ℕ}
    (hn : n ≠ 0) (F G : PowerSeries (RatFunc ℚ)) :
    seriesMul B Λ (raySeries n F) (raySeries n G) = raySeries n (F * G) := by
  classical
  funext ν
  have hsplit : ∀ p : (ex →₀ ℕ) × (ex →₀ ℕ), raySeries n F p.1 * raySeries n G p.2 ≠ 0 →
      ∃ a b : ℕ, p = (a • n, b • n) := by
    intro p hp
    obtain ⟨a, ha⟩ : ∃ a : ℕ, p.1 = a • n := by
      by_contra! hc
      exact left_ne_zero_of_mul hp (raySeries_eq_zero F hc)
    obtain ⟨b, hb⟩ : ∃ b : ℕ, p.2 = b • n := by
      by_contra! hc
      exact right_ne_zero_of_mul hp (raySeries_eq_zero G hc)
    exact ⟨a, b, Prod.ext ha hb⟩
  rw [seriesMul]
  refine (Finset.sum_congr (s₂ := antidiagonal ν) (by ext; simp [mem_antidiagonal])
    fun _ _ => rfl).trans ?_
  by_cases hν : ∃ c : ℕ, ν = c • n
  · obtain ⟨c, rfl⟩ := hν
    have hinj := nsmul_injective_of_ne_zero hn
    rw [← Finset.sum_subset (s₁ := (antidiagonal c).image fun p => (p.1 • n, p.2 • n)),
      Finset.sum_image fun x _ y _ h' => Prod.ext (hinj (congrArg Prod.fst h'))
        (hinj (congrArg Prod.snd h'))]
    · rw [raySeries_nsmul hn, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hz : seriesPairing B Λ (p.2 • n) (seriesExponent B (p.1 • n)) = 0 := by
        rw [h.seriesPairing_eq, seriesExponent_eq_wallExponent, wallExponent_nsmul, wallHeight,
          smul_dotProduct, wallNormal_nsmul, dotProduct_smul,
          wallExponent_dotProduct_wallNormal h.skew, smul_zero, smul_zero, mul_zero]
      rw [hz, zpow_zero, Units.val_one, one_mul, raySeries_nsmul hn, raySeries_nsmul hn]
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      rw [mem_antidiagonal] at hr ⊢
      rw [← add_smul, hr]
    · intro p hp hnot
      by_contra hne
      rw [mul_assoc] at hne
      obtain ⟨a, b, rfl⟩ := hsplit p (right_ne_zero_of_mul hne)
      rw [mem_antidiagonal, ← add_smul] at hp
      exact hnot (Finset.mem_image.2 ⟨(a, b), mem_antidiagonal.2 (hinj hp), rfl⟩)
  · push Not at hν
    rw [raySeries_eq_zero _ hν]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_contra hne
    rw [mul_assoc] at hne
    obtain ⟨a, b, rfl⟩ := hsplit p (right_ne_zero_of_mul hne)
    rw [mem_antidiagonal, ← add_smul] at hp
    exact hν (a + b) hp.symm

/-- A twist of a ray series. -/
theorem IsScalarCompatible.seriesTwist_raySeries (h : IsScalarCompatible B Λ d) {n : ex →₀ ℕ}
    (hn : n ≠ 0) (F : PowerSeries (RatFunc ℚ)) (m : ι → ℤ) :
    seriesTwist B Λ m (raySeries n F) = raySeries n
      (PowerSeries.rescale (((qUnit ^ d) ^ (-2 * wallHeight n m) : (RatFunc ℚ)ˣ) : RatFunc ℚ) F) := by
  funext ν
  by_cases hν : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν
    rw [seriesTwist, raySeries_nsmul hn, raySeries_nsmul hn, PowerSeries.coeff_rescale,
      h.seriesPairing_eq, wallHeight, wallNormal_nsmul, dotProduct_smul, smul_eq_mul,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 3
    rw [wallHeight]
    ring
  · push Not at hν
    rw [seriesTwist, raySeries_eq_zero _ hν, raySeries_eq_zero _ hν, mul_zero]

/-- Conjugation by a ray series is the crossing of its wall function towards the negative
side. -/
theorem IsScalarCompatible.transportFamily_raySeries (h : IsScalarCompatible B Λ d)
    {n : ex →₀ ℕ} (hn : n ≠ 0) {E : PowerSeries (RatFunc ℚ)}
    (hE : PowerSeries.constantCoeff E = 1) :
    transportFamily B Λ (raySeries n E) seriesOne =
      wallAutomorphism (qUnit ^ d) n (waveSeries (qUnit ^ d) E) (-1) := by
  funext m
  ext ν
  set s := wallHeight n m
  have hu : transported B Λ m (raySeries n E) seriesOne =
      raySeries n (crossingSeries (qUnit ^ d) (waveSeries (qUnit ^ d) E) s (-1)) := by
    refine (eq_transported B Λ m (by rw [raySeries_zero hn, hE]) ?_).symm
    rw [h.seriesTwist_raySeries hn, h.seriesMul_raySeries hn,
      rescale_mul_crossingSeries_waveSeries _ hE, one_seriesMul]
  rw [coeff_transportFamily, hu]
  by_cases hν : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν
    rw [raySeries_nsmul hn, wallAutomorphism, coeff_monomialAutomorphism_nsmul _ hn,
      h.seriesPairing_eq, wallHeight, wallNormal_nsmul, dotProduct_smul, smul_eq_mul, zpow_mul]
    rfl
  · push Not at hν
    rw [raySeries_eq_zero _ hν, mul_zero, wallAutomorphism,
      coeff_monomialAutomorphism_eq_zero _ n _ m hν]

end Cluster
