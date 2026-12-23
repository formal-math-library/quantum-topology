import Canon.Bridge.Proofs.Cluster.ThetaScattering.Potential
import Canon.Other.Proofs.Lemmas.QuantumGroup.Scattering.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Theta.MutationTransport

/-!
# The incoming part of the wall functions of a scattering series

On the hyperplane of a unit vector the wall function of a scattering series is `1 + X`. Far in the
direction `p*(n)` on the hyperplane of another primitive vector `n` it is trivial up to each
degree: the middle factor there is that of the middle factor at `p*(n)`, whose logarithm in the
degrees of `n` is the incoming one.

## Main statements

* `Cluster.IsScalarCompatible.scatterSeries_single`;
* `Cluster.IsScalarCompatible.exists_coeff_scatterSeries_eq_zero`.
-/

noncomputable section

namespace Cluster

open Matrix Finset
open Canon.QuantumSeed (qUnit seriesPairing seriesExponent seriesMul seriesOne seriesPow
  seriesLog incomingLog IsScatteringSeries IsSupportedIn IsCentralFor leftFactor middleFactor
  rightFactor axisSeries coeff_axisSeries axisSeries_mul axisSeries_eq_one rescale_axisSeries
  wallUnit isFactorizationAt_factors seriesMul_zero_apply exists_seriesMul_eq_one
  seriesLog_seriesMul seriesPow_eq_zero_of_lt one_seriesMul)

/-- A series with the functional equation of the quantum dilogarithm has the wall function
`1 + X`. -/
theorem waveSeries_eq_one_add_X {K : Type*} [CommRing K] (q : Kˣ) {G : PowerSeries K}
    (h0 : PowerSeries.constantCoeff G = 1)
    (hG : PowerSeries.rescale ((q : K) ^ 2) G =
      (1 + PowerSeries.C (q : K) * PowerSeries.X) * G) :
    waveSeries q G = 1 + PowerSeries.X := by
  have h := congrArg (PowerSeries.rescale ((q⁻¹ : Kˣ) : K)) hG
  have hX : PowerSeries.rescale ((q⁻¹ : Kˣ) : K) (PowerSeries.C (q : K) * PowerSeries.X) =
      PowerSeries.X := by
    ext j
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs with hj
    · simp [hj]
    · simp
  rw [map_mul, map_add, map_one, hX, PowerSeries.rescale_rescale, sq, mul_assoc, Units.mul_inv,
    mul_one] at h
  rw [waveSeries, h, mul_assoc,
    PowerSeries.mul_invOfUnit _ 1 (by rw [constantCoeff_rescale', h0, Units.val_one]), mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {Λ : Matrix ι ι ℤ} {d : ℤ} {g : (ex →₀ ℕ) → RatFunc ℚ}

namespace IsScalarCompatible

/-- The wall function on the hyperplane of a unit vector is that of the series on its axis. -/
theorem scatterSeries_single_eq_waveSeries (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) (i : ex)
    {y : ι → ℝ} (hy : intPairing (wallNormal (Finsupp.single i 1)) y = 0) :
    scatterSeries B Λ d g (Finsupp.single i 1) y = waveSeries (qUnit ^ d) (axisSeries i g) := by
  classical
  have h0 : PowerSeries.constantCoeff (axisSeries i g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero, hg]
  ext j
  rw [scatterSeries, PowerSeries.coeff_mk]
  set x := samplePoint ex (j * (Finsupp.single i 1).degree) y
  have hf := isFactorizationAt_factors B Λ x hg
  set a := leftFactor B Λ x g
  set b := middleFactor B Λ x g
  set c := rightFactor B Λ x g
  refine coeff_waveSeries_congr _ (constantCoeff_rayPart _ hf.middle_zero) h0 fun l hl => ?_
  rw [coeff_rayPart, Finsupp.smul_single, smul_eq_mul, mul_one, coeff_axisSeries]
  have hzero : ∀ p : ℕ, p ≤ j → seriesPairing B Λ (Finsupp.single i p) x = 0 := by
    intro p hp
    rw [h.seriesPairing_eq_zero_iff,
      (isSampleTo_samplePoint _ y).zero_iff (by simpa using hp),
      show Finsupp.single i p = p • Finsupp.single i 1 by simp, wallNormal_nsmul,
      intPairing_zsmul_left, hy, mul_zero]
  have hside : ∀ (f : (ex →₀ ℕ) → RatFunc ℚ), f 0 = 1 →
      (∀ p : ex →₀ ℕ, p ≠ 0 → f p ≠ 0 → seriesPairing B Λ p x ≠ 0) →
      ∀ p ≤ l, PowerSeries.coeff p (axisSeries i f) =
        PowerSeries.coeff p (1 : PowerSeries (RatFunc ℚ)) := by
    intro f hf0 hf p hp
    rw [coeff_axisSeries, PowerSeries.coeff_one]
    split_ifs with hp0
    · rw [hp0, Finsupp.single_zero, hf0]
    · by_contra hne
      exact hf _ (by simpa using hp0) hne (hzero p (hp.trans hl))
  have hmul := congrArg (axisSeries i) hf.eq_mul
  rw [axisSeries_mul B Λ i h.2.1, axisSeries_mul B Λ i h.2.1] at hmul
  have ha := hside a hf.left_zero fun p hp hne => (hf.left_neg p hp hne).ne
  have hc := hside c hf.right_zero fun p hp hne => (hf.right_pos p hp hne).ne'
  have e : PowerSeries.coeff l (axisSeries i g) = PowerSeries.coeff l (axisSeries i b) := by
    rw [hmul, PowerSeries.coeff_mul]
    conv_rhs => rw [← mul_one (axisSeries i b), PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rw [hc p.2 (by omega)]
    congr 1
    conv_rhs => rw [← one_mul (axisSeries i b)]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [mem_antidiagonal] at hr
    rw [ha r.1 (by omega)]
  rw [coeff_axisSeries, coeff_axisSeries] at e
  exact e.symm

/-- The wall function on the hyperplane of a unit vector is `1 + X`. -/
theorem scatterSeries_single (h : IsScalarCompatible B Λ d) (hg : IsScatteringSeries B Λ g)
    (i : ex) {y : ι → ℝ} (hy : intPairing (wallNormal (Finsupp.single i 1)) y = 0) :
    scatterSeries B Λ d g (Finsupp.single i 1) y = 1 + PowerSeries.X := by
  classical
  have hd : Canon.QuantumSeed.compatCoeff B Λ i = d := by
    rw [Canon.QuantumSeed.compatCoeff, h.2.2, if_pos rfl]
  have h0 : PowerSeries.constantCoeff (axisSeries i g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_axisSeries, Finsupp.single_zero,
      hg.1]
  have hr := rescale_axisSeries B Λ i h.2.1 (by rw [hd]; exact h.1.ne') hg
  rw [wallUnit, hd] at hr
  rw [h.scatterSeries_single_eq_waveSeries hg.1 i hy, waveSeries_eq_one_add_X _ h0 hr]

omit [DecidableEq ι] in
/-- The exponent of a multiple is negative, zero or positive where that of the vector is. -/
theorem sign_wallHeight_wallExponent_nsmul {c : ℕ} (hc : 0 < c) (ν n : ex →₀ ℕ) :
    SignType.sign (wallHeight ν (wallExponent B (c • n))) =
      SignType.sign (wallHeight ν (wallExponent B n)) := by
  rw [wallExponent_nsmul, wallHeight, smul_dotProduct, nsmul_eq_mul, sign_mul,
    sign_pos (by exact_mod_cast hc : (0 : ℤ) < c), one_mul]
  rfl

/-- Far in the direction `p*(n)` the wall function of a primitive vector `n` is trivial up to each
degree when the middle factors at the multiples of `p*(n)` have no logarithm along `n`. -/
theorem exists_coeff_scatterSeries_eq_zero_of_seriesLog (h : IsScalarCompatible B Λ d)
    (hg : g 0 = 1) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hinc : ∀ c : ℕ, c ≠ 0 →
      seriesLog B Λ (middleFactor B Λ (seriesExponent B (c • n)) g) (c • n) = 0) {y : ι → ℝ}
    (hy : intPairing (wallNormal n) y = 0) {j : ℕ} (hj : j ≠ 0) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
      PowerSeries.coeff j (scatterSeries B Λ d g n
        (y + T • fun i => (wallExponent B n i : ℝ))) = 0 := by
  classical
  have hn0 := ne_zero_of_gcd_eq_one hn
  set N := j * n.degree
  set p := wallExponent B n with hpdef
  set D := (finite_setOf_degree_le (ex := ex) N).toFinset
  refine ⟨∑ ν ∈ D, |intPairing (wallNormal ν) y| + 1, fun T hT hgen => ?_⟩
  set y' := y + T • fun i => (p i : ℝ)
  set x := samplePoint ex N y' with hxdef
  have hx := isSampleTo_samplePoint (ex := ex) N y'
  have hval : ∀ ν : ex →₀ ℕ, intPairing (wallNormal ν) y' =
      intPairing (wallNormal ν) y + T * wallHeight ν p := fun ν => by
    rw [intPairing_add_right, intPairing_smul_right, intPairing_wallNormal_intCast]
  have hbound : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → |intPairing (wallNormal ν) y| + 1 ≤ T :=
    fun ν hν => le_trans (by
      gcongr
      exact Finset.single_le_sum (f := fun μ => |intPairing (wallNormal μ) y|)
        (fun μ _ => abs_nonneg _) ((Set.Finite.mem_toFinset _).2 hν)) hT
  have hneg : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → wallHeight ν p < 0 → wallHeight ν x < 0 := by
    intro ν hν h'
    rw [hx.neg_iff hν, hval]
    have h1 : (wallHeight ν p : ℝ) ≤ -1 := by exact_mod_cast (by omega : wallHeight ν p ≤ -1)
    nlinarith [hbound ν hν, le_abs_self (intPairing (wallNormal ν) y),
      abs_nonneg (intPairing (wallNormal ν) y)]
  have hpos : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → 0 < wallHeight ν p → 0 < wallHeight ν x := by
    intro ν hν h'
    rw [hx.pos_iff hν, hval]
    have h1 : (1 : ℝ) ≤ wallHeight ν p := by exact_mod_cast (by omega : 1 ≤ wallHeight ν p)
    nlinarith [hbound ν hν, neg_abs_le (intPairing (wallNormal ν) y),
      abs_nonneg (intPairing (wallNormal ν) y)]
  set bp := middleFactor B Λ p g
  have hfp := isFactorizationAt_factors B Λ p hg
  have hf := isFactorizationAt_factors B Λ x hfp.middle_zero
  set a₁ := leftFactor B Λ x bp
  set b₁ := middleFactor B Λ x bp
  set c₁ := rightFactor B Λ x bp
  let Qp : AddSubmonoid (ex →₀ ℕ) :=
    { carrier := {ν | seriesPairing B Λ ν p = 0}
      zero_mem' := Canon.QuantumSeed.seriesPairing_zero B Λ p
      add_mem' := fun {a b} ha hb => by
        change seriesPairing B Λ (a + b) p = 0
        rw [Canon.QuantumSeed.seriesPairing_add, ha, hb, add_zero] }
  have hQ : IsSupportedIn Qp bp := fun ν hν => by
    by_contra hne
    rcases eq_or_ne ν 0 with rfl | hν0
    · exact hν Qp.zero_mem
    · exact hν (hfp.middle_eq ν hν0 hne)
  have hcentral : ∀ f : (ex →₀ ℕ) → RatFunc ℚ, IsSupportedIn Qp f →
      ∀ c : ℕ, IsCentralFor B Λ (c • n) f := by
    intro f hf c ν hν
    have h1 : seriesPairing B Λ ν p = 0 := hf.mem hν
    rw [h.seriesPairing_eq_zero_iff] at h1 ⊢
    rw [seriesExponent_eq_wallExponent, wallExponent_nsmul, wallHeight, smul_dotProduct,
      ← wallHeight, h1, smul_zero]
  have hheight : ∀ c : ℕ, (c • n).degree ≤ N → seriesPairing B Λ (c • n) x = 0 := by
    intro c hc
    have hnp : wallHeight n p = 0 := wallExponent_dotProduct_wallNormal h.skew n
    rw [h.seriesPairing_eq_zero_iff, hx.zero_iff hc, wallNormal_nsmul, intPairing_zsmul_left,
      hval, hy, hnp]
    simp
  have hside : ∀ f : (ex →₀ ℕ) → RatFunc ℚ, ∀ s : Set ℤ, (0 : ℤ) ∉ s →
      (∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) →
      (∀ ν : ex →₀ ℕ, ν ≠ 0 → f ν ≠ 0 → seriesPairing B Λ ν x ∈ s) →
      ∀ c : ℕ, c ≠ 0 → (c • n).degree ≤ N → seriesLog B Λ f (c • n) = 0 := by
    intro f s hs0 hsadd hf c hc hdeg
    let Q : AddSubmonoid (ex →₀ ℕ) :=
      { carrier := {ν | ν = 0 ∨ seriesPairing B Λ ν x ∈ s}
        zero_mem' := Or.inl rfl
        add_mem' := fun {a b} ha hb => by
          rcases ha with rfl | ha
          · rwa [zero_add]
          rcases hb with rfl | hb
          · rw [add_zero]; exact Or.inr ha
          refine Or.inr ?_
          rw [Canon.QuantumSeed.seriesPairing_add]
          exact hsadd _ ha _ hb }
    refine IsSupportedIn.seriesLog (B := B) (Λ := Λ) (Q := Q)
      (fun ν hν => by_contra fun hne => hν ((eq_or_ne ν 0).imp id fun h0 => hf ν h0 hne)) _ ?_
    rintro (h0 | h0)
    · exact smul_ne_zero hc hn0 h0
    · rw [hheight c hdeg] at h0
      exact hs0 h0
  have hlog : ∀ c : ℕ, c ≠ 0 → (c • n).degree ≤ N → seriesLog B Λ b₁ (c • n) = 0 := by
    intro c hc hdeg
    have hc0 : 0 < c := Nat.pos_of_ne_zero hc
    have hl := hinc c hc
    have hbp : middleFactor B Λ (seriesExponent B (c • n)) g = bp := funext fun k =>
      (h.factors_congr hg (N := k.degree)
        (fun ν _ => sign_wallHeight_wallExponent_nsmul hc0 ν n) le_rfl).2
    rw [hbp] at hl
    have hdeg0 : Finsupp.degree (c • n) ≠ 0 := fun e =>
      smul_ne_zero hc hn0 ((Finsupp.degree_eq_zero_iff _).1 e)
    obtain ⟨a', -, ha1, ha2⟩ := exists_seriesMul_eq_one B Λ (f := a₁) hf.left_zero
    obtain ⟨b', -, hb1, hb2⟩ := exists_seriesMul_eq_one B Λ (f := b₁) hf.middle_zero
    obtain ⟨c', -, hc1, hc2⟩ := exists_seriesMul_eq_one B Λ (f := c₁) hf.right_zero
    have sa : IsSupportedIn Qp a₁ := (hQ.factorData x).sector _
    have sb : IsSupportedIn Qp b₁ := (hQ.factorData x).sector _
    have sc : IsSupportedIn Qp c₁ := (hQ.factorData x).sector _
    have hab : seriesMul B Λ (seriesMul B Λ b' a') (seriesMul B Λ a₁ b₁) = seriesOne := by
      rw [Canon.QuantumSeed.seriesMul_assoc, ← Canon.QuantumSeed.seriesMul_assoc B Λ a', ha2,
        one_seriesMul, hb2]
    have e1 := seriesLog_seriesMul (deg := Finsupp.degree) h.2.1 hdeg0
      (hcentral _ (sa.mul sb) c) (by simp [seriesMul_zero_apply, a₁, b₁, hf.left_zero,
        hf.middle_zero]) hab (hcentral _ sc c) hf.right_zero hc2 hc1
    have e2 := seriesLog_seriesMul (deg := Finsupp.degree) h.2.1 hdeg0
      (hcentral _ sa c) hf.left_zero ha2 (hcentral _ sb c) hf.middle_zero hb2 hb1
    rw [← hf.eq_mul, e2, hl] at e1
    rw [hside a₁ (Set.Iio 0) (by simp) (fun _ ha _ hb => Set.mem_Iio.2 (add_neg ha hb)) hf.left_neg c hc hdeg,
      hside c₁ (Set.Ioi 0) (by simp) (fun _ ha _ hb => Set.mem_Ioi.2 (add_pos ha hb)) hf.right_pos c hc hdeg,
      zero_add, add_zero] at e1
    exact e1.symm
  have hb : ∀ D : ℕ, ∀ ν : ex →₀ ℕ, ν.degree = D → ν ≠ 0 → ν.degree ≤ N → b₁ ν = 0 := by
    intro D
    induction D using Nat.strong_induction_on with
    | _ D ih =>
      intro ν hD hν0 hνN
      by_contra hne
      obtain ⟨c, rfl⟩ := hgen.exists_eq_nsmul hn ((hx.zero_iff hνN).1
        ((h.seriesPairing_eq_zero_iff _ x).1 (hf.middle_eq ν hν0 hne)))
      have hc : c ≠ 0 := fun e => hν0 (by rw [e, zero_smul])
      have hh0 : (b₁ - seriesOne : (ex →₀ ℕ) → RatFunc ℚ) 0 = 0 := by
        simp [b₁, hf.middle_zero, seriesOne]
      have hlow : ∀ q : ex →₀ ℕ, q.degree < D →
          (b₁ - seriesOne : (ex →₀ ℕ) → RatFunc ℚ) q = 0 := by
        intro q hq
        rcases eq_or_ne q 0 with rfl | hq0
        · exact hh0
        · simp [seriesOne, hq0, ih q.degree hq q rfl hq0 (by omega)]
      have hl := hlog c hc hνN
      rw [seriesLog, Finset.sum_eq_single 1] at hl
      · refine hne ?_
        simpa [seriesPow, one_seriesMul, seriesOne, hn0, hc] using hl
      · intro k hk hk1
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q hq => ?_)
        replace hq : q.1 + q.2 = c • n := by simpa using hq
        rcases eq_or_ne q.1 0 with h1 | h1
        · rw [h1, seriesPow_eq_zero_of_lt hh0 k 0 (by simp; omega), mul_zero, zero_mul]
        · have hd := congrArg Finsupp.degree hq
          rw [map_add] at hd
          have : q.1.degree ≠ 0 := fun e => h1 ((Finsupp.degree_eq_zero_iff q.1).1 e)
          rw [hlow q.2 (by omega), mul_zero]
      · refine fun hk => (hk (Finset.mem_Icc.2 ⟨le_rfl, ?_⟩)).elim
        rw [← Finsupp.degree_eq_sum]
        exact Nat.pos_of_ne_zero fun e => hν0 ((Finsupp.degree_eq_zero_iff _).1 e)
  rw [h.coeff_scatterSeries hg n hx le_rfl, coeff_waveSeries_congr _ (E' := 1)
    (constantCoeff_rayPart n (isFactorizationAt_factors B Λ x hg).middle_zero) (by simp)
    fun i hi => ?_, waveSeries_one, PowerSeries.coeff_one, if_neg hj]
  rw [coeff_rayPart, PowerSeries.coeff_one]
  have hin : (i • n).degree ≤ N := by
    rw [map_nsmul, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi
  split_ifs with hi0
  · rw [hi0, zero_smul, (isFactorizationAt_factors B Λ x hg).middle_zero]
  · rw [(h.factors_refine hg hneg hpos hin).2]
    exact hb _ _ rfl (smul_ne_zero hi0 hn0) hin

/-- Far in the direction `p*(n)` the wall function of a non-unit primitive vector `n` is trivial
up to each degree. -/
theorem exists_coeff_scatterSeries_eq_zero (h : IsScalarCompatible B Λ d)
    (hg : IsScatteringSeries B Λ g) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hunit : ∀ i : ex, n ≠ Finsupp.single i 1) {y : ι → ℝ}
    (hy : intPairing (wallNormal n) y = 0) {j : ℕ} (hj : j ≠ 0) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
      PowerSeries.coeff j (scatterSeries B Λ d g n
        (y + T • fun i => (wallExponent B n i : ℝ))) = 0 := by
  refine h.exists_coeff_scatterSeries_eq_zero_of_seriesLog hg.1 hn (fun c hc => ?_) hy hj
  obtain ⟨α, β, γ, hfac, hl⟩ := hg.2 (c • n) (smul_ne_zero hc (ne_zero_of_gcd_eq_one hn))
  rw [← (hfac.eq_factors B Λ).2.1, hl]
  refine Finset.sum_eq_zero fun i _ => if_neg fun he => ?_
  refine hunit i (eq_of_zsmul_wallNormal (n := Finsupp.single i 1) (n' := n)
    (a := (c : ℤ)) (b := ((c • n) i : ℤ)) ?_ hn (by exact_mod_cast hc) ?_)
  · exact Nat.dvd_one.1 ((Finset.gcd_dvd (Finset.mem_univ i)).trans (by simp))
  · rw [← wallNormal_nsmul, ← wallNormal_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact congrArg _ he

end IsScalarCompatible

end Cluster
