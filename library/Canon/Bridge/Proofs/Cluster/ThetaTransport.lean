import Canon.Lemmas.Cluster.Scattering.LineSumTransport
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Potential

/-!
# The theta series as a sum over broken lines

The theta series of an exponent `m`, transported to the sectors of the points of `ι → ℝ`, depends
only on the signs of the degrees at the points and is trivial at infinity on the line of each of
its exponents. If the wall functions of a scattering diagram are those of the scattering series,
the transported series changes by the bends of the diagram at the hyperplanes, so that its
coefficient at `z ^ (m + p*(ν))` is the sum over broken lines.

## Main results

* `Cluster.IsScalarCompatible.map_lineSum_eq_transportedTheta`;
* `Cluster.IsScalarCompatible.map_lineSum_eq_thetaSeries`;
* `Cluster.IsScalarCompatible.map_quantumTheta_eq_thetaSeries`.
-/

noncomputable section

open Matrix Finset
open Canon.QuantumSeed (qUnit seriesPairing seriesPairing_zero seriesMul seriesOne transported
  leftFactor middleFactor rightFactor isFactorizationAt_factors eq_factors_of_le
  seriesMul_apply_eq_zero seriesMul_zero_apply seriesMul_assoc seriesMul_congr_le seriesMul_one
  one_seriesMul transported_congr_le transported_leftFactor_apply_eq IsScatteringSeries
  IsThetaSeries isThetaSeries_iff thetaStep seriesExponent)

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The covector of a sum of degrees at a point. -/
theorem intPairing_wallNormal_degree_add (n n' : ex →₀ ℕ) (z : ι → ℝ) :
    intPairing (wallNormal (n + n')) z =
      intPairing (wallNormal n) z + intPairing (wallNormal n') z := by
  simp only [intPairing, dotProduct, Function.comp_apply, ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ex
  · have h1 := wallNormal_coe (n + n') ⟨i, hi⟩
    have h2 := wallNormal_coe n ⟨i, hi⟩
    have h3 := wallNormal_coe n' ⟨i, hi⟩
    simp only at h1 h2 h3
    simp [h1, h2, h3]
  · simp [wallNormal_of_notMem _ hi]

variable (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ)

/-- The coefficient at `z ^ (m + p*(ν))` of the series `z ^ m P` transported to the sector of
`z`. -/
def transportedTheta (g P : (ex →₀ ℕ) → RatFunc ℚ) (m : ι → ℤ) (z : ι → ℝ) (ν : ex →₀ ℕ) :
    RatFunc ℚ :=
  MvPowerSeries.coeff ν
    (transportFamily B Λ (leftFactor B Λ (samplePoint ex ν.degree z) g) P m)

variable {B Λ} [DecidableEq ι] {d : ℤ} {g P : (ex →₀ ℕ) → RatFunc ℚ} {m : ι → ℤ}

namespace IsScalarCompatible

/-- A factorisation with the signs of `z` computes the transported series. -/
theorem transportedTheta_eq (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {z : ι → ℝ}
    {ν : ex →₀ ℕ} {a c : (ex →₀ ℕ) → RatFunc ℚ} (ha0 : a 0 = 1) (hc0 : c 0 = 1)
    (ha : ∀ n ≤ ν, n ≠ 0 → a n ≠ 0 → intPairing (wallNormal n) z < 0)
    (hc : ∀ n ≤ ν, n ≠ 0 → c n ≠ 0 → 0 < intPairing (wallNormal n) z)
    (heq : ∀ n ≤ ν, g n = seriesMul B Λ a c n) {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    transportedTheta B Λ g P m z μ =
      MvPowerSeries.coeff μ (transportFamily B Λ a P m) := by
  have hs := isSampleTo_samplePoint (ex := ex) μ.degree z
  have hb0 : (seriesOne : (ex →₀ ℕ) → RatFunc ℚ) 0 = 1 := by simp [seriesOne]
  have hleft := fun n hn => (eq_factors_of_le B Λ (x := samplePoint ex μ.degree z) hg ha0 hb0 hc0
    (fun n hn h0 hne => (h.seriesPairing_neg_iff _ _).2
      ((hs.neg_iff (Finsupp.degree_mono hn)).2 (ha n (hn.trans hμ) h0 hne)))
    (fun n _ h0 hne => absurd (by simp [seriesOne, h0]) hne)
    (fun n hn h0 hne => (h.seriesPairing_pos_iff _ _).2
      ((hs.pos_iff (Finsupp.degree_mono hn)).2 (hc n (hn.trans hμ) h0 hne)))
    (fun n hn => by rw [seriesMul_one]; exact heq n (hn.trans hμ)) n hn).1
  rw [transportedTheta, coeff_transportFamily, coeff_transportFamily,
    ← transported_congr_le B Λ m ha0 (isFactorizationAt_factors B Λ _ hg).left_zero hleft
      (fun _ _ => rfl) μ le_rfl]

/-- The transported series depends only on the signs of the degrees below. -/
theorem transportedTheta_congr (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {z z' : ι → ℝ}
    {ν : ex →₀ ℕ}
    (hzz : ∀ n ≤ ν, n ≠ 0 → 0 < intPairing (wallNormal n) z * intPairing (wallNormal n) z') :
    transportedTheta B Λ g P m z ν = transportedTheta B Λ g P m z' ν := by
  have hs := isSampleTo_samplePoint (ex := ex) ν.degree z'
  have hf := isFactorizationAt_factors B Λ (samplePoint ex ν.degree z') hg
  refine h.transportedTheta_eq hg hf.left_zero
    (c := seriesMul B Λ (middleFactor B Λ (samplePoint ex ν.degree z') g)
      (rightFactor B Λ (samplePoint ex ν.degree z') g))
    (by rw [seriesMul_zero_apply, hf.middle_zero, hf.right_zero, one_mul])
    (fun n hn h0 hne => neg_of_mul_pos_left (hzz n hn h0)
      ((hs.neg_iff (Finsupp.degree_mono hn)).1
        ((h.seriesPairing_neg_iff _ _).1 (hf.left_neg n h0 hne))).le)
    (fun n hn h0 hne => ?_) (fun n _ => by rw [← seriesMul_assoc]; exact congrFun hf.eq_mul n)
    le_rfl
  by_contra hcon
  refine hne (seriesMul_apply_eq_zero B Λ (s := fun i => 0 < intPairing (wallNormal i) z)
    (fun i i' hi hi' => by rw [intPairing_wallNormal_degree_add]; exact add_pos hi hi')
    (fun i hi hi0 hne' => ?_) (fun i hi hi0 hne' => ?_) h0 hcon)
  · exact absurd ((hs.zero_iff (Finsupp.degree_mono (hi.trans hn))).1
      ((h.seriesPairing_eq_zero_iff _ _).1 (hf.middle_eq i hi0 hne')))
      (right_ne_zero_of_mul (hzz i (hi.trans hn) hi0).ne')
  · exact (pos_iff_pos_of_mul_pos (hzz i (hi.trans hn) hi0)).2
      ((hs.pos_iff (Finsupp.degree_mono (hi.trans hn))).1
        ((h.seriesPairing_pos_iff _ _).1 (hf.right_pos i hi0 hne')))

/-- At infinity on the line of its exponent the coefficient of the theta series is trivial. -/
theorem transportedTheta_infinity (h : IsScalarCompatible B Λ d) (hg : IsScatteringSeries B Λ g)
    (hP : IsThetaSeries B Λ m P) {ν : ex →₀ ℕ} {z : ι → ℝ}
    (hz : ∀ n ≤ ν, n ≠ 0 → intPairing (wallNormal n) z ≠ 0 ∧
      0 ≤ (wallHeight n (m + wallExponent B ν) : ℝ) * intPairing (wallNormal n) z) :
    transportedTheta B Λ g P m z ν = if ν = 0 then 1 else 0 := by
  classical
  have hs := isSampleTo_samplePoint (ex := ex) ν.degree z
  have hn0 : ∀ n : ex →₀ ℕ, seriesPairing B Λ n (m + seriesExponent B ν) ≠ 0 → n ≠ 0 :=
    fun n hne h0 => hne (by rw [h0, seriesPairing_zero])
  rw [transportedTheta, coeff_transportFamily,
    transported_leftFactor_apply_eq B Λ m h.2.1 hg.1 P (fun n hn hneg => ?_) fun n hn hpos => ?_]
  · have := (isThetaSeries_iff B Λ m h.2.1 hg P).1 hP ν
    rw [thetaStep] at this
    have hu : transported B Λ m (leftFactor B Λ (m + seriesExponent B ν) g) P ν =
        seriesOne ν := by linear_combination this
    rw [hu]
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [seriesOne]
    · simp [seriesOne, hν]
  · obtain ⟨h1, h2⟩ := hz n hn (hn0 n hneg.ne)
    rw [h.seriesPairing_neg_iff] at hneg ⊢
    exact (hs.neg_iff (Finsupp.degree_mono hn)).2
      (lt_of_le_of_ne (nonpos_of_mul_nonneg_right h2 (Int.cast_lt_zero.2 hneg)) h1)
  · obtain ⟨h1, h2⟩ := hz n hn (hn0 n hpos.ne')
    rw [h.seriesPairing_pos_iff] at hpos ⊢
    exact (hs.pos_iff (Finsupp.degree_mono hn)).2
      (lt_of_le_of_ne (nonneg_of_mul_nonneg_right h2 (Int.cast_pos.2 hpos)) (Ne.symm h1))

variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {q : kˣ} {φ : k →+* RatFunc ℚ}

/-- At a generic point the bending coefficient is the coefficient of the crossing, towards the
side on which the exponent is negative, of the wall function of the scattering series. -/
theorem map_bendCoeff_eq (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ} (hx : IsGenericOn (wallNormal n) x)
    {N : ℕ} {x' : ι → ℤ} (hx' : IsSampleTo (ex := ex) N x' x) {m' : ι → ℤ}
    (hm : wallHeight n m' ≠ 0) {j : ℕ} (hj : j * n.degree ≤ N) :
    φ (𝔇.bendCoeff q x n m' j) = MvPowerSeries.coeff (j • n)
      (wallAutomorphism (qUnit ^ d) n
        (waveSeries (qUnit ^ d) (rayPart n (middleFactor B Λ x' g)))
        (-SignType.sign (wallHeight n m')) m') := by
  have hn0 := ne_zero_of_gcd_eq_one hn
  have hσ : -SignType.sign (wallHeight n m') ≠ SignType.sign (wallHeight n m') := by
    rcases hm.lt_or_gt with h' | h'
    · rw [sign_neg h']; decide
    · rw [sign_pos h']; decide
  have hbend : 𝔇.bendCoeff q x n m' j = MvPowerSeries.coeff (j • n)
      (wallAutomorphism q n (𝔇.wallProductAt (j * n.degree) x)
        (-SignType.sign (wallHeight n m')) m') := by
    rw [ScatteringDiagram.bendCoeff_eq_wallProductAt, wallAutomorphism,
      coeff_monomialAutomorphism_nsmul _ hn0, crossingSeries, if_neg hσ]
  rw [hbend, map_coeff_wallAutomorphism φ q n (𝔇.constantCoeff_wallProductAt _ _), hq]
  refine coeff_wallAutomorphism_congr _ hn0 ?_
    (constantCoeff_waveSeries _ (constantCoeff_rayPart n
      (isFactorizationAt_factors B Λ _ hg).middle_zero)) _ m' fun i hi => ?_
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, 𝔇.constantCoeff_wallProductAt, map_one]
  · rw [map_nsmul, smul_eq_mul] at hi
    rw [PowerSeries.coeff_map, hwall n hn x hx _ i hi]
    exact h.coeff_scatterSeries hg n hx' (hi.trans hj)

open Classical in
/-- If the wall functions of a diagram are those of the scattering series, then at a generic point
of a hyperplane the transported series changes by the bends of the diagram there. -/
theorem transportedTheta_cross (h : IsScalarCompatible B Λ d) (hg : IsScatteringSeries B Λ g)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {ν n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1)
    (hh : wallHeight n (m + wallExponent B ν) ≠ 0) {x z₀ z₁ : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) (hz₀ : IsBehind z₀ x (-(m + wallExponent B ν)) ν)
    (hz₁ : IsBehind z₁ x (m + wallExponent B ν) ν) :
    transportedTheta B Λ g P m z₀ ν = transportedTheta B Λ g P m z₁ ν +
      ∑ p ∈ (bendDegrees ν).filter (fun p => p.1 = n),
        transportedTheta B Λ g P m z₁ (ν - p.2 • p.1) *
          φ (𝔇.bendCoeff q x p.1 (m + wallExponent B (ν - p.2 • p.1)) p.2) := by
  have hB := h.skew
  have hn0 := ne_zero_of_gcd_eq_one hn
  set N := ν.degree
  set x' := samplePoint ex N x
  have hx' : IsSampleTo (ex := ex) N x' x := isSampleTo_samplePoint N x
  set s := wallHeight n (m + wallExponent B ν) with hs
  have hf := isFactorizationAt_factors B Λ x' hg.1
  set a := leftFactor B Λ x' g
  set b := middleFactor B Λ x' g
  set c := rightFactor B Λ x' g
  have ha : ∀ p ≤ ν, p ≠ 0 → a p ≠ 0 → intPairing (wallNormal p) x < 0 := fun p hp h0 hne =>
    (hx'.neg_iff (Finsupp.degree_mono hp)).1
      ((h.seriesPairing_neg_iff _ _).1 (hf.left_neg p h0 hne))
  have hc : ∀ p ≤ ν, p ≠ 0 → c p ≠ 0 → 0 < intPairing (wallNormal p) x := fun p hp h0 hne =>
    (hx'.pos_iff (Finsupp.degree_mono hp)).1
      ((h.seriesPairing_pos_iff _ _).1 (hf.right_pos p h0 hne))
  have hbx : ∀ p ≤ ν, p ≠ 0 → b p ≠ 0 → intPairing (wallNormal p) x = 0 := fun p hp h0 hne =>
    (hx'.zero_iff (Finsupp.degree_mono hp)).1
      ((h.seriesPairing_eq_zero_iff _ _).1 (hf.middle_eq p h0 hne))
  -- the signs near `x`
  have hoff : ∀ (z : ι → ℝ) (r : ι → ℤ), IsBehind z x r ν → ∀ p ≤ ν, p ≠ 0 →
      (intPairing (wallNormal p) x < 0 → intPairing (wallNormal p) z < 0) ∧
      (0 < intPairing (wallNormal p) x → 0 < intPairing (wallNormal p) z) ∧
      (intPairing (wallNormal p) x = 0 →
        0 < (wallHeight n r : ℝ) * intPairing (wallNormal p) z) := by
    intro z r hz p hp h0
    obtain ⟨h1, h2⟩ := hz p hp h0
    refine ⟨fun h' => neg_of_mul_pos_right (h1 h'.ne) h'.le,
      fun h' => (pos_iff_pos_of_mul_pos (h1 h'.ne')).1 h', fun h' => ?_⟩
    have h3 := h2 h'
    obtain ⟨i, rfl⟩ := hx.exists_eq_nsmul hn h'
    rw [wallHeight_nsmul_left, Int.cast_mul, Int.cast_natCast, mul_assoc] at h3
    exact pos_of_mul_pos_right h3 (Nat.cast_nonneg i)
  -- transport to the two sides
  set Xa := transportFamily B Λ a P
  set Xab := crossingComp B (transportFamily B Λ b seriesOne) Xa with hXab
  have hside : ∀ (z : ι → ℝ) (r : ι → ℤ), IsBehind z x r ν → ∀ μ ≤ ν,
      (0 < wallHeight n r →
        transportedTheta B Λ g P m z μ = MvPowerSeries.coeff μ (Xa m)) ∧
      (wallHeight n r < 0 →
        transportedTheta B Λ g P m z μ = MvPowerSeries.coeff μ (Xab m)) := by
    intro z r hz μ hμ
    refine ⟨fun hr => ?_, fun hr => ?_⟩
    · refine h.transportedTheta_eq hg.1 hf.left_zero (c := seriesMul B Λ b c)
        (by rw [seriesMul_zero_apply, hf.middle_zero, hf.right_zero, one_mul])
        (fun p hp h0 hne => (hoff z r hz p hp h0).1 (ha p hp h0 hne))
        (fun p hp h0 hne => ?_) (fun p _ => ?_) hμ
      · by_contra hcon
        refine hne (seriesMul_apply_eq_zero B Λ
          (s := fun i => 0 < intPairing (wallNormal i) z)
          (fun i i' hi hi' => by rw [intPairing_wallNormal_degree_add]; exact add_pos hi hi')
          (fun i hi hi0 hne' => ?_) (fun i hi hi0 hne' => ?_) h0 hcon)
        · exact (pos_iff_pos_of_mul_pos ((hoff z r hz i (hi.trans hp) hi0).2.2
            (hbx i (hi.trans hp) hi0 hne'))).1 (Int.cast_pos.2 hr)
        · exact (hoff z r hz i (hi.trans hp) hi0).2.1 (hc i (hi.trans hp) hi0 hne')
      · rw [congrFun hf.eq_mul p, seriesMul_assoc]
    · rw [hXab, ← h.transportFamily_mul hf.left_zero hf.middle_zero]
      refine h.transportedTheta_eq hg.1 (a := seriesMul B Λ a b)
        (by rw [seriesMul_zero_apply, hf.left_zero, hf.middle_zero, one_mul])
        hf.right_zero (fun p hp h0 hne => ?_)
        (fun p hp h0 hne => (hoff z r hz p hp h0).2.1 (hc p hp h0 hne))
        (fun p _ => congrFun hf.eq_mul p) hμ
      by_contra hcon
      refine hne (seriesMul_apply_eq_zero B Λ
        (s := fun i => intPairing (wallNormal i) z < 0)
        (fun i i' hi hi' => by rw [intPairing_wallNormal_degree_add]; exact add_neg hi hi')
        (fun i hi hi0 hne' => ?_) (fun i hi hi0 hne' => ?_) h0 hcon)
      · exact (hoff z r hz i (hi.trans hp) hi0).1 (ha i (hi.trans hp) hi0 hne')
      · exact neg_of_mul_pos_right
          ((hoff z r hz i (hi.trans hp) hi0).2.2 (hbx i (hi.trans hp) hi0 hne'))
          (Int.cast_nonpos.2 hr.le)
  -- the crossing
  set F := waveSeries (qUnit ^ d) (rayPart n b)
  have hF : PowerSeries.constantCoeff F = 1 :=
    constantCoeff_waveSeries _ (constantCoeff_rayPart n hf.middle_zero)
  have hsupp : ∀ p : ex →₀ ℕ, p.degree ≤ N → b p ≠ 0 → ∃ i : ℕ, p = i • n := fun p hp hne =>
    h.exists_eq_nsmul_of_middleFactor_ne_zero hg.1 hx'
      (fun p _ h0 => hx.exists_eq_nsmul hn h0) hp hne
  have hXb : AgreeTo N Xab (crossingComp B (wallAutomorphism (qUnit ^ d) n F (-1)) Xa) := by
    refine AgreeTo.crossingComp ?_ (AgreeTo.refl N _)
    rw [← h.transportFamily_raySeries hn0 (constantCoeff_rayPart n hf.middle_zero)]
    exact agreeTo_transportFamily B Λ hf.middle_zero
      (by rw [raySeries_zero hn0, constantCoeff_rayPart n hf.middle_zero])
      (fun p hp => (raySeries_rayPart hn0 hsupp hp).symm) fun _ _ => rfl
  have hXa : AgreeTo N Xa (crossingComp B (wallAutomorphism (qUnit ^ d) n F 1) Xab) := by
    refine AgreeTo.trans ?_ (AgreeTo.crossingComp (AgreeTo.refl N _) hXb).symm
    have hinv : crossingComp B (wallAutomorphism (qUnit ^ d) n F 1)
        (wallAutomorphism (qUnit ^ d) n F (-1)) = fun _ : ι → ℤ => 1 := by
      simpa using crossingComp_wallAutomorphism_neg hB (qUnit ^ d) hn0 hF (σ := -1) (by decide)
    rw [crossingComp_assoc, hinv, crossingComp_one_left]
    exact AgreeTo.refl N _
  have hdeg : ∀ μ ≤ ν, μ.degree ≤ N := fun μ hμ => Finsupp.degree_mono hμ
  have hneg0 : wallHeight n (-(m + wallExponent B ν)) = -s := neg_dotProduct _ _
  have hkey : ∀ μ ≤ ν, transportedTheta B Λ g P m z₀ μ =
      ∑ p ∈ antidiagonal μ, transportedTheta B Λ g P m z₁ p.1 *
        MvPowerSeries.coeff p.2 (wallAutomorphism (qUnit ^ d) n F (-SignType.sign s)
          (m + wallExponent B p.1)) := by
    intro μ hμ
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · rw [(hside z₀ _ hz₀ μ hμ).1 (by rw [hneg0]; omega), hXa m μ (hdeg μ hμ),
        coeff_crossingComp, show (-SignType.sign s) = 1 by rw [hs, sign_neg hlt]; rfl]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hside z₁ _ hz₁ p.1 (le_self_add.trans ((mem_antidiagonal.1 hp).le.trans hμ))).2 hlt]
    · rw [(hside z₀ _ hz₀ μ hμ).2 (by rw [hneg0]; omega), hXb m μ (hdeg μ hμ),
        coeff_crossingComp, show (-SignType.sign s) = -1 by rw [hs, sign_pos hgt]]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hside z₁ _ hz₁ p.1 (le_self_add.trans ((mem_antidiagonal.1 hp).le.trans hμ))).1 hgt]
  rw [hkey ν le_rfl,
    ← Finset.sum_erase_add _ _ (a := (ν, 0)) (mem_antidiagonal.2 (add_zero ν)),
    coeff_wallAutomorphism_zero _ hn0 hF, mul_one, add_comm]
  congr 1
  symm
  have hheight : ∀ p ∈ (bendDegrees ν).filter (fun p => p.1 = n),
      wallHeight n (m + wallExponent B (ν - p.2 • p.1)) = s := by
    intro p hp
    obtain ⟨hp, hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, hle⟩ := mem_bendDegrees.1 hp
    rw [hp1] at hle ⊢
    rw [hs]
    conv_rhs => rw [← tsub_add_cancel_of_le hle, wallExponent_add, ← add_assoc,
      wallHeight_add_nsmul hB]
  refine Finset.sum_bij_ne_zero (fun p _ _ => (ν - p.2 • p.1, p.2 • p.1))
    (fun p hp _ => ?_) (fun p hp _ p' hp' _ he => ?_) (fun r hr hne => ?_) fun p hp _ => ?_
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
  · obtain ⟨hne0, hr⟩ := Finset.mem_erase.1 hr
    have hr' := mem_antidiagonal.1 hr
    obtain ⟨j, hj⟩ : ∃ j : ℕ, r.2 = j • n := by
      by_contra hc
      push Not at hc
      exact right_ne_zero_of_mul hne (coeff_monomialAutomorphism_eq_zero _ n _ _ hc)
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 => hne0 (by
      rw [h0, zero_smul] at hj
      rw [hj, add_zero] at hr'
      exact Prod.ext hr' hj)
    have hle : j • n ≤ ν := by rw [← hj, ← hr']; exact le_add_self
    have hr1 : ν - j • n = r.1 := by rw [← hj, ← hr', add_tsub_cancel_right]
    have hmem : (n, j) ∈ (bendDegrees ν).filter (fun p => p.1 = n) :=
      Finset.mem_filter.2 ⟨mem_bendDegrees.2 ⟨hj0, hn, hle⟩, rfl⟩
    refine ⟨(n, j), hmem, ?_, Prod.ext hr1 hj.symm⟩
    have hheight' := hheight _ hmem
    simp only at hheight' ⊢
    rw [map_bendCoeff_eq h hg.1 hq hwall hn hx hx' (by rw [hheight']; exact hh)
      (j := j) (by simpa using hdeg _ hle), hheight', hr1, ← hj]
    exact hne
  · obtain ⟨hp', hp1⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, hle⟩ := mem_bendDegrees.1 hp'
    have hheight' := hheight _ hp
    rw [hp1] at hle hheight' ⊢
    rw [map_bendCoeff_eq h hg.1 hq hwall hn hx hx' (by rw [hheight']; exact hh)
      (by simpa using hdeg _ hle), hheight']

/-- If the wall functions of a diagram are those of the scattering series, then the sum over
broken lines that arrive at a point is the transported coefficient of the theta series just
behind the point. -/
theorem map_lineSum_eq_transportedTheta (h : IsScalarCompatible B Λ d)
    (hg : IsScatteringSeries B Λ g) (hP : IsThetaSeries B Λ m P)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {ν : ex →₀ ℕ} {y z : ι → ℝ} (hy : IsArrivalPoint y (m + wallExponent B ν))
    (hz : IsBehind z y (m + wallExponent B ν) ν) :
    φ (𝔇.lineSum q m y ν) = transportedTheta B Λ g P m z ν :=
  ScatteringDiagram.map_lineSum_eq h.skew φ (transportedTheta B Λ g P m)
    (fun _ _ _ hzz => h.transportedTheta_congr hg.1 hzz)
    (fun _ _ hz => h.transportedTheta_infinity hg hP hz)
    (fun _ _ hn _ hh _ _ _ hx hz₀ hz₁ =>
      h.transportedTheta_cross hg hq hwall hn hh hx hz₀ hz₁) ν y z hy hz

/-- If the wall functions of a diagram are those of the scattering series, then the sum over
broken lines that end at a point of the positive chamber is the coefficient of the theta
series. -/
theorem map_lineSum_eq_thetaSeries (h : IsScalarCompatible B Λ d)
    (hg : IsScatteringSeries B Λ g) (hP : IsThetaSeries B Λ m P)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ j ∈ ex, 0 < Q j) (ν : ex →₀ ℕ) :
    φ (𝔇.lineSum q m Q ν) =
      ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * P ν := by
  have hone : (seriesOne : (ex →₀ ℕ) → RatFunc ℚ) 0 = 1 := by simp [seriesOne]
  rw [h.map_lineSum_eq_transportedTheta hg hP hq hwall (hQ.isArrivalPoint _) (hQ.isBehind_self _ _)]
  have hposQ : ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) Q := by
    intro p _ hp0
    refine lt_of_le_of_ne ?_ fun h => wallNormal_ne_zero hp0 (hQ.eq_zero h.symm)
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : i ∈ ex
    · have := wallNormal_coe p ⟨i, hi⟩
      simp only at this
      simp only [Function.comp_apply, this, Int.cast_natCast]
      exact mul_nonneg (Nat.cast_nonneg _) (hQpos i hi).le
    · simp [wallNormal_of_notMem p hi]
  rw [h.transportedTheta_eq hg.1 hone hg.1
    (fun p _ h0 hne => absurd (by simp [seriesOne, h0]) hne)
    (fun p hp h0 _ => hposQ p hp h0) (fun p _ => by rw [one_seriesMul]) le_rfl,
    coeff_transportFamily, transported_seriesOne]

/-- If the wall functions of a diagram are those of the scattering series, then the quantum theta
function at a point of the positive chamber has the coefficients of the theta series. -/
theorem map_quantumTheta_eq_thetaSeries (h : IsScalarCompatible B Λ d)
    (hg : IsScatteringSeries B Λ g) (hP : IsThetaSeries B Λ m P)
    (hq : Units.map φ.toMonoidHom q = qUnit ^ d)
    (hwall : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ,
      IsGenericOn (wallNormal n) y → ∀ N j : ℕ, j * n.degree ≤ N →
        φ (PowerSeries.coeff j (𝔇.wallProductAt N y)) =
          PowerSeries.coeff j (scatterSeries B Λ d g n y))
    (hm : m ≠ 0) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (hQpos : ∀ j ∈ ex, 0 < Q j)
    (ν : ex →₀ ℕ) :
    φ (𝔇.quantumTheta q Q m (m + wallExponent B ν)) =
      ((qUnit ^ seriesPairing B Λ ν m : (RatFunc ℚ)ˣ) : RatFunc ℚ) * P ν := by
  rw [ScatteringDiagram.quantumTheta_eq_lineSum h.wallExponent_injective hQ hm]
  exact h.map_lineSum_eq_thetaSeries hg hP hq hwall hQ hQpos ν

end IsScalarCompatible

end Cluster
