import Canon.Bridge.Proofs.Cluster.ThetaScattering.Ray
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily

/-!
# The potential of a scattering series

The factors of a series at real points give a potential, the transport by the left factor. It is
constant where no degree changes its sign, and at a point with one vanishing primitive degree `n`
it jumps by the crossing of the wall function of the middle factor there. So along a generic path
the composite of these crossings carries the potential at the start to that at the end.

## Main definitions

* `Cluster.scatterSeries`: the wall function of a series at a point of a hyperplane.
* `Cluster.potential`: the transport by the left factor at a point.

## Main statements

* `Cluster.IsScalarCompatible.agreeTo_potential_path`.
-/

noncomputable section

namespace Cluster

open Matrix Finset Filter Topology
open Canon.QuantumSeed (qUnit seriesPairing seriesMul seriesOne leftFactor middleFactor
  rightFactor isFactorizationAt_factors seriesMul_congr seriesMul_zero_apply seriesMul_one)

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- An integer point with the signs of `y` on the degrees up to `N`. -/
def samplePoint (ex : Finset ι) (N : ℕ) (y : ι → ℝ) : ι → ℤ :=
  Classical.choose (exists_isSampleTo (ex := ex) N y)

/-- The sample has the signs of the point. -/
theorem isSampleTo_samplePoint (N : ℕ) (y : ι → ℝ) :
    IsSampleTo (ex := ex) N (samplePoint ex N y) y :=
  Classical.choose_spec (exists_isSampleTo (ex := ex) N y)

/-- A sample is negative where the point is. -/
theorem IsSampleTo.neg_iff {N : ℕ} {x : ι → ℤ} {y : ι → ℝ} (hx : IsSampleTo (ex := ex) N x y)
    {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    wallHeight ν x < 0 ↔ intPairing (wallNormal ν) y < 0 := by
  rw [← sign_eq_neg_one_iff, hx ν hν, sign_eq_neg_one_iff]

/-- A sample is positive where the point is. -/
theorem IsSampleTo.pos_iff {N : ℕ} {x : ι → ℤ} {y : ι → ℝ} (hx : IsSampleTo (ex := ex) N x y)
    {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    0 < wallHeight ν x ↔ 0 < intPairing (wallNormal ν) y := by
  rw [← sign_eq_one_iff, hx ν hν, sign_eq_one_iff]

/-- A sample vanishes where the point does. -/
theorem IsSampleTo.zero_iff {N : ℕ} {x : ι → ℤ} {y : ι → ℝ} (hx : IsSampleTo (ex := ex) N x y)
    {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) :
    wallHeight ν x = 0 ↔ intPairing (wallNormal ν) y = 0 := by
  rw [← sign_eq_zero_iff, hx ν hν, sign_eq_zero_iff]

variable (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (d : ℤ)

/-- The wall function of `g` on the hyperplane of `n` at `y`: that of the middle factor at `y`,
with each coefficient read at a sample to its degree. -/
def scatterSeries (g : (ex →₀ ℕ) → RatFunc ℚ) (n : ex →₀ ℕ) (y : ι → ℝ) :
    PowerSeries (RatFunc ℚ) :=
  PowerSeries.mk fun j => PowerSeries.coeff j (waveSeries (qUnit ^ d)
    (rayPart n (middleFactor B Λ (samplePoint ex (j * n.degree) y) g)))

/-- The transport by the left factor at `y`, up to the degree `N`. -/
def potential (g : (ex →₀ ℕ) → RatFunc ℚ) (N : ℕ) (y : ι → ℝ) :
    (ι → ℤ) → MvPowerSeries ex (RatFunc ℚ) :=
  transportFamily B Λ (leftFactor B Λ (samplePoint ex N y) g) seriesOne

variable {B Λ d}

/-- The wall function at a point has constant term one. -/
theorem constantCoeff_scatterSeries {g : (ex →₀ ℕ) → RatFunc ℚ} (hg : g 0 = 1) (n : ex →₀ ℕ)
    (y : ι → ℝ) : PowerSeries.constantCoeff (scatterSeries B Λ d g n y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scatterSeries, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_waveSeries]
  exact constantCoeff_rayPart n (isFactorizationAt_factors B Λ _ hg).middle_zero

namespace IsScalarCompatible

variable [DecidableEq ι] {g : (ex →₀ ℕ) → RatFunc ℚ}

/-- A coefficient of the wall function is read at any sample to its degree. -/
theorem coeff_scatterSeries (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) (n : ex →₀ ℕ)
    {y : ι → ℝ} {N : ℕ} {x : ι → ℤ} (hx : IsSampleTo (ex := ex) N x y) {j : ℕ}
    (hj : j * n.degree ≤ N) :
    PowerSeries.coeff j (scatterSeries B Λ d g n y) =
      PowerSeries.coeff j (waveSeries (qUnit ^ d) (rayPart n (middleFactor B Λ x g))) := by
  rw [scatterSeries, PowerSeries.coeff_mk]
  refine coeff_waveSeries_congr _
    (constantCoeff_rayPart n (isFactorizationAt_factors B Λ _ hg).middle_zero)
    (constantCoeff_rayPart n (isFactorizationAt_factors B Λ _ hg).middle_zero) fun i hi => ?_
  rw [coeff_rayPart, coeff_rayPart]
  exact (h.factors_congr hg (N := j * n.degree)
    (fun ν hν => (isSampleTo_samplePoint _ y ν hν).trans (hx ν (hν.trans hj)).symm)
    (by rw [map_nsmul, smul_eq_mul]; exact Nat.mul_le_mul_right _ hi)).2

/-- Where the vanishing degrees are multiples of `n`, so is the support of the middle factor. -/
theorem exists_eq_nsmul_of_middleFactor_ne_zero (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    {n : ex →₀ ℕ} {y : ι → ℝ} {N : ℕ} {x : ι → ℤ} (hx : IsSampleTo (ex := ex) N x y)
    (hy : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y = 0 →
      ∃ c : ℕ, ν = c • n)
    {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) (hne : middleFactor B Λ x g ν ≠ 0) :
    ∃ c : ℕ, ν = c • n := by
  rcases eq_or_ne ν 0 with rfl | hν0
  · exact ⟨0, (zero_smul ℕ n).symm⟩
  exact hy ν hν ((hx.zero_iff hν).1 ((h.seriesPairing_eq_zero_iff ν x).1
    ((isFactorizationAt_factors B Λ x hg).middle_eq ν hν0 hne)))

/-- Potentials at points with the same signs agree. -/
theorem agreeTo_potential_of_sign (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    {y y' : ι → ℝ} (hs : ∀ ν : ex →₀ ℕ, ν.degree ≤ N →
      SignType.sign (intPairing (wallNormal ν) y) =
        SignType.sign (intPairing (wallNormal ν) y')) :
    AgreeTo N (potential B Λ g N y) (potential B Λ g N y') :=
  agreeTo_transportFamily B Λ (isFactorizationAt_factors B Λ _ hg).left_zero
    (isFactorizationAt_factors B Λ _ hg).left_zero
    (fun _ hν => (h.factors_congr hg (N := N) (fun μ hμ =>
      ((isSampleTo_samplePoint N y μ hμ).trans (hs μ hμ)).trans
        (isSampleTo_samplePoint N y' μ hμ).symm) hν).1) fun _ _ => rfl

/-- A step to a point at which no degree of the middle factor is negative changes nothing. -/
theorem agreeTo_potential_of_nonneg (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    {y y' : ι → ℝ}
    (hp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y ≠ 0 →
      0 < intPairing (wallNormal ν) y * intPairing (wallNormal ν) y')
    (hb : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → ν ≠ 0 →
      middleFactor B Λ (samplePoint ex N y) g ν ≠ 0 → 0 ≤ wallHeight ν (samplePoint ex N y')) :
    AgreeTo N (potential B Λ g N y') (potential B Λ g N y) := by
  have hx := isSampleTo_samplePoint (ex := ex) N y
  have hx' := isSampleTo_samplePoint (ex := ex) N y'
  have hf := isFactorizationAt_factors B Λ (samplePoint ex N y) hg
  refine agreeTo_transportFamily B Λ (isFactorizationAt_factors B Λ _ hg).left_zero hf.left_zero
    (fun k hk => ?_) fun _ _ => rfl
  rw [(h.factors_refine hg
      (fun ν hν h' => (hx'.neg_iff hν).2 (neg_of_mul_pos_right
        (hp ν hν ((hx.neg_iff hν).1 h').ne) ((hx.neg_iff hν).1 h').le))
      (fun ν hν h' => (hx'.pos_iff hν).2 ((mul_pos_iff_of_pos_left ((hx.pos_iff hν).1 h')).1
        (hp ν hν ((hx.pos_iff hν).1 h').ne'))) hk).1,
    seriesMul_congr B Λ (f' := leftFactor B Λ (samplePoint ex N y) g) (g' := seriesOne)
      (fun _ _ => rfl) fun l hl => ?_, seriesMul_one]
  rw [seriesDegree_eq_degree, seriesDegree_eq_degree] at hl
  exact h.leftFactor_of_nonneg hf.middle_zero hb (hl.trans hk)

/-- A step from a point whose middle factor lives on the multiples of `n` to their negative side is a
crossing,
a step to its positive side changes nothing. -/
theorem agreeTo_potential_step (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {n : ex →₀ ℕ}
    (hn : n ≠ 0) {N : ℕ} {y y' : ι → ℝ}
    (hsupp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → middleFactor B Λ (samplePoint ex N y) g ν ≠ 0 →
      ∃ c : ℕ, ν = c • n)
    (hp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) y ≠ 0 →
      0 < intPairing (wallNormal ν) y * intPairing (wallNormal ν) y') :
    (intPairing (wallNormal n) y' < 0 → AgreeTo N (potential B Λ g N y')
      (crossingComp B (wallAutomorphism (qUnit ^ d) n (scatterSeries B Λ d g n y) (-1))
        (potential B Λ g N y))) ∧
      (0 < intPairing (wallNormal n) y' →
        AgreeTo N (potential B Λ g N y') (potential B Λ g N y)) := by
  set x := samplePoint ex N y
  set x' := samplePoint ex N y'
  have hx := isSampleTo_samplePoint (ex := ex) N y
  have hx' := isSampleTo_samplePoint (ex := ex) N y'
  have hf := isFactorizationAt_factors B Λ x hg
  have hf' := isFactorizationAt_factors B Λ x' hg
  set a := leftFactor B Λ x g
  set b := middleFactor B Λ x g
  have hneg : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → wallHeight ν x < 0 → wallHeight ν x' < 0 :=
    fun ν hν h' => (hx'.neg_iff hν).2
      (neg_of_mul_pos_right (hp ν hν ((hx.neg_iff hν).1 h').ne) ((hx.neg_iff hν).1 h').le)
  have hpos : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → 0 < wallHeight ν x → 0 < wallHeight ν x' :=
    fun ν hν h' => (hx'.pos_iff hν).2
      ((mul_pos_iff_of_pos_left ((hx.pos_iff hν).1 h')).1 (hp ν hν ((hx.pos_iff hν).1 h').ne'))
  have href : ∀ k : ex →₀ ℕ, k.degree ≤ N →
      leftFactor B Λ x' g k = seriesMul B Λ a (leftFactor B Λ x' b) k :=
    fun k hk => (h.factors_refine hg hneg hpos hk).1
  have hside : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → ν ≠ 0 → b ν ≠ 0 →
      ∃ c : ℕ, 0 < c ∧ (wallHeight ν x' < 0 ↔ intPairing (wallNormal n) y' < 0) ∧
        (0 ≤ wallHeight ν x' ↔ 0 ≤ intPairing (wallNormal n) y') := by
    intro ν hν h0 hne
    obtain ⟨c, rfl⟩ := hsupp ν hν hne
    have hc : 0 < c := Nat.pos_of_ne_zero fun hc => h0 (by rw [hc, zero_smul])
    have hv : intPairing (wallNormal (c • n)) y' = c * intPairing (wallNormal n) y' := by
      rw [wallNormal_nsmul, intPairing_zsmul_left, Int.cast_natCast]
    refine ⟨c, hc, ?_, ?_⟩
    · rw [hx'.neg_iff hν, hv, ← neg_pos, ← mul_neg,
        mul_pos_iff_of_pos_left (Nat.cast_pos.2 hc : (0 : ℝ) < c), neg_pos]
    · rw [← not_lt, hx'.neg_iff hν, hv, ← neg_pos, ← mul_neg,
        mul_pos_iff_of_pos_left (Nat.cast_pos.2 hc : (0 : ℝ) < c), neg_pos, not_lt]
  refine ⟨fun hy' => ?_, fun hy' => ?_⟩
  · have hb0 : b 0 = 1 := hf.middle_zero
    have hmul : ∀ k : ex →₀ ℕ, k.degree ≤ N →
        leftFactor B Λ x' g k = seriesMul B Λ a b k := fun k hk => by
      rw [href k hk]
      refine seriesMul_congr B Λ (fun _ _ => rfl) fun l hl => ?_
      rw [seriesDegree_eq_degree, seriesDegree_eq_degree] at hl
      exact h.leftFactor_of_supported_neg hb0 (fun ν hν h0 hne => by
        obtain ⟨c, -, h1, -⟩ := hside ν hν h0 hne
        exact h1.2 hy') (hl.trans hk)
    have hab : seriesMul B Λ a b 0 = 1 := by simp [seriesMul_zero_apply, a, hf.left_zero, hb0]
    have hE : PowerSeries.constantCoeff (rayPart n b) = 1 := constantCoeff_rayPart n hb0
    refine (agreeTo_transportFamily B Λ hf'.left_zero hab hmul fun _ _ => rfl).trans ?_
    rw [h.transportFamily_mul hf.left_zero hb0]
    refine AgreeTo.crossingComp ?_ (AgreeTo.refl N _)
    refine (agreeTo_transportFamily B Λ hb0 (a' := raySeries n (rayPart n b))
      (by rw [raySeries_zero hn, hE]) (fun ν hν => (raySeries_rayPart hn hsupp hν).symm)
      fun _ _ => rfl).trans ?_
    rw [h.transportFamily_raySeries hn hE]
    intro m ν hν
    refine coeff_wallAutomorphism_congr _ hn (constantCoeff_waveSeries _ hE)
      (constantCoeff_scatterSeries hg n y) _ m fun j hj => ?_
    exact (h.coeff_scatterSeries hg n hx (hj.trans hν)).symm
  · exact h.agreeTo_potential_of_nonneg hg hp fun ν hν h0 hne => by
      obtain ⟨c, -, -, h2⟩ := hside ν hν h0 hne
      exact h2.2 hy'.le

/-- Where a path crosses the hyperplane of `n` at a point whose middle factor lives on the
multiples of `n`, the potential jumps by the crossing of the wall function there. -/
theorem exists_agreeTo_potential_jump (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    {γ : ℝ → ι → ℝ} (hdiff : Differentiable ℝ γ) {t : ℝ} {n : ex →₀ ℕ} (hn : n ≠ 0) {N : ℕ}
    (hzero : intPairing (wallNormal n) (γ t) = 0)
    (hv0 : intPairing (wallNormal n) (deriv γ t) ≠ 0)
    (hsupp : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → middleFactor B Λ (samplePoint ex N (γ t)) g ν ≠ 0 →
      ∃ c : ℕ, ν = c • n) :
    ∃ δ > 0, ∀ u v : ℝ, t - δ < u → u < t → t < v → v < t + δ →
      AgreeTo N (potential B Λ g N (γ v))
        (crossingComp B (wallAutomorphism (qUnit ^ d) n (scatterSeries B Λ d g n (γ t))
          (SignType.sign (intPairing (wallNormal n) (deriv γ t)))) (potential B Λ g N (γ u))) := by
  have hd := hasDerivAt_intPairing_comp (wallNormal n) (hdiff t)
  have hnear : ∀ᶠ s in 𝓝 t, ∀ ν : ex →₀ ℕ, ν.degree ≤ N →
      intPairing (wallNormal ν) (γ t) ≠ 0 →
      0 < intPairing (wallNormal ν) (γ t) * intPairing (wallNormal ν) (γ s) := by
    refine ((finite_setOf_degree_le (ex := ex) N).eventually_all.2 fun ν _ => ?_).mono
      fun s hs ν hν => hs ν hν
    by_cases h0 : intPairing (wallNormal ν) (γ t) = 0
    · exact Eventually.of_forall fun _ hne => absurd h0 hne
    · have hc : ContinuousAt
          (fun s => intPairing (wallNormal ν) (γ t) * intPairing (wallNormal ν) (γ s)) t :=
        (continuous_const.mul (continuous_intPairing_comp _ hdiff)).continuousAt
      filter_upwards [hc.eventually (eventually_gt_nhds (mul_self_pos.2 h0))] with s hs _
      exact hs
  obtain ⟨δ, hδ, hL, hR⟩ := exists_delta_of_eventually
    ((hnear.filter_mono nhdsWithin_le_nhds).and
      (TransversalZeros.eventually_sign_eq_left hd hzero hv0))
    ((hnear.filter_mono nhdsWithin_le_nhds).and
      (TransversalZeros.eventually_sign_eq_right hd hzero hv0))
  refine ⟨δ, hδ, fun u w hu hut htw hw => ?_⟩
  obtain ⟨hpu, hsu⟩ := hL u hu hut
  obtain ⟨hpw, hsw⟩ := hR w htw hw
  obtain ⟨hu1, hu2⟩ := h.agreeTo_potential_step hg hn hsupp hpu
  obtain ⟨hw1, hw2⟩ := h.agreeTo_potential_step hg hn hsupp hpw
  set v := intPairing (wallNormal n) (deriv γ t) with hv
  rcases hv0.lt_or_gt with hlt | hgt
  · rw [sign_neg hlt, neg_neg] at hsu
    rw [sign_neg hlt] at hsw ⊢
    exact (hw1 (sign_eq_neg_one_iff.1 hsw)).trans
      (AgreeTo.crossingComp (AgreeTo.refl N _) (hu2 (sign_eq_one_iff.1 hsu)).symm)
  · rw [sign_pos hgt] at hsu hsw ⊢
    refine (hw2 (sign_eq_one_iff.1 hsw)).trans ?_
    refine AgreeTo.trans ?_
      (AgreeTo.crossingComp (AgreeTo.refl N _) (hu1 (sign_eq_neg_one_iff.1 hsu)).symm)
    have hinv : crossingComp B
        (wallAutomorphism (qUnit ^ d) n (scatterSeries B Λ d g n (γ t)) 1)
        (wallAutomorphism (qUnit ^ d) n (scatterSeries B Λ d g n (γ t)) (-1)) =
        fun _ : ι → ℤ => 1 := by
      simpa using crossingComp_wallAutomorphism_neg h.skew (qUnit ^ d) hn
        (constantCoeff_scatterSeries hg n (γ t)) (σ := -1) (by decide)
    rw [crossingComp_assoc, hinv, crossingComp_one_left]
    exact AgreeTo.refl N _

/-- Equal composites with a potential come from equal families. -/
theorem agreeTo_of_crossingComp_potential (h : IsScalarCompatible B Λ d) (hg : g 0 = 1) {N : ℕ}
    (y : ι → ℝ) {E E' : (ι → ℤ) → MvPowerSeries ex (RatFunc ℚ)}
    (he : AgreeTo N (crossingComp B E (potential B Λ g N y))
      (crossingComp B E' (potential B Λ g N y))) :
    AgreeTo N E E' := by
  obtain ⟨G, hG⟩ := h.exists_crossingComp_transportFamily_eq_one
    (isFactorizationAt_factors B Λ (samplePoint ex N y) hg).left_zero
  have e2 := AgreeTo.crossingComp (B := B) he (AgreeTo.refl N G)
  rwa [← crossingComp_assoc, ← crossingComp_assoc,
    show crossingComp B (potential B Λ g N y) G = fun _ : ι → ℤ => 1 from hG,
    crossingComp_one_right, crossingComp_one_right] at e2

/-- Along a generic path the composite of the crossings of `g` carries the potential at the start
to the potential at the end. -/
theorem agreeTo_potential_path (h : IsScalarCompatible B Λ d) (hg : g 0 = 1)
    {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ N ts n) :
    AgreeTo N (potential B Λ g N (γ 1))
      (crossingComp B (eventProduct B (qUnit ^ d) (ts.map (crossingEvent (scatterSeries B Λ d g) γ n)))
        (potential B Λ g N (γ 0))) := by
  have hdiff : Differentiable ℝ γ := hγ.1.differentiable (by simp)
  refine agreeTo_eventProduct (qUnit ^ d) N (fun t => potential B Λ g N (γ t))
    (crossingEvent (scatterSeries B Λ d g) γ n) hts.1 zero_le_one (fun t ht => (hts.2.1 t ht).1)
    (fun u v hu huv hv hno => ?_) fun t ht => ?_
  · refine h.agreeTo_potential_of_sign hg fun ν hν => ?_
    rcases eq_or_ne ν 0 with rfl | hν0
    · simp [intPairing, dotProduct, show ∀ i, wallNormal (0 : ex →₀ ℕ) i = 0 from fun i => by
        by_cases hi : i ∈ ex
        · exact (wallNormal_coe (0 : ex →₀ ℕ) ⟨i, hi⟩).trans (by simp)
        · exact wallNormal_of_notMem _ hi]
    refine TransversalZeros.sign_eq_of_forall_ne_zero
      (continuous_intPairing_comp _ hdiff).continuousOn fun w hw h0 => ?_
    rw [Set.uIcc_of_le huv] at hw
    exact hno w hw (hts.2.2 w ⟨hu.trans hw.1, hw.2.trans hv⟩ ν hν0 hν h0).1
  · obtain ⟨⟨ht0, ht1⟩, hprim, -, hzero⟩ := hts.2.1 t ht
    have hn := ne_zero_of_gcd_eq_one hprim
    have hIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
    have hy : ∀ ν : ex →₀ ℕ, ν.degree ≤ N → intPairing (wallNormal ν) (γ t) = 0 →
        ∃ c : ℕ, ν = c • n t := fun ν hν h0 => by
      rcases eq_or_ne ν 0 with rfl | hν0
      · exact ⟨0, (zero_smul ℕ (n t)).symm⟩
      · exact (hts.2.2 t hIcc ν hν0 hν h0).2
    exact h.exists_agreeTo_potential_jump hg hdiff hn hzero
      (hγ.2.2.2.2 t hIcc _ (wallNormal_ne_zero hn) hzero).2 fun ν hν hne =>
        h.exists_eq_nsmul_of_middleFactor_ne_zero hg (isSampleTo_samplePoint N (γ t)) hy hν hne

end IsScalarCompatible

end Cluster
