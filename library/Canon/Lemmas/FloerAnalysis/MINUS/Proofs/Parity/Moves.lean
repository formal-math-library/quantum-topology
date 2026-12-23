/-
Two moves which are squares: a small shear of a band and a quarter turn at a corner.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Completion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# Moves with square roots

A small multiple of a periodic function is the height of the second image of the core by a shear
of the band, and a quarter turn about the origin of a chart, damped away from it, is the second
power of an eighth of a turn.  So both moves leave the value of a system with its image zero.

## Main results

* `FloerAnalysis.MinusParity.exists_shear_square`
* `FloerAnalysis.MinusParity.exists_quarter_turn`
-/

noncomputable section

open Set Function Filter Topology Canon Metric
open scoped Manifold ContDiff Real

namespace FloerAnalysis.MinusParity

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A small multiple of a bounded periodic function is reached from the core in two equal steps
by a shear of the band. -/
theorem exists_shear_square {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hper : Periodic w 1) (hw1 : ∀ t, |w t| ≤ 1) :
    ∃ δ > 0, ∀ R : ℝ, |R| < δ → ∃ k, IsIsotopicToIdIn (𝓡 2) (range e) k ∧
      (∀ t, k (k (e (t, 0))) = e (t, R * w t)) ∧ ∀ t, w t = 0 → k (e (t, 0)) = e (t, 0) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (C + 1), by positivity, fun R hR => ?_⟩
  have hRC : |R| * (C + 1) < 1 := (lt_div_iff₀ (by linarith)).1 hR
  have hR1 : |R| ≤ 1 := by nlinarith [abs_nonneg R]
  set shift : ℝ × ℝ → ℝ := fun q => R / 2 * χ q.2 * w q.1 with hshift
  have hshifts : ContDiff ℝ ∞ shift :=
    (contDiff_const.mul (χ.contDiff.comp contDiff_snd)).mul (hw.comp contDiff_fst)
  have hshiftB : ∀ q, |shift q| ≤ |R| := fun q => by
    simp only [hshift]
    rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (χ.nonneg (x := q.2))]
    calc |R| / |(2 : ℝ)| * χ q.2 * |w q.1| ≤ |R| / |(2 : ℝ)| * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left χ.le_one (by positivity)) (hw1 _)
            (abs_nonneg _) (by positivity)
      _ ≤ |R| := by rw [mul_one, mul_one, abs_two]; linarith [abs_nonneg R]
  have hpos : ∀ q : ℝ × ℝ, 0 < 1 + fderiv ℝ shift q (0, 1) := fun q => by
    have hd : HasDerivAt (fun s => shift (q.1, s)) (R / 2 * deriv χ q.2 * w q.1) q.2 :=
      (((χ.contDiff (n := ⊤)).differentiable (by simp) q.2).hasDerivAt.const_mul (R / 2)).mul_const
        (w q.1)
    have hl : HasDerivAt (fun s => shift (q.1, s)) (fderiv ℝ shift q (0, 1)) q.2 :=
      (hshifts.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2 (f := fun s => (q.1, s))
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id q.2))
    rw [hl.unique hd]
    have hd1 : |deriv χ q.2| ≤ C := by
      rw [← fderiv_apply_one_eq_deriv]
      refine ((fderiv ℝ χ q.2).le_opNorm 1).trans ?_
      rw [norm_one, mul_one]
      exact hC _
    have hb : |R / 2 * deriv χ q.2 * w q.1| < 1 := by
      rw [abs_mul, abs_mul, abs_div, abs_two]
      calc |R| / 2 * |deriv χ q.2| * |w q.1| ≤ |R| / 2 * C * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd1 (by positivity)) (hw1 _) (abs_nonneg _)
              (by positivity)
        _ < 1 := by nlinarith [abs_nonneg R]
    linarith [(abs_lt.1 hb).1]
  obtain ⟨T, U, hT⟩ := exists_isotopy_along hshifts hshiftB ((0 : ℝ), (1 : ℝ)) hpos
  obtain ⟨k, hk, hke⟩ := he.exists_isIsotopicToIdIn_apply_eq_add
    (X := fun q => shift q • ((0 : ℝ), (1 : ℝ)))
    (fun q => by simp only [hshift, Prod.fst_add, Prod.snd_add, add_zero, hper q.1]) (r := 2)
    (fun q hq => by
      simp only [hshift]
      rw [show χ q.2 = 0 from χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero,
        zero_mul, zero_smul])
    ⟨T, U, hT⟩ (V := range e) fun x s _ => mem_range_self _
  have hk' : ∀ t s, |s| ≤ 1 → k (e (t, s)) = e (t, s + R / 2 * w t) := fun t s hs => by
    rw [hke]
    simp only [hshift, show χ s = 1 from χ.one_of_mem_closedBall (by
      rwa [mem_closedBall, Real.dist_eq, sub_zero]), mul_one]
    simp
  refine ⟨k, hk, fun t => ?_, fun t ht => ?_⟩
  · rw [hk' t 0 (by simp), hk' t _ ?_]
    · congr 2
      ring
    · rw [zero_add, abs_mul, abs_div, abs_two]
      nlinarith [hw1 t, abs_nonneg R, abs_nonneg (w t)]
  · rw [hk' t 0 (by simp), ht, mul_zero, add_zero]

omit [IsManifold (𝓡 2) ∞ F] in
/-- In a chart about the origin, inside any set containing it, a map fixing the centre whose
square turns the second axis near the centre onto the first, and leaves on the second axis or
turns onto the first in that way only. -/
theorem exists_quarter_turn {κ : ℝ × ℝ → F} {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : InjOn κ (ball 0 ρ))
    (hκ : ∀ q ∈ ball (0 : ℝ × ℝ) ρ, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ κ q ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q))
    {N : Set F} (hN : κ '' ball 0 ρ ⊆ N) :
    ∃ k, IsIsotopicToIdIn (𝓡 2) N k ∧ k (κ 0) = κ 0 ∧ EqOn k id (κ '' ball 0 ρ)ᶜ ∧
      (∃ ρ' > 0, ρ' ≤ ρ ∧ ∀ v, |v| < ρ' → k (k (κ (0, v))) = κ (v, 0)) ∧
      ∀ v, |v| < ρ → ∃ w ∈ ball (0 : ℝ × ℝ) ρ, k (k (κ (0, v))) = κ w ∧
        (w.2 = 0 → w = (v, 0)) := by
  -- the plane in the disc of the chart
  let P : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toContinuousLinearMap
  have hP : ∀ z : ℂ, ‖P z‖ ≤ ‖z‖ := fun z => by
    show max |z.re| |z.im| ≤ _
    exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have hPapply : ∀ z : ℂ, P z = (z.re, z.im) := fun z => rfl
  let sc : ℂ → ℂ := fun z => ρ • OpenPartialHomeomorph.univUnitBall z
  have hscs : ContDiff ℝ ∞ sc := OpenPartialHomeomorph.contDiff_univUnitBall.const_smul ρ
  have hsc : ∀ z : ℂ, sc z = (ρ / √(1 + ‖z‖ ^ 2)) • z := fun z => by
    simp only [sc, OpenPartialHomeomorph.univUnitBall_apply, smul_smul, div_eq_mul_inv]
  have hu1 : ∀ z : ℂ, ‖OpenPartialHomeomorph.univUnitBall z‖ < 1 := fun z => by
    have h : OpenPartialHomeomorph.univUnitBall z ∈ ball (0 : ℂ) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (x := z) trivial
    simpa using h
  have hball : ∀ z, P (sc z) ∈ ball (0 : ℝ × ℝ) ρ := fun z => by
    rw [mem_ball_zero_iff]
    refine (hP _).trans_lt ?_
    simp only [sc]
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (hu1 z)
  set j : ℂ → ℝ × ℝ := fun z => P (sc z) with hj
  have hjs : ContDiff ℝ ∞ j := P.contDiff.comp hscs
  have hjinj : Injective j := fun z z' h => by
    have h1 : sc z = sc z' := Complex.equivRealProdCLM.injective h
    simp only [sc] at h1
    exact OpenPartialHomeomorph.univUnitBall.injOn trivial trivial
      (smul_right_injective ℂ hρ.ne' h1)
  have hjd : ∀ z, Bijective (fderiv ℝ j z) := fun z => by
    have hui : Injective (fderiv ℝ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z) := by
      have hleft : (OpenPartialHomeomorph.univUnitBall.symm : ℂ → ℂ) ∘
          OpenPartialHomeomorph.univUnitBall = id :=
        funext fun y => OpenPartialHomeomorph.univUnitBall.left_inv trivial
      have hs : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall.symm : ℂ → ℂ)
          (OpenPartialHomeomorph.univUnitBall z) :=
        ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := (1 : ℕ∞))).differentiableOn
          (by simp)).differentiableAt (isOpen_ball.mem_nhds (by simpa using hu1 z))
      have hd : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z :=
        (OpenPartialHomeomorph.contDiff_univUnitBall (n := (1 : ℕ∞))).differentiable (by simp) z
      have hc := fderiv_comp z hs hd
      rw [hleft, fderiv_id] at hc
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hc
      simpa [hu] using this
    have hscd : fderiv ℝ sc z = ρ • fderiv ℝ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z :=
      (congrArg (fun g => g z) (fderiv_const_smul_field (𝕜 := ℝ)
        (f := (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ)) ρ) :)
    have hbij : Bijective (fderiv ℝ sc z) := by
      rw [hscd]
      have hi : Injective ⇑(ρ • fderiv ℝ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z) :=
        fun u u' h => hui (smul_right_injective ℂ hρ.ne' h)
      exact ⟨hi, LinearMap.surjective_of_injective
        (f := (ρ • fderiv ℝ (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) z).toLinearMap) hi⟩
    rw [hj, show fderiv ℝ (fun z => P (sc z)) z = P.comp (fderiv ℝ sc z) from
      (P.hasFDerivAt.comp z ((hscs.differentiable (by simp)) z).hasFDerivAt).fderiv]
    exact Complex.equivRealProdCLM.bijective.comp hbij
  set e : ℂ → F := fun z => κ (j z) with he
  have heinj : Injective e := fun z z' h => hjinj (hinj (hball z) (hball z') h)
  have hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := fun z =>
    (hκ _ (hball z)).1.comp z hjs.contMDiff.contMDiffAt
  have hel : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := fun z =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hes.contMDiffOn heinj.injOn
      (fun y _ => by
        have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) y (g := κ) (f := j)
          ((hκ _ (hball y)).1.mdifferentiableAt (by simp))
          ((hjs.differentiable (by simp)) y).mdifferentiableAt
        rw [mfderiv_eq_fderiv] at hc
        rw [show e = κ ∘ j from rfl, hc]
        exact (hκ _ (hball y)).2.comp (hjd y)) trivial
  -- the damped turn
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 4, one_pos, by norm_num⟩
  let φ : ℝ → ℂ → ℂ := fun t z =>
    Complex.exp (((-(t * (π / 4) * χ (Complex.normSq z)) : ℝ) : ℂ) * Complex.I) * z
  have hns : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff).mul Complex.reCLM.contDiff).add
      ((Complex.imCLM.contDiff).mul Complex.imCLM.contDiff)
  have hφs : ContDiff ℝ ∞ fun p : ℝ × ℂ => φ p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => -(p.1 * (π / 4) * χ (Complex.normSq p.2)) :=
      ((contDiff_fst.mul contDiff_const).mul (χ.contDiff.comp (hns.comp contDiff_snd))).neg
    exact (((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp).mul contDiff_snd
  have hnorm : ∀ t z, ‖φ t z‖ = ‖z‖ := fun t z => by
    simp only [φ]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnsq : ∀ t z, Complex.normSq (φ t z) = Complex.normSq z := fun t z => by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm]
  have hadd : ∀ s t z, φ s (φ t z) = φ (s + t) z := fun s t z => by
    have hn := hnsq t z
    simp only [φ] at hn ⊢
    rw [hn, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h0 : ∀ z, φ 0 z = z := fun z => by simp [φ]
  have hfix : ∀ t, ∀ q ∉ closedBall (0 : ℂ) 2, φ t q = q := fun t q hq => by
    have h4 : 4 ≤ Complex.normSq q := by
      rw [mem_closedBall_zero_iff, not_le] at hq
      rw [Complex.normSq_eq_norm_sq]
      nlinarith
    simp only [φ]
    rw [show χ (Complex.normSq q) = 0 from χ.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.normSq_nonneg q)]; exact h4)]
    simp
  have hcompat : ∀ t a b, e a = e b → e (φ t a) = e (φ t b) := fun t a b h => by rw [heinj h]
  have hcompat' : ∀ t a b, e a = e b → e (φ (-t) a) = e (φ (-t) b) := fun t a b h => by
    rw [heinj h]
  have hsub : range e ⊆ κ '' ball 0 ρ := range_subset_iff.2 fun z => ⟨_, hball z, rfl⟩
  refine ⟨extendById e (φ 1), isIsotopicToIdIn_extendById hel
    ((isCompact_closedBall 0 2).image hes.continuous) hφs (ψ := fun t => φ (-t))
    (hφs.comp ((contDiff_fst.neg).prodMk contDiff_snd))
    (fun t q => by rw [hadd, neg_add_cancel, h0]) (fun t q => by rw [hadd, add_neg_cancel, h0])
    h0 hcompat hcompat' hfix ((image_subset_range _ _).trans (hsub.trans hN)), ?_,
    fun x hx => extendById_of_notMem_range (fun h => hx (hsub h)) 1, ?_, fun v hv => ?_⟩
  · have hz : e 0 = κ 0 := by simp [he, hj, hsc]
    rw [← hz, extendById_apply_of_compatible hcompat]
    simp [φ]
  all_goals
    have hkk : ∀ z, extendById e (φ 1) (extendById e (φ 1) (e z)) = e (φ 2 z) := fun z => by
      rw [extendById_apply_of_compatible hcompat, extendById_apply_of_compatible hcompat, hadd]
      norm_num
    -- points of the second axis
    have hpre : ∀ v, |v| < ρ → ∃ z, sc z = (v : ℂ) * Complex.I := fun v hv => by
      refine ⟨OpenPartialHomeomorph.univUnitBall.symm (ρ⁻¹ • ((v : ℂ) * Complex.I)), ?_⟩
      simp only [sc]
      rw [OpenPartialHomeomorph.univUnitBall.right_inv (by
        show _ ∈ ball (0 : ℂ) 1
        simp [abs_of_pos hρ, inv_mul_eq_div, div_lt_one hρ, hv]),
        smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    have hmove : ∀ (v : ℝ) z, sc z = (v : ℂ) * Complex.I →
        j (φ 2 z) = (v * Real.sin (π / 2 * χ (Complex.normSq z)),
          v * Real.cos (π / 2 * χ (Complex.normSq z))) := fun v z hz => by
      have hsφ : sc (φ 2 z) = Complex.exp
          (((-(π / 2 * χ (Complex.normSq z)) : ℝ) : ℂ) * Complex.I) * sc z := by
        rw [hsc, hsc, hnorm]
        simp only [φ, Complex.real_smul]
        rw [show (-((2 : ℝ) * (π / 4) * χ (Complex.normSq z))) =
          -(π / 2 * χ (Complex.normSq z)) by ring]
        ring
      simp only [hj, hPapply, hsφ, hz]
      generalize π / 2 * χ (Complex.normSq z) = θ
      refine Prod.ext ?_ ?_ <;>
      · simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
    have haxis : ∀ (v : ℝ) z, sc z = (v : ℂ) * Complex.I → e z = κ (0, v) := fun v z hz => by
      simp [he, hj, hPapply, hz]
  · refine ⟨ρ / 2, by linarith, by linarith, fun v hv => ?_⟩
    obtain ⟨z, hz⟩ := hpre v (by linarith)
    have hnorm' : ρ / √(1 + ‖z‖ ^ 2) * ‖z‖ = |v| := by
      have := congrArg norm hz
      rwa [hsc, norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at this
    have hz1 : Complex.normSq z ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      by_contra hlt
      have hsq : √(1 + ‖z‖ ^ 2) < 2 * ‖z‖ := (Real.sqrt_lt' (by nlinarith [norm_nonneg z])).2
        (by nlinarith)
      have : ρ / 2 < ρ / √(1 + ‖z‖ ^ 2) * ‖z‖ := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        nlinarith
      linarith
    rw [← haxis v z hz, hkk, he]
    simp only [hmove v z hz, show χ (Complex.normSq z) = 1 from χ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Complex.normSq_nonneg z)]
      exact hz1), mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero]
  · obtain ⟨z, hz⟩ := hpre v hv
    refine ⟨j (φ 2 z), hball _, by rw [← haxis v z hz, hkk], fun h => ?_⟩
    rw [hmove v z hz] at h ⊢
    set θ := π / 2 * χ (Complex.normSq z) with hθ
    rcases mul_eq_zero.1 h with rfl | hc
    · simp
    · have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg (by positivity) χ.nonneg)
        (by rw [hθ]; nlinarith [χ.le_one (x := Complex.normSq z), Real.pi_pos])
      have : Real.sin θ = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      simp [this, hc]

end FloerAnalysis.MinusParity
