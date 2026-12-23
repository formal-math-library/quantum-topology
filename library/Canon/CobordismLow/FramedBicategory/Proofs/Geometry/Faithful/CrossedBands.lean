import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Cores
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Crossed bands about two curves crossing once

Two curves which cross once are the cores of two bands which near the crossing are each other with
the coordinates exchanged and rescaled, and whose middle parts meet in that square alone. The
bands lie in a given open set, and the first may be made positive for a coframing.

The two bands are obtained from bands with exchanged coordinates by one change of parameter of the
circle which squeezes half a period into a given interval, used on both coordinates of both.

## Main results

* `CobordismLow.exists_crossed_bands`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace CobordismLow

open Canon

/-- A map of the line commuting with the shift by one commutes with the shifts by integers. -/
theorem apply_add_intCast_of_apply_add_one {p : ℝ → ℝ} (hp : ∀ x, p (x + 1) = p x + 1) (x : ℝ)
    (m : ℤ) : p (x + m) = p x + m := by
  have h : Periodic (fun y ↦ p y - y) 1 := fun y ↦ by simp only [hp]; ring
  have h' := h.int_mul m x
  simp only [mul_one] at h'
  linarith

/-- An odd change of parameter of the circle carrying a third of a period into a small
interval. -/
theorem exists_squeezing_parameter {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < deriv p x) ∧ (∀ x, p (x + 1) = p x + 1) ∧
      (∀ x, p (-x) = -p x) ∧ p (1 / 3) < ε := by
  set P : ℝ → ℝ → ℝ := fun l x ↦ x - Real.arctan
    (l * Real.sin (2 * Real.pi * x) / (1 + l * Real.cos (2 * Real.pi * x))) / Real.pi with hP
  have hπ := Real.pi_pos
  obtain ⟨l, hl0, hl1, hlε⟩ : ∃ l, 0 < l ∧ l < 1 ∧ P l (1 / 3) < ε := by
    have hcos : Real.cos (2 * Real.pi * (1 / 3)) = -(1 / 2) := by
      rw [show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi * (1 / 3)) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hone : P 1 (1 / 3) = 0 := by
      have hat : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
        rw [← Real.tan_pi_div_three, Real.arctan_tan] <;> linarith
      simp only [hP]
      rw [hcos, hsin, show (1 : ℝ) * (Real.sqrt 3 / 2) / (1 + 1 * -(1 / 2)) = Real.sqrt 3 by ring,
        hat]
      field_simp
      norm_num
    have hc : ContinuousAt (fun l ↦ P l (1 / 3)) 1 := by
      simp only [hP]
      refine continuousAt_const.sub ((Real.continuous_arctan.continuousAt.comp
        (f := fun l : ℝ ↦ l * Real.sin (2 * Real.pi * (1 / 3)) /
          (1 + l * Real.cos (2 * Real.pi * (1 / 3)))) ?_).div_const _)
      exact (continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by rw [hcos]; norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_lt_const (show P 1 (1 / 3) < ε by rw [hone]; exact hε))
    refine ⟨max (1 / 2) (1 - δ / 2), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith), hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> rcases max_choice (1 / 2 : ℝ) (1 - δ / 2) with h | h <;>
      linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2), le_max_right (1 / 2 : ℝ) (1 - δ / 2),
        max_le (show (1 / 2 : ℝ) ≤ 1 by norm_num) (show 1 - δ / 2 ≤ (1 : ℝ) by linarith)]
  have hden : ∀ x, 0 < 1 + l * Real.cos (2 * Real.pi * x) := fun x ↦ by
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * x)]
  have hd : ∀ x, HasDerivAt (P l)
      ((1 - l ^ 2) / (1 + 2 * l * Real.cos (2 * Real.pi * x) + l ^ 2)) x := fun x ↦ by
    have ha : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hq := (((Real.hasDerivAt_sin _).comp x ha).const_mul l).div
      ((((Real.hasDerivAt_cos _).comp x ha).const_mul l).const_add 1) (hden x).ne'
    refine ((hasDerivAt_id x).sub (((Real.hasDerivAt_arctan _).comp x hq).div_const
      Real.pi)).congr_deriv ?_
    have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h0 := hden x
    have h2 : 0 < 1 + 2 * l * Real.cos (2 * Real.pi * x) + l ^ 2 := by
      nlinarith [Real.neg_one_le_cos (2 * Real.pi * x), mul_pos (sub_pos.2 hl1) (sub_pos.2 hl1)]
    have e₁ : 1 + (l * Real.sin (2 * Real.pi * x) / (1 + l * Real.cos (2 * Real.pi * x))) ^ 2 =
        (1 + 2 * l * Real.cos (2 * Real.pi * x) + l ^ 2) /
          (1 + l * Real.cos (2 * Real.pi * x)) ^ 2 := by
      field_simp
      linear_combination l ^ 2 * hsq
    have e₂ : l * (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) *
          (1 + l * Real.cos (2 * Real.pi * x)) -
        l * Real.sin (2 * Real.pi * x) * (l * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi))) =
        2 * Real.pi * l * (Real.cos (2 * Real.pi * x) + l) := by
      linear_combination 2 * Real.pi * l ^ 2 * hsq
    simp only [comp_apply, Pi.div_apply]
    rw [e₁, e₂]
    field_simp
    ring
  refine ⟨P l, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, hlε⟩
  · have ha : ContDiff ℝ ∞ fun x : ℝ ↦ 2 * Real.pi * x := contDiff_const.mul contDiff_id
    exact contDiff_id.sub ((Real.contDiff_arctan.comp ((contDiff_const.mul
      (Real.contDiff_sin.comp ha)).div (contDiff_const.add (contDiff_const.mul
        (Real.contDiff_cos.comp ha))) fun x ↦ (hden x).ne')).div_const _)
  · rw [(hd x).deriv]
    refine div_pos (by nlinarith) ?_
    nlinarith [Real.neg_one_le_cos (2 * Real.pi * x), mul_pos (sub_pos.2 hl1) (sub_pos.2 hl1)]
  · simp only [hP, show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi]
    ring
  · simp only [hP, mul_neg, Real.sin_neg, Real.cos_neg, neg_div, Real.arctan_neg]
    ring

/-- An odd squeeze of the line into less than a third which is one quarter of the variable on the
interval `[-1, 1]`. -/
theorem exists_height_profile :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ (∀ s, |h s| < 1 / 3) ∧
      (∀ s, |s| ≤ 1 → h s = s / 4) ∧ ∀ s, h (-s) = -h s := by
  set β : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s ^ 2 - 1) / (21 / 100))
  set T : ℝ → ℝ := fun s ↦ 32 / 100 * (2 / Real.pi) * Real.arctan (10 * s)
  set h : ℝ → ℝ := fun s ↦ s / 4 + β s * (T s - s / 4) with hh
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hβd : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hTd : ContDiff ℝ ∞ T :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  have hTlt : ∀ s, |T s| < 32 / 100 := fun s ↦ by
    have h2 : |Real.arctan (10 * s)| < Real.pi / 2 :=
      abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    calc |T s| = 32 / 100 * (2 / Real.pi) * |Real.arctan (10 * s)| := by
          simp only [T]
          rw [abs_mul, abs_of_pos (by positivity)]
      _ < 32 / 100 * (2 / Real.pi) * (Real.pi / 2) := by gcongr
      _ = 32 / 100 := by field_simp
  have hTge : ∀ s, 1 ≤ s → 29 / 100 ≤ T s := fun s hs ↦ by
    have h10 : Real.pi / 2 - 1 / 10 ≤ Real.arctan (10 * s) := by
      have e1 := Real.arctan_inv_of_pos (x := (10 : ℝ)) (by norm_num)
      have e2 : Real.arctan (10 : ℝ)⁻¹ ≤ 1 / 10 := by
        have h0 : (0 : ℝ) ≤ Real.arctan (10 : ℝ)⁻¹ := Real.arctan_nonneg.2 (by norm_num)
        have := Real.le_tan h0 (Real.arctan_lt_pi_div_two _)
        rw [Real.tan_arctan] at this
        norm_num at this ⊢
        exact this
      have e3 := Real.arctan_strictMono.monotone (show (10 : ℝ) ≤ 10 * s by linarith)
      linarith
    calc (29 / 100 : ℝ) ≤ 32 / 100 * (2 / Real.pi) * (Real.pi / 2 - 1 / 10) := by
          rw [show 32 / 100 * (2 / Real.pi) * (Real.pi / 2 - 1 / 10) =
            32 / 100 - 64 / 1000 / Real.pi by field_simp; ring]
          have : 64 / 1000 / Real.pi ≤ 64 / 1000 / 3 := by gcongr
          linarith
      _ ≤ T s := mul_le_mul_of_nonneg_left h10 (by positivity)
  have hTodd : ∀ s, T (-s) = -T s := fun s ↦ by simp [T, Real.arctan_neg]
  have hβodd : ∀ s, β (-s) = β s := fun s ↦ by simp [β]
  have hodd : ∀ s, h (-s) = -h s := fun s ↦ by simp only [hh, hTodd, hβodd]; ring
  have hbig : ∀ s, 11 / 10 ≤ |s| → β s = 1 := fun s hs ↦
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [sq_abs s])
  have hsmall : ∀ s, |s| ≤ 1 → β s = 0 := fun s hs ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_abs s, abs_nonneg s]) (by norm_num))
  refine ⟨h, (contDiff_id.div_const 4).add (hβd.mul (hTd.sub (contDiff_id.div_const 4))),
    fun s ↦ ?_, fun s ↦ ?_, fun s hs ↦ by simp [hh, hsmall s hs], hodd⟩
  · have hT' : HasDerivAt T (32 / 100 * (2 / Real.pi) * (1 / (1 + (10 * s) ^ 2) * 10)) s := by
      have h10 : HasDerivAt (fun y : ℝ ↦ 10 * y) 10 s := by
        simpa using (hasDerivAt_id s).const_mul (10 : ℝ)
      exact ((Real.hasDerivAt_arctan _).comp s h10).const_mul _
    have hβ' : HasDerivAt β
        (deriv Real.smoothTransition ((s ^ 2 - 1) / (21 / 100)) * (2 * s / (21 / 100))) s := by
      have hq : HasDerivAt (fun y : ℝ ↦ (y ^ 2 - 1) / (21 / 100)) (2 * s / (21 / 100)) s := by
        simpa using ((hasDerivAt_pow 2 s).sub_const (1 : ℝ)).div_const (21 / 100)
      exact ((Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) _).hasDerivAt).comp s
          hq
    have hd := ((hasDerivAt_id s).div_const 4).add (hβ'.mul
        (hT'.sub ((hasDerivAt_id s).div_const 4)))
    rw [show deriv h s = _ from hd.deriv]
    simp only [Pi.sub_apply, id_eq]
    have hmono : Monotone Real.smoothTransition := Real.smoothTransition.monotone
    set k := deriv Real.smoothTransition ((s ^ 2 - 1) / (21 / 100))
    have hk : 0 ≤ k := hmono.deriv_nonneg
    have hD : 0 < 32 / 100 * (2 / Real.pi) * (1 / (1 + (10 * s) ^ 2) * 10) := by positivity
    have hprod : 0 ≤ k * (2 * s / (21 / 100)) * (T s - s / 4) := by
      rcases le_or_gt |s| 1 with hs | hs
      · have : k * (2 * s / (21 / 100)) = 0 := by
          have hmin : IsLocalMin β s := Eventually.of_forall fun y ↦ by
            rw [hsmall s hs]
            exact Real.smoothTransition.nonneg _
          exact hmin.hasDerivAt_eq_zero hβ'
        simp [this]
      rcases le_or_gt (11 / 10) |s| with hs' | hs'
      · have : k * (2 * s / (21 / 100)) = 0 := by
          have hmax : IsLocalMax β s := Eventually.of_forall fun y ↦ by
            rw [hbig s hs']
            exact Real.smoothTransition.le_one _
          exact hmax.hasDerivAt_eq_zero hβ'
        simp [this]
      rw [mul_assoc]
      refine mul_nonneg hk ?_
      rcases le_or_gt 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at hs hs'
        exact mul_nonneg (by positivity) (by linarith [hTge s hs.le])
      · rw [abs_of_neg h0] at hs hs'
        have := hTge (-s) hs.le
        rw [hTodd] at this
        exact mul_nonneg_of_nonpos_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)) (by linarith)
    have hb0 : 0 ≤ β s := Real.smoothTransition.nonneg _
    have hb1 : β s ≤ 1 := Real.smoothTransition.le_one _
    rcases hb1.lt_or_eq with hb1 | hb1
    · nlinarith [mul_nonneg hb0 hD.le]
    · rw [hb1]
      nlinarith
  · have hb0 : 0 ≤ β s := Real.smoothTransition.nonneg _
    have hb1 : β s ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨hT1, hT2⟩ := abs_lt.1 (hTlt s)
    rcases le_or_gt (11 / 10) |s| with hs | hs
    · rw [hh, abs_lt]
      simp only [hbig s hs]
      constructor <;> linarith
    · obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      rw [hh, abs_lt]
      constructor <;> nlinarith

/-- Two complex numbers of signed area zero, the first nonzero, are dependent over the reals. -/
theorem exists_combination_eq_zero {a b : ℂ} (ha : a ≠ 0) (h : (starRingEnd ℂ a * b).im = 0) :
    ∃ x y : ℝ, y ≠ 0 ∧ x • a + y • b = 0 := by
  refine ⟨(starRingEnd ℂ a * b).re, -Complex.normSq a, by simp [ha], ?_⟩
  have e1 : b.im * a.re = b.re * a.im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    linarith
  simp only [Complex.ext_iff, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im]
  constructor
  · linear_combination a.im * e1
  · linear_combination -a.re * e1

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A band on a strip, its core and height reparametrised, the height into the strip, is a band of
the plane. -/
theorem isAnnularBand_reparametrise {e : ℝ × ℝ → F} {w : ℝ}
    (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w) {P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hP' : ∀ x, deriv P x ≠ 0) (hP1 : ∀ x, P (x + 1) = P x + 1) (hPi : Injective P)
    (hQ : ContDiff ℝ ∞ Q) (hQ' : ∀ s, deriv Q s ≠ 0) (hQw : ∀ s, |Q s| < w)
    (hQi : Injective Q) :
    IsAnnularBand (𝓡 2) (fun q : ℝ × ℝ ↦ e (P q.1, Q q.2)) ∧
      range (fun q : ℝ × ℝ ↦ e (P q.1, Q q.2)) ⊆ e '' strip w := by
  have hm : ∀ q : ℝ × ℝ, ((P q.1, Q q.2) : ℝ × ℝ) ∈ strip w := fun q ↦ hQw q.2
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ ((P q.1, Q q.2) : ℝ × ℝ) :=
    (hP.comp contDiff_fst).prodMk (hQ.comp contDiff_snd)
  refine ⟨⟨fun q ↦ (he.contMDiffAt _ (hm q)).comp q hc.contMDiff.contMDiffAt,
    fun x s ↦ by simp only [hP1, he.periodic], fun a b h ↦ ?_, fun q ↦ ?_⟩,
    range_subset_iff.2 fun q ↦ mem_image_of_mem e (hm q)⟩
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ (hm a) _ (hm b) h
    refine ⟨hQi h₂, m, hPi ?_⟩
    rw [apply_add_intCast_of_apply_add_one hP1]
    exact h₁
  · have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ ((P q.1, Q q.2) : ℝ × ℝ))
        ((deriv P q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (deriv Q q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      ((hP.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst).prodMk
        ((hQ.differentiable (by simp) q.2).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_snd)
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2)
      (e ∘ fun q : ℝ × ℝ ↦ ((P q.1, Q q.2) : ℝ × ℝ)) q)
    rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q ((he.contMDiffAt _ (hm q)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hd.fderiv]
    refine (he.bijective_mfderiv _ (hm q)).comp ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hab
      exact Prod.ext (mul_left_cancel₀ (hP' q.1) h₁) (mul_left_cancel₀ (hQ' q.2) h₂)
    · refine ⟨((deriv P q.1)⁻¹ * b.1, (deriv Q q.2)⁻¹ * b.2), Prod.ext ?_ ?_⟩
      · change deriv P q.1 * ((deriv P q.1)⁻¹ * b.1) = b.1
        rw [mul_inv_cancel_left₀ (hP' q.1)]
      · change deriv Q q.2 * ((deriv Q q.2)⁻¹ * b.2) = b.2
        rw [mul_inv_cancel_left₀ (hQ' q.2)]

variable [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Thin strips about two curves crossing at their base points alone meet only near the
crossing. -/
theorem exists_thin_strips_meet_near {E E' : ℝ × ℝ → F} {a' b' : SimpleClosedCurve (𝓡 2) F}
    (hEs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ E) {w w' : ℝ}
    (hE : IsBandOn (EuclideanSpace ℝ (Fin 2)) E w)
    (hE' : IsBandOn (EuclideanSpace ℝ (Fin 2)) E' w') (hEcore : ∀ x, E (x, 0) = a' x)
    (hE'core : ∀ x, E' (x, 0) = b' x) (hone : ∀ s t, a' s = b' t → ∃ m : ℤ, s = m) {η : ℝ}
    (hη : 0 < η) :
    ∃ θ, 0 < θ ∧ ∀ x y u v : ℝ, |y| < θ → |v| < θ → E (x, y) = E' (u, v) →
      ∃ m : ℤ, |x - m| < η := by
  have hK : IsCompact ((fun x ↦ E (x, 0)) '' Icc η (1 - η)) :=
    isCompact_Icc.image (hEs.continuous.comp (continuous_id.prodMk continuous_const))
  have hKb : Disjoint ((fun x ↦ E (x, 0)) '' Icc η (1 - η)) b'.range := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    obtain ⟨m, hm⟩ := hone x t ((hEcore x).symm.trans ht.symm)
    have h1 : (0 : ℝ) < m := by linarith [hx.1]
    have h2 : (m : ℝ) < 1 := by linarith [hx.2]
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  obtain ⟨O₁, O₂, hO₁, hO₂, hK₁, hb₂, hO⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK b'.isCompact_range hKb
  have e₁ : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ Icc η (1 - η), E (x, y) ∈ O₁ :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦
      (hEs.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually
        (hO₁.mem_nhds (hK₁ ⟨x, hx, rfl⟩))
  obtain ⟨w₂, hw₂, -, hw₂O⟩ := hE'.exists_image_subset hO₂
    fun u ↦ hb₂ ⟨u, (hE'core u).symm⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 e₁
  refine ⟨min r w₂, lt_min hr hw₂, fun x y u v hy hv h ↦ ?_⟩
  by_contra hne
  push Not at hne
  have hxI : Int.fract x ∈ Icc η (1 - η) := by
    constructor
    · have := hne ⌊x⌋
      rwa [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg x)] at this
    · have := hne (⌊x⌋ + 1)
      push_cast at this
      rw [abs_of_neg (by linarith [Int.lt_floor_add_one x])] at this
      rw [← Int.self_sub_floor]
      linarith
  have hE₁ : E (x, y) ∈ O₁ := by
    have := hball (show dist y 0 < r by
      rw [Real.dist_eq, sub_zero]; exact hy.trans_le (min_le_left _ _)) _ hxI
    rwa [← hE.apply_add_int (Int.fract x) y ⌊x⌋, Int.fract_add_floor] at this
  exact disjoint_left.1 hO hE₁ (h ▸ hw₂O ⟨(u, v), hv.trans_le (min_le_right _ _), rfl⟩)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A band with its core reversed is a band. -/
theorem isAnnularBand_reverse {d : ℝ × ℝ → F} (hd : IsAnnularBand (𝓡 2) d) :
    IsAnnularBand (𝓡 2) fun q : ℝ × ℝ ↦ d (-q.1, q.2) := by
  refine ⟨hd.contMDiff.comp (contDiff_fst.neg.prodMk contDiff_snd).contMDiff, fun x s ↦ ?_,
    fun a b hab ↦ ?_, fun q ↦ ?_⟩
  · change d (-(x + 1), s) = d (-x, s)
    rw [← hd.periodic (-(x + 1)) s]
    congr 2
    ring
  · obtain ⟨h₂, m, hm⟩ := hd.injective_mod _ _ hab
    exact ⟨h₂, -m, by push_cast; linarith [show -b.1 = -a.1 + m from hm]⟩
  · set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    change Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (d ∘ L) q)
    rw [mfderiv_comp q ((hd.contMDiff _).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    exact (hd.bijective_mfderiv _).comp L.bijective

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
  [T2Space F] in
/-- Crossed bands turned over, the heights of the first and the core of the second, meet in the
same square. -/
theorem bandStrip_inter_turnOver {e d : ℝ × ℝ → F}
    (hstrip : bandStrip e ∩ bandStrip d = d '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1)) :
    bandStrip (fun q : ℝ × ℝ ↦ e (q.1, -q.2)) ∩ bandStrip (fun q : ℝ × ℝ ↦ d (-q.1, q.2)) =
      (fun q : ℝ × ℝ ↦ d (-q.1, q.2)) '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1) := by
  have hsym : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → -q.2 ∈ Icc (-1 : ℝ) 1 := fun q hq ↦
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have e₁ : bandStrip (fun q : ℝ × ℝ ↦ e (q.1, -q.2)) = bandStrip e := by
    refine Subset.antisymm (fun z ↦ ?_) fun z ↦ ?_ <;> rintro ⟨q, ⟨-, hq⟩, rfl⟩
    · exact ⟨(q.1, -q.2), ⟨mem_univ _, hsym q hq⟩, rfl⟩
    · exact ⟨(q.1, -q.2), ⟨mem_univ _, hsym q hq⟩, by simp⟩
  have e₂ : bandStrip (fun q : ℝ × ℝ ↦ d (-q.1, q.2)) = bandStrip d := by
    refine Subset.antisymm (fun z ↦ ?_) fun z ↦ ?_ <;> rintro ⟨q, ⟨-, hq⟩, rfl⟩
    · exact ⟨(-q.1, q.2), ⟨mem_univ _, hq⟩, rfl⟩
    · exact ⟨(-q.1, q.2), ⟨mem_univ _, hq⟩, by simp⟩
  rw [e₁, e₂, hstrip]
  refine Subset.antisymm (fun z ↦ ?_) fun z ↦ ?_ <;> rintro ⟨q, ⟨hu, hq⟩, rfl⟩
  · exact ⟨(-q.1, q.2), ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hq⟩, by simp⟩
  · exact ⟨(-q.1, q.2), ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hq⟩, rfl⟩

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Bands reparametrised by an odd squeeze of both coordinates, of strips which near their crossing
are each other with exchanged coordinates, meet in the square about the crossing alone. -/
theorem bandStrip_inter_eq_square {E E' : ℝ × ℝ → F} {w w' δ η θ : ℝ} {p h : ℝ → ℝ}
    (hE : IsBandOn (EuclideanSpace ℝ (Fin 2)) E w)
    (hE' : IsBandOn (EuclideanSpace ℝ (Fin 2)) E' w') (hη0 : η ≤ δ) (hη1 : η ≤ w')
    (hswap : ∀ x y, |x| < δ → |y| < δ → E' (x, y) = E (y, x))
    (hnear : ∀ x y u v : ℝ, |y| < θ → |v| < θ → E (x, y) = E' (u, v) → ∃ m : ℤ, |x - m| < η)
    (hsmall : ∀ x, |x| ≤ 1 / 3 → |p x| < min (min w w') (min η θ))
    (hh4 : ∀ s, |s| ≤ 1 → h s = s / 4)
    (hde : ∀ u t, |u| ≤ 1 / 4 → |t| ≤ 1 →
      E' (p u, -p (h t)) = E (p (-t / 4), p (h (4 * u)))) :
    bandStrip (fun q : ℝ × ℝ ↦ E (p q.1, p (h q.2))) ∩
        bandStrip (fun q : ℝ × ℝ ↦ E' (p q.1, -p (h q.2))) =
      (fun q : ℝ × ℝ ↦ E' (p q.1, -p (h q.2))) '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1) := by
  set e : ℝ × ℝ → F := fun q ↦ E (p q.1, p (h q.2)) with hedef
  set d : ℝ × ℝ → F := fun q ↦ E' (p q.1, -p (h q.2)) with hddef
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩, ⟨u, t⟩, ⟨-, ht'⟩, hz⟩
    have hs' : |s / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_le.2 ⟨hs.1, hs.2⟩]
    have ht'' : |t / 4| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [abs_le.2 ⟨ht'.1, ht'.2⟩]
    simp only [hedef, hddef, hh4 s (abs_le.2 hs), hh4 t (abs_le.2 ht')] at hz
    set X := p x
    set Y := p (s / 4)
    set V := -p (t / 4)
    have hY : |Y| < min (min w w') (min η θ) := hsmall _ (by linarith)
    have hV : |V| < min (min w w') (min η θ) := by
      rw [abs_neg]; exact hsmall _ (by linarith)
    have hθ' : ∀ {r}, |r| < min (min w w') (min η θ) → |r| < θ := fun h ↦
      h.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hη' : ∀ {r}, |r| < min (min w w') (min η θ) → |r| < η := fun h ↦
      h.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    obtain ⟨m, hm⟩ := hnear X Y (p u) V (hθ' hY) (hθ' hV) hz.symm
    have hsw : E (X, Y) = E' (Y, X - m) := by
      rw [hswap Y (X - m) ((hη' hY).trans_le hη0) (hm.trans_le hη0)]
      conv_lhs => rw [show X = X - m + (m : ℤ) by simp]
      rw [hE.apply_add_int]
    obtain ⟨hVX, k, hk⟩ := hE'.injective_mod (Y, X - m) (hm.trans_le hη1) (p u, V)
      ((hη' hV).trans_le hη1) (hsw.symm.trans hz.symm)
    refine ⟨(s / 4, t), ⟨abs_le.1 hs', ht'⟩, ?_⟩
    simp only [hedef, hddef, hh4 s (abs_le.2 hs), hh4 t (abs_le.2 ht')]
    rw [hsw]
    exact congrArg E' (Prod.ext rfl hVX.symm)
  · rintro _ ⟨⟨u, t⟩, ⟨hu, ht'⟩, rfl⟩
    refine ⟨⟨(-t / 4, 4 * u), ⟨mem_univ _, by constructor <;> linarith [hu.1, hu.2]⟩, ?_⟩,
      (u, t), ⟨mem_univ _, ht'⟩, rfl⟩
    exact (hde u t (abs_le.2 hu) (abs_le.2 ht')).symm

/-- Two curves crossing once are the cores of crossed bands in any open set which holds them, the
first band positive for a coframing. -/
theorem exists_crossed_bands (o : ManifoldOrientation (𝓡 2) F)
    {Θ : TangentBundle (𝓡 2) F → ℂ} (hΘ : IsCoframing Θ) {N : Set F} (hN : IsOpen N)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h1 : (a.range ∩ b.range).ncard = 1) (haN : a.range ⊆ N) (hbN : b.range ⊆ N) :
    ∃ e d : ℝ × ℝ → F, IsAnnularBand (𝓡 2) e ∧ IsAnnularBand (𝓡 2) d ∧
      range e ⊆ N ∧ range d ⊆ N ∧
      range (fun x ↦ e (x, 0)) = a.range ∧ range (fun x ↦ d (x, 0)) = b.range ∧
      (∀ u t, |u| ≤ 1 / 4 → |t| ≤ 1 → d (u, t) = e (-t / 4, 4 * u)) ∧
      bandStrip e ∩ bandStrip d = d '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1) ∧
      ∀ x, IsPositiveFor Θ (bandVector e (x, (1, 0))) (bandVector e (x, (0, 1))) := by
  obtain ⟨a', b', hra, hrb, h0, ht', hone⟩ := exists_shift_crossing ht h1
  rw [← hra] at haN ⊢
  rw [← hrb] at hbN ⊢
  obtain ⟨E, w, hEs, hE, hEcore, hEN⟩ := exists_isFibredBand o h0.symm
    (fun s t h ↦ by rw [Set.pair_comm]; exact ht' t s h.symm)
    (fun s t h ↦ (hone t s h.symm).2) hN haN
  obtain ⟨E', w', δ, hδ, hE', hE'core, hE'N, hswap⟩ := exists_isFibredBand_swap o hEs hE hEcore
    (fun s t h ↦ (hone s t h).1) hN hbN
  have hw := hE.band.pos
  have hw' := hE'.band.pos
  obtain ⟨η, hη, hη0, hη1, hη2⟩ : ∃ η, 0 < η ∧ η ≤ δ ∧ η ≤ w' ∧ η < 1 / 2 :=
    ⟨min (min δ w') (1 / 4), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans_lt (by norm_num)⟩
  -- thin strips meet only near the crossing
  obtain ⟨θ, hθ, hnear⟩ := exists_thin_strips_meet_near hEs hE.band hE'.band hEcore hE'core
    (fun s t h ↦ (hone s t h).1) hη
  obtain ⟨p, hp, hp', hp1, hpodd, hpε⟩ := exists_squeezing_parameter
    (show 0 < min (min w w') (min η θ) by positivity)
  obtain ⟨h, hh, hh', hhlt, hh4, hhodd⟩ := exists_height_profile
  have hpm : StrictMono p := strictMono_of_deriv_pos hp'
  have hp0 : p 0 = 0 := by
    have := hpodd 0
    simp at this
    linarith
  have hpabs : ∀ x c, |x| ≤ c → |p x| ≤ p c := fun x c hx ↦ abs_le.2
    ⟨by rw [← hpodd]; exact hpm.monotone (abs_le.1 hx).1, hpm.monotone (abs_le.1 hx).2⟩
  have hsmall : ∀ x, |x| ≤ 1 / 3 → |p x| < min (min w w') (min η θ) := fun x hx ↦
    (hpabs x _ hx).trans_lt hpε
  have hph : ContDiff ℝ ∞ fun s ↦ p (h s) := hp.comp hh
  have hph' : ∀ s, 0 < deriv (fun s ↦ p (h s)) s := fun s ↦ by
    rw [show (fun s ↦ p (h s)) = p ∘ h from rfl,
      deriv_comp s (hp.differentiable (by simp) _) (hh.differentiable (by simp) _)]
    exact mul_pos (hp' _) (hh' _)
  have hnph : ∀ s, deriv (fun s ↦ -p (h s)) s ≠ 0 := fun s ↦ by
    rw [deriv.fun_neg]
    exact neg_ne_zero.2 (hph' s).ne'
  obtain ⟨he, heN⟩ := isAnnularBand_reparametrise hE.band hp (fun x ↦ (hp' x).ne') hp1
    hpm.injective hph (fun s ↦ (hph' s).ne')
    (fun s ↦ (hsmall _ (hhlt s).le).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (strictMono_of_deriv_pos hph').injective
  obtain ⟨hd, hdN⟩ := isAnnularBand_reparametrise hE'.band hp (fun x ↦ (hp' x).ne') hp1
    hpm.injective hph.neg hnph
    (fun s ↦ by
      rw [abs_neg]
      exact (hsmall _ (hhlt s).le).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (neg_injective.comp (strictMono_of_deriv_pos hph').injective)
  set e : ℝ × ℝ → F := fun q ↦ E (p q.1, p (h q.2)) with hedef
  set d : ℝ × ℝ → F := fun q ↦ E' (p q.1, -p (h q.2)) with hddef
  have hsurj : Surjective p :=
    hp.continuous.surjective (hpm.monotone.tendsto_atTop_atTop fun x ↦ ?_)
      (hpm.monotone.tendsto_atBot_atBot fun x ↦ ?_)
  rotate_left
  · refine ⟨(⌈x - p 0⌉ : ℝ), ?_⟩
    have := apply_add_intCast_of_apply_add_one hp1 0 ⌈x - p 0⌉
    rw [zero_add] at this
    linarith [Int.le_ceil (x - p 0)]
  · refine ⟨(⌊x - p 0⌋ : ℝ), ?_⟩
    have := apply_add_intCast_of_apply_add_one hp1 0 ⌊x - p 0⌋
    rw [zero_add] at this
    linarith [Int.floor_le (x - p 0)]
  have hh0 : h 0 = 0 := by rw [hh4 0 (by simp)]; ring
  have hcoree : range (fun x ↦ e (x, 0)) = a'.range := by
    simp only [hedef, hh0, hp0, hEcore]
    exact hsurj.range_comp a'.toFun
  have hcored : range (fun x ↦ d (x, 0)) = b'.range := by
    simp only [hddef, hh0, hp0, neg_zero, hE'core]
    exact hsurj.range_comp b'.toFun
  have hde : ∀ u t, |u| ≤ 1 / 4 → |t| ≤ 1 → d (u, t) = e (-t / 4, 4 * u) := fun u t hu ht' ↦ by
    have h4 : |4 * u| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    simp only [hedef, hddef, hh4 t ht', hh4 _ h4]
    rw [show 4 * u / 4 = u by ring, show -t / 4 = -(t / 4) by ring, hpodd]
    have hu' := (hsmall u (by linarith)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht'' := (hsmall (t / 4) (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [abs_nonneg t])).trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    exact hswap _ _ (hu'.trans_le hη0) (by rw [abs_neg]; exact ht''.trans_le hη0)
  have hstrip : bandStrip e ∩ bandStrip d = d '' (Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-1) 1) :=
    bandStrip_inter_eq_square hE.band hE'.band hη0 hη1 hswap hnear hsmall hh4 hde
  rcases isPositiveFor_or_flip hΘ he with hpos | hneg
  · exact ⟨e, d, he, hd, heN.trans hEN, hdN.trans hE'N, hcoree, hcored, hde, hstrip, hpos⟩
  -- otherwise turn both bands over
  refine ⟨fun q ↦ e (q.1, -q.2), fun q ↦ d (-q.1, q.2), he.flip, isAnnularBand_reverse hd,
    (range_comp_subset_range _ e).trans (heN.trans hEN),
    (range_comp_subset_range _ d).trans (hdN.trans hE'N), by simpa only [neg_zero] using hcoree,
    ?_, fun u t hu ht' ↦ ?_, ?_, hneg⟩
  · exact (neg_surjective.range_comp fun x ↦ d (x, 0)).trans hcored
  · simp only [hde (-u) t (by rwa [abs_neg]) ht', mul_neg]
  · exact bandStrip_inter_turnOver hstrip

end CobordismLow
