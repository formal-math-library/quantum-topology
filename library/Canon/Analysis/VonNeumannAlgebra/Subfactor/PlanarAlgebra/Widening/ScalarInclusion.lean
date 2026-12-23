import Canon.Analysis.VonNeumannAlgebra.Subfactor.PlanarAlgebra
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv


noncomputable section

namespace PlanarAlgebra.LabelledPictureWidening

open Set Filter Topology Function VonNeumannAlgebra
open Complex (I)
open scoped ContDiff


def traceCentre : ℂ := ⟨1 / 2, 1 / 2⟩

def traceLoop (t : ℝ) : ℂ := traceCentre + Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) / 4

lemma norm_traceLoop_sub (t : ℝ) : ‖traceLoop t - traceCentre‖ = 1 / 4 := by
  rw [traceLoop, add_sub_cancel_left, norm_div, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma hasDerivAt_traceLoop (t : ℝ) : HasDerivAt traceLoop
    (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) * (((2 * Real.pi : ℝ) : ℂ) * I) / 4) t := by
  have h1 : HasDerivAt (fun u : ℝ => ((2 * Real.pi * u : ℝ) : ℂ)) ((2 * Real.pi : ℝ) : ℂ) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp
  exact (((h1.mul_const I).cexp).div_const 4).const_add traceCentre

lemma contDiff_traceLoop : ContDiff ℝ ∞ traceLoop := by
  exact contDiff_const.add ((((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp).div_const 4)

lemma deriv_traceLoop_ne_zero (t : ℝ) : deriv traceLoop t ≠ 0 := by
  rw [(hasDerivAt_traceLoop t).deriv]
  simp [Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero]

lemma image_traceLoop : traceLoop '' Icc 0 1 = {z | ‖z - traceCentre‖ = 1 / 4} := by
  ext z
  constructor
  · rintro ⟨t, -, rfl⟩
    exact norm_traceLoop_sub t
  · intro hz
    have hz' : ‖z - traceCentre‖ = 1 / 4 := hz
    set θ := (z - traceCentre).arg
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
    rw [zero_add] at hmem
    refine ⟨toIcoMod Real.two_pi_pos 0 θ / (2 * Real.pi),
      ⟨div_nonneg hmem.1 Real.two_pi_pos.le, (div_le_one Real.two_pi_pos).2 hmem.2.le⟩, ?_⟩
    have e1 : 2 * Real.pi * (toIcoMod Real.two_pi_pos 0 θ / (2 * Real.pi)) =
        toIcoMod Real.two_pi_pos 0 θ := by
      field_simp
    have e2 : Complex.exp (((toIcoMod Real.two_pi_pos 0 θ : ℝ) : ℂ) * I) =
        Complex.exp ((θ : ℂ) * I) := by
      rw [← self_sub_toIcoDiv_zsmul, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
      push_cast [zsmul_eq_mul]
      ring
    have e3 := Complex.norm_mul_exp_arg_mul_I (z - traceCentre)
    rw [hz'] at e3
    have e4 : Complex.exp ((θ : ℂ) * I) / 4 = z - traceCentre := by
      rw [← e3]
      push_cast
      ring
    rw [traceLoop, e1, e2, e4]
    ring

lemma mem_square_of_norm_lt {z : ℂ} (h : ‖z - traceCentre‖ < 1 / 2) :
    z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 := by
  have h1 := (Complex.abs_re_le_norm (z - traceCentre)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - traceCentre)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, traceCentre] at h1 h2
  rw [abs_lt] at h1 h2
  exact Complex.mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma isPreconnected_annulus :
    IsPreconnected {z : ℂ | 1 / 4 < ‖z - traceCentre‖ ∧ ‖z - traceCentre‖ < 1 / 2} := by
  have e : {z : ℂ | 1 / 4 < ‖z - traceCentre‖ ∧ ‖z - traceCentre‖ < 1 / 2} =
      (fun p : ℝ × ℝ => traceCentre + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I)) ''
        (Ioo (1 / 4) (1 / 2) ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(‖z - traceCentre‖, (z - traceCentre).arg), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
    · rintro ⟨p, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hn : ‖traceCentre + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * I) - traceCentre‖ = p.1 := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨hn ▸ h1, hn ▸ h2⟩
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

lemma mem_annulus {z : ℂ} (h1 : 1 / 4 < |(z - traceCentre).re|)
    (h2 : |(z - traceCentre).re| + |(z - traceCentre).im| < 1 / 2) :
    z ∈ {z : ℂ | 1 / 4 < ‖z - traceCentre‖ ∧ ‖z - traceCentre‖ < 1 / 2} :=
  ⟨h1.trans_le (Complex.abs_re_le_norm _), (Complex.norm_le_abs_re_add_abs_im _).trans_lt h2⟩

lemma mem_annulus' {z : ℂ} (h1 : 1 / 4 < |(z - traceCentre).im|)
    (h2 : |(z - traceCentre).re| + |(z - traceCentre).im| < 1 / 2) :
    z ∈ {z : ℂ | 1 / 4 < ‖z - traceCentre‖ ∧ ‖z - traceCentre‖ < 1 / 2} :=
  ⟨h1.trans_le (Complex.abs_im_le_norm _), (Complex.norm_le_abs_re_add_abs_im _).trans_lt h2⟩

lemma isPreconnected_outer :
    IsPreconnected (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 ∩ {z | 1 / 4 < ‖z - traceCentre‖}) := by
  have hSq : Convex ℝ (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imLm)
  set Sq := Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1
  set A := {z : ℂ | 1 / 4 < ‖z - traceCentre‖ ∧ ‖z - traceCentre‖ < 1 / 2}
  set L := Sq ∩ Complex.reLm ⁻¹' Iio (1 / 4)
  set R := Sq ∩ Complex.reLm ⁻¹' Ioi (3 / 4)
  set D := Sq ∩ Complex.imLm ⁻¹' Iio (1 / 4)
  set U := Sq ∩ Complex.imLm ⁻¹' Ioi (3 / 4)
  have hL := (hSq.inter ((convex_Iio (1 / 4 : ℝ)).linear_preimage Complex.reLm)).isPreconnected
  have hR := (hSq.inter ((convex_Ioi (3 / 4 : ℝ)).linear_preimage Complex.reLm)).isPreconnected
  have hD := (hSq.inter ((convex_Iio (1 / 4 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have hU := (hSq.inter ((convex_Ioi (3 / 4 : ℝ)).linear_preimage Complex.imLm)).isPreconnected
  have sq : ∀ x y : ℝ, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → (⟨x, y⟩ : ℂ) ∈ Sq :=
    fun x y hx hy => Complex.mem_reProdIm.2 ⟨hx, hy⟩
  have e : Sq ∩ {z | 1 / 4 < ‖z - traceCentre‖} = A ∪ L ∪ R ∪ D ∪ U := by
    ext z
    simp only [mem_union, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage, Complex.reLm_coe,
      Complex.imLm_coe, mem_Iio, mem_Ioi, A, L, R, D, U]
    have hre := Complex.abs_re_le_norm (z - traceCentre)
    have him := Complex.abs_im_le_norm (z - traceCentre)
    simp only [Complex.sub_re, Complex.sub_im, traceCentre] at hre him
    constructor
    · rintro ⟨hz, h⟩
      by_cases h2 : ‖z - traceCentre‖ < 1 / 2
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h, h2⟩)))
      · push Not at h2
        have hsq : ‖z - traceCentre‖ ^ 2 = (z.re - 1 / 2) ^ 2 + (z.im - 1 / 2) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, traceCentre]
          ring
        by_contra hc
        simp only [not_or, not_and, not_lt] at hc
        have a1 := hc.1.1.1.2 hz
        have a2 := hc.1.1.2 hz
        have a3 := hc.1.2 hz
        have a4 := hc.2 hz
        nlinarith
    · rintro ((((⟨h1, h2⟩ | ⟨hz, h⟩) | ⟨hz, h⟩) | ⟨hz, h⟩) | ⟨hz, h⟩)
      · exact ⟨mem_square_of_norm_lt h2, h1⟩
      all_goals refine ⟨hz, ?_⟩
      · exact lt_of_lt_of_le (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) hre
      · exact lt_of_lt_of_le (by rw [abs_of_pos (by linarith)]; linarith) hre
      · exact lt_of_lt_of_le (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) him
      · exact lt_of_lt_of_le (by rw [abs_of_pos (by linarith)]; linarith) him
  rw [e]
  have hA := isPreconnected_annulus
  refine IsPreconnected.union (⟨1 / 2, 4 / 5⟩ : ℂ) ?_ ?_ ?_ hU
  · refine Or.inl (Or.inl (Or.inl (mem_annulus' ?_ ?_)))
    all_goals simp only [Complex.sub_re, Complex.sub_im, traceCentre]; norm_num [abs_of_pos]
  · exact ⟨sq _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, by
      simp only [mem_preimage, Complex.imLm_coe]; norm_num⟩
  refine IsPreconnected.union (⟨1 / 2, 1 / 5⟩ : ℂ) ?_ ?_ ?_ hD
  · refine Or.inl (Or.inl (mem_annulus' ?_ ?_))
    all_goals simp only [Complex.sub_re, Complex.sub_im, traceCentre]; norm_num [abs_of_neg]
  · exact ⟨sq _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, by
      simp only [mem_preimage, Complex.imLm_coe]; norm_num⟩
  refine IsPreconnected.union (⟨4 / 5, 1 / 2⟩ : ℂ) ?_ ?_ ?_ hR
  · refine Or.inl (mem_annulus ?_ ?_)
    all_goals simp only [Complex.sub_re, Complex.sub_im, traceCentre]; norm_num [abs_of_pos]
  · exact ⟨sq _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, by
      simp only [mem_preimage, Complex.reLm_coe]; norm_num⟩
  refine IsPreconnected.union (⟨1 / 5, 1 / 2⟩ : ℂ) ?_ ?_ hA hL
  · refine mem_annulus ?_ ?_
    all_goals simp only [Complex.sub_re, Complex.sub_im, traceCentre]; norm_num [abs_of_neg]
  · exact ⟨sq _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩, by
      simp only [mem_preimage, Complex.reLm_coe]; norm_num⟩

lemma traceRegions_eq :
    Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, traceLoop '' Icc 0 1 =
      Metric.ball traceCentre (1 / 4) ∪
        (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 ∩ {z | 1 / 4 < ‖z - traceCentre‖}) := by
  rw [iUnion_const, image_traceLoop]
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_union, Metric.mem_ball, dist_eq_norm,
    mem_inter_iff]
  constructor
  · rintro ⟨hz, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  · rintro (h | ⟨hz, h⟩)
    · exact ⟨mem_square_of_norm_lt (by linarith), h.ne⟩
    · exact ⟨hz, h.ne'⟩

lemma traceRegions_alternate :
    ∀ x ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, traceLoop '' Icc 0 1,
    ∀ y ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, traceLoop '' Icc 0 1,
    connectedComponentIn (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, traceLoop '' Icc 0 1) x ≠
      connectedComponentIn (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0,
        traceLoop '' Icc 0 1) y →
    (x ∈ Metric.ball traceCentre (1 / 4) ↔ y ∉ Metric.ball traceCentre (1 / 4)) := by
  intro x hx y hy hne
  rw [traceRegions_eq] at hx hy hne
  have hball : IsPreconnected (Metric.ball traceCentre (1 / 4)) :=
    (convex_ball _ _).isPreconnected
  have hnb : ∀ z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 ∩ {z | 1 / 4 < ‖z - traceCentre‖},
      z ∉ Metric.ball traceCentre (1 / 4) := by
    rintro z ⟨-, hz⟩ hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    exact absurd (hz.trans hb) (lt_irrefl _)
  have same : ∀ S : Set ℂ, IsPreconnected S → x ∈ S → y ∈ S →
      S ⊆ Metric.ball traceCentre (1 / 4) ∪
        (Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 ∩ {z | 1 / 4 < ‖z - traceCentre‖}) → False :=
    fun S hS hxS hyS hsub => hne (connectedComponentIn_eq (hS.subset_connectedComponentIn hxS
      hsub hyS))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (same _ hball hx hy subset_union_left).elim
  · exact iff_of_true hx (hnb y hy)
  · exact iff_of_false (hnb x hx) (not_not.2 hy)
  · exact (same _ isPreconnected_outer hx hy subset_union_right).elim

lemma traceLoop_add_one (t : ℝ) : traceLoop (t + 1) = traceLoop t := by
  have e : (((2 * Real.pi * (t + 1) : ℝ)) : ℂ) * I =
      ((2 * Real.pi * t : ℝ) : ℂ) * I + 2 * Real.pi * I := by
    push_cast
    ring
  rw [traceLoop, traceLoop, e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma exists_int_of_traceLoop_eq {s t : ℝ} (h : traceLoop s = traceLoop t) :
    ∃ n : ℤ, s = t + n := by
  have h' : Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I) := by
    simpa [traceLoop] using h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_pos
  refine ⟨n, ?_⟩
  have h2 : (s - t - n) * (2 * Real.pi) = 0 := by linarith
  have := (mul_eq_zero.1 h2).resolve_right (by positivity)
  linarith

def capLoop (t : ℝ) : ℂ := traceLoop (t - 1 / 4)

lemma capLoop_one : capLoop 1 = capLoop 0 := by
  rw [capLoop, capLoop, ← traceLoop_add_one (0 - 1 / 4)]
  norm_num

lemma capLoop_zero : capLoop 0 = ⟨1 / 2, 1 / 4⟩ := by
  have e : 2 * Real.pi * (0 - 1 / 4) = -(Real.pi / 2) := by ring
  apply Complex.ext <;>
    simp only [capLoop, traceLoop, traceCentre, e, Complex.add_re, Complex.add_im,
      Complex.div_re, Complex.div_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two] <;> norm_num

lemma contDiff_capLoop : ContDiff ℝ ∞ capLoop :=
  contDiff_traceLoop.comp (contDiff_id.sub contDiff_const)

lemma deriv_capLoop_ne_zero (t : ℝ) : deriv capLoop t ≠ 0 := by
  have h := HasDerivAt.comp_sub_const t (1 / 4) (hasDerivAt_traceLoop (t - 1 / 4))
  rw [show capLoop = fun x => traceLoop (x - 1 / 4) from rfl, h.deriv,
    ← (hasDerivAt_traceLoop _).deriv]
  exact deriv_traceLoop_ne_zero _

lemma capLoop_eq_capLoop {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : capLoop s = capLoop t) : s = t ∨ (s = 0 ∧ t = 1) := by
  obtain ⟨n, hn⟩ := exists_int_of_traceLoop_eq h
  have h1 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : -1 ≤ (n : ℝ) := by linarith [hs.1, ht.2]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 ≤ n := by exact_mod_cast h2
  rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl
  · left; simp at hn; linarith
  · right; simp at hn; constructor <;> linarith [hs.1, ht.2]

lemma injOn_capLoop : InjOn capLoop (Ico 0 1) := fun s hs t ht h =>
  (capLoop_eq_capLoop hs (Ico_subset_Icc_self ht) h).resolve_right fun h' => by
    linarith [ht.2, h'.2]

lemma image_capLoop : capLoop '' Icc 0 1 = traceLoop '' Icc 0 1 := by
  rw [image_traceLoop]
  ext z
  constructor
  · rintro ⟨t, -, rfl⟩
    exact norm_traceLoop_sub _
  · intro hz
    rw [← image_traceLoop] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    by_cases h : s ≤ 3 / 4
    · exact ⟨s + 1 / 4, ⟨by linarith [hs.1], by linarith⟩, by rw [capLoop]; ring_nf⟩
    · refine ⟨s - 3 / 4, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
      rw [capLoop, ← traceLoop_add_one]
      ring_nf

lemma capLoop_im (u : ℝ) : (capLoop u).im = 1 / 2 - Real.cos (2 * Real.pi * u) / 4 := by
  simp only [capLoop, traceLoop, traceCentre, Complex.add_im, Complex.div_im]
  rw [Complex.exp_ofReal_mul_I_im]
  norm_num
  rw [show 2 * Real.pi * (u - 1 / 4) = 2 * Real.pi * u - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two]
  ring

lemma hasDerivAt_capLoop_im (u : ℝ) :
    HasDerivAt (fun u => (capLoop u).im) (Real.pi / 2 * Real.sin (2 * Real.pi * u)) u := by
  have h := ((((hasDerivAt_id u).const_mul (2 * Real.pi)).cos).div_const 4).const_sub (1 / 2)
  rw [show (fun u => (capLoop u).im) = fun u => 1 / 2 - Real.cos (2 * Real.pi * id u) / 4 from
    funext capLoop_im]
  exact h.congr_deriv (by simp only [id]; ring)

lemma deriv_capLoop_im :
    deriv (fun u => (capLoop u).im) = fun u => Real.pi / 2 * Real.sin (2 * Real.pi * u) :=
  funext fun u => (hasDerivAt_capLoop_im u).deriv

lemma deriv_deriv_capLoop_im (u : ℝ) :
    deriv (deriv fun u => (capLoop u).im) u = Real.pi ^ 2 * Real.cos (2 * Real.pi * u) := by
  rw [deriv_capLoop_im]
  have h := (((hasDerivAt_id u).const_mul (2 * Real.pi)).sin).const_mul (Real.pi / 2)
  rw [show (fun u => Real.pi / 2 * Real.sin (2 * Real.pi * u)) =
    fun u => Real.pi / 2 * Real.sin (2 * Real.pi * id u) from rfl, h.deriv]
  simp only [id]
  ring

def capPicture : KPicture 0 where
  m := 1
  l := 0
  curve _ := capLoop
  smooth _ := contDiff_capLoop
  regular _ := deriv_capLoop_ne_zero
  injOn_arc _ := injOn_capLoop
  periodic c := c.elim0
  injOn_loop c := c.elim0
  cusps := {capLoop 0}
  cusps_sub := by
    rw [Finset.coe_singleton, singleton_subset_iff]
    exact mem_square_of_norm_lt (by rw [capLoop, norm_traceLoop_sub]; norm_num)
  marks := ∅
  card_marks := rfl
  marks_sub := by simp
  inner s t ht := by
    rcases s with a | c
    · have ht' : t ∈ Ioo 0 1 := by simpa using ht
      refine ⟨mem_square_of_norm_lt (by rw [capLoop, norm_traceLoop_sub]; norm_num), fun h => ?_⟩
      rw [Finset.coe_singleton, mem_singleton_iff] at h
      rcases capLoop_eq_capLoop ⟨ht'.1.le, ht'.2⟩ ⟨le_rfl, zero_le_one⟩ h with h | h
      · exact ht'.1.ne' h
      · exact ht'.1.ne' h.1
    · exact c.elim0
  meet := by
    rintro (a | a) (b | b) h
    · exact (h (congrArg _ (Subsingleton.elim a b))).elim
    · exact b.elim0
    · exact a.elim0
    · exact a.elim0
  ends a b := Or.inl (by cases b <;> simp [capLoop_one])
  ends_marks x hx := by simp at hx
  valence c hc := ⟨0, by
    rw [Finset.mem_singleton] at hc
    subst hc
    have h : ∀ e : Fin 1 × Bool, capLoop (bif e.2 then 1 else 0) = capLoop 0 := by
      rintro ⟨_, _ | _⟩ <;> simp [capLoop_one]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card]
    rfl⟩
  regions := Ioo 0 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, traceLoop '' Icc 0 1
  regions_eq := by
    show _ = Ioo (0 : ℝ) 1 ×ℂ Ioo 0 1 \ ⋃ _ : Fin 1 ⊕ Fin 0, capLoop '' Icc 0 1
    rw [image_capLoop]
  black := Metric.ball traceCentre (1 / 4)
  black_sub := by
    rw [traceRegions_eq]
    exact subset_union_left
  black_union x hx := by
    rw [traceRegions_eq]
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union
      (v := (Metric.closedBall traceCentre (1 / 4))ᶜ) Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl
      (disjoint_compl_right_iff_subset.2 Metric.ball_subset_closedBall) ?_
      ⟨x, mem_connectedComponentIn (subset_union_left hx), hx⟩
    refine (connectedComponentIn_subset _ _).trans (union_subset_union_right _ ?_)
    rintro z ⟨-, hz⟩ hz'
    rw [Metric.mem_closedBall, dist_eq_norm] at hz'
    exact absurd (hz.trans_le hz') (lt_irrefl _)
  alternate x hx y hy hne _ := traceRegions_alternate x hx y hy hne
  left_white := ⟨1 / 4, by norm_num, fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := (Complex.abs_re_le_norm (z - traceCentre)).trans_lt hz
    simp only [Complex.sub_re, traceCentre] at h
    rw [abs_lt] at h
    linarith⟩

lemma mem_capPicture_support {w : ℂ} (hw : w ∈ capPicture.support) :
    ‖w - traceCentre‖ = 1 / 4 := by
  obtain ⟨s, hs⟩ := mem_iUnion.1 hw
  change w ∈ capLoop '' Icc 0 1 at hs
  rw [image_capLoop, image_traceLoop] at hs
  exact hs

lemma capPicture_criticalPoints_subset : capPicture.criticalPoints ⊆ {capLoop (1 / 2)} := by
  rintro z ⟨s, t, ht, hd, rfl⟩
  rcases s with a | c
  · have ht' : t ∈ Ioo 0 1 := by simpa using ht
    change deriv (fun u => (capLoop u).im) t = 0 at hd
    rw [deriv_capLoop_im] at hd
    have hpi := Real.pi_pos
    have hsin : Real.sin (2 * Real.pi * t - Real.pi) = 0 := by
      rw [Real.sin_sub_pi, neg_eq_zero]
      exact (mul_eq_zero.1 hd).resolve_left (by positivity)
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [ht'.1]) (by nlinarith [ht'.2])] at hsin
    have : t = 1 / 2 := by
      have h2 : (2 * t - 1) * Real.pi = 0 := by linarith
      have := (mul_eq_zero.1 h2).resolve_right hpi.ne'
      linarith
    subst this
    rfl
  · exact c.elim0

theorem capPicture_isStandard : capPicture.IsStandard := by
  have hc0 : ∀ c ∈ capPicture.cusps, c = capLoop 0 := fun c hc => Finset.mem_singleton.1 hc
  have him0 : (capLoop 0).im = 1 / 4 := by rw [capLoop_zero]
  have him1 : (capLoop (1 / 2)).im = 3 / 4 := by
    rw [capLoop_im, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num
  refine ⟨fun c hc => ⟨⟨hc, ?_⟩, ?_⟩, fun s t _ hd => ?_, ?_, ?_⟩
  · rw [hc0 c hc]
    refine eventually_nhdsWithin_of_forall fun w hw hS => ?_
    have hn := mem_capPicture_support hS
    rw [him0]
    by_contra hle
    push Not at hle
    have hsq : ‖w - traceCentre‖ ^ 2 = (w.re - 1 / 2) ^ 2 + (w.im - 1 / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, traceCentre]
      ring
    rw [hn] at hsq
    have hre : w.re = 1 / 2 := by nlinarith
    have hwim : w.im = 1 / 4 := by nlinarith
    exact hw (mem_singleton_iff.2 (by rw [capLoop_zero]; exact Complex.ext hre hwim))
  · rw [hc0 c hc, capLoop_zero]
    refine eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) hb => ?_
    change _ ∈ Metric.ball traceCentre (1 / 4) at hb
    rw [Metric.mem_ball, dist_eq_norm] at hb
    have h := (Complex.abs_im_le_norm _).trans_lt hb
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, traceCentre] at h
    rw [abs_lt] at h
    linarith [h.1]
  · change deriv (fun u => (capLoop u).im) t = 0 at hd
    change deriv (deriv fun u => (capLoop u).im) t ≠ 0
    rw [deriv_capLoop_im] at hd
    rw [deriv_deriv_capLoop_im]
    have hpi := Real.pi_pos
    have hs : Real.sin (2 * Real.pi * t) = 0 := (mul_eq_zero.1 hd).resolve_left (by positivity)
    have hc : Real.cos (2 * Real.pi * t) ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hs, hc] at this
      norm_num at this
    exact mul_ne_zero (by positivity) hc
  · exact (finite_singleton _).subset capPicture_criticalPoints_subset
  · have hsub : ↑capPicture.cusps ∪ capPicture.criticalPoints ⊆ {capLoop 0, capLoop (1 / 2)} := by
      rintro z (hz | hz)
      · exact Or.inl (hc0 z hz)
      · exact Or.inr (capPicture_criticalPoints_subset hz)
    refine InjOn.mono hsub ?_
    rintro x (rfl | rfl) y (rfl | rfl) h
    all_goals first
      | rfl
      | (rw [him0, him1] at h; norm_num at h)

def capLabelled {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {h : N ≤ M} (v : centralVectorSpace h (0 + 1)) :
    LabelledPicture h 0 where
  toKPicture := capPicture
  isStandard := capPicture_isStandard
  label _ := ⟨0, v⟩
  valenceAt_label c := by
    obtain ⟨c, hc⟩ := c
    change c ∈ ({capLoop 0} : Finset ℂ) at hc
    rw [Finset.mem_singleton] at hc
    subst hc
    have h : ∀ e : Fin 1 × Bool, capLoop (bif e.2 then 1 else 0) = capLoop 0 := by
      rintro ⟨_, _ | _⟩ <;> simp [capLoop_one]
    change Nat.card {e : Fin 1 × Bool // capLoop (bif e.2 then 1 else 0) = capLoop 0} =
      2 * (0 + 1)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_eq_fintype_card]
    rfl


theorem eq_algebraMap_apply_one (f : ℂ →L[ℂ] ℂ) : f = algebraMap ℂ (ℂ →L[ℂ] ℂ) (f 1) :=
  ContinuousLinearMap.ext_ring (by simp [Algebra.algebraMap_eq_smul_one])

theorem mul_comm_clm (x y : ℂ →L[ℂ] ℂ) : x * y = y * x := by
  rw [eq_algebraMap_apply_one x, eq_algebraMap_apply_one y, ← map_mul, ← map_mul, mul_comm]

theorem centralizer_eq_univ (s : Set (ℂ →L[ℂ] ℂ)) : s.centralizer = univ :=
  eq_univ_of_forall fun x y _ => mul_comm_clm y x

def scalarAlgebra : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    rw [centralizer_eq_univ]
    exact (eq_univ_of_forall fun _ => StarSubalgebra.mem_top).symm

theorem mem_scalarAlgebra (f : ℂ →L[ℂ] ℂ) : f ∈ scalarAlgebra := StarSubalgebra.mem_top

theorem isFactor_scalarAlgebra : scalarAlgebra.IsFactor where
  inter_commutant := by
    ext f
    refine ⟨fun _ => ⟨f 1, (eq_algebraMap_apply_one f).symm⟩, fun _ =>
      ⟨mem_scalarAlgebra f, ?_⟩⟩
    exact VonNeumannAlgebra.mem_commutant_iff.2 fun g _ => mul_comm_clm g f

theorem isTypeI_scalarAlgebra : scalarAlgebra.IsTypeI :=
  ⟨isFactor_scalarAlgebra, ℂ, inferInstance, inferInstance, inferInstance,
    ⟨{ toFun := fun x => x.1
       invFun := fun f => ⟨f, StarSubalgebra.mem_top⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl
       map_star' := fun _ => rfl
       map_smul' := fun _ _ => rfl }⟩⟩


theorem scalarAlgebra_le : scalarAlgebra ≤ scalarAlgebra := le_rfl

def scalarCapLabelled : LabelledPicture scalarAlgebra_le 0 := capLabelled 0

theorem scalarCapLabelled_cusps :
    scalarCapLabelled.cusps.card = 1 ∧ scalarCapLabelled.toKPicture.IsStandard ∧
      ∀ c, (scalarCapLabelled.label c).1 = 0 ∧
        scalarCapLabelled.valenceAt c.1 = 2 :=
  ⟨Finset.card_singleton _, scalarCapLabelled.isStandard, fun c =>
    ⟨rfl, scalarCapLabelled.valenceAt_label c⟩⟩

theorem not_isTypeIIOne_scalarAlgebra : ¬ scalarAlgebra.IsTypeIIOne :=
  fun h => h.1.snd.2.1 isTypeI_scalarAlgebra

theorem isEmpty_jonesTower_scalarAlgebra : IsEmpty (JonesTower scalarAlgebra scalarAlgebra) :=
  ⟨fun T => not_isTypeIIOne_scalarAlgebra (T.alg_zero ▸ T.isTypeIIOne_alg 0)⟩

theorem exists_labelledPicture_not_subfactor :
    ∃ (N M : VonNeumannAlgebra ℂ) (h : N ≤ M) (Θ : LabelledPicture h 0),
      Θ.cusps.card = 1 ∧ ¬ N.IsTypeIIOne ∧ IsEmpty (JonesTower N M) :=
  ⟨_, _, scalarAlgebra_le, scalarCapLabelled, scalarCapLabelled_cusps.1,
    not_isTypeIIOne_scalarAlgebra, isEmpty_jonesTower_scalarAlgebra⟩

theorem exists_labelledPicture_jonesTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H} (T : JonesTower N M)
    (v : centralVectorSpace T.le (0 + 1)) :
    ∃ Θ : LabelledPicture T.le 0, Θ.cusps.card = 1 ∧ ∀ c, Θ.label c = ⟨0, v⟩ :=
  ⟨capLabelled v, Finset.card_singleton _, fun _ => rfl⟩

end PlanarAlgebra.LabelledPictureWidening
