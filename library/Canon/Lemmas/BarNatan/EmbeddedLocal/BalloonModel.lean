/-
A sphere beside a plane, joined to it by a tube.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.SaddleFunction
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow

/-!
# A plane with a balloon

In space let a plane and a sphere beside it be joined by a straight tube.  The result is a surface
of revolution.  It is isotopic to the plane: the function whose zero set it is may be deformed to
one that increases in the direction of the axis, and stays regular on the way.

## Main definitions and results

* `RefinedNotions.EmbeddedLocal.balloon`: the plane with the sphere and the tube.
* `RefinedNotions.EmbeddedLocal.exists_isSupportedFamily_profile`: moving surfaces of revolution.
* `RefinedNotions.EmbeddedLocal.isotopicIn_balloon`: the balloon is isotopic to the plane.
* `RefinedNotions.EmbeddedLocal.exists_balloonWindow`: the window of the tube.
-/

open Set Function Filter Topology Manifold FurtherNotions.AnnularCobordism
open Metric hiding sphere
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- Moving surfaces of revolution which are given by functions of the squared distance from the axis
and of the height. -/
theorem exists_isSupportedFamily_profile {Φ : ℝ → ℝ → ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 p.2.1 p.2.2) {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    {a b R : ℝ} (hR : 0 ≤ R) (hsub : closedBall 0 R ×ˢ Icc a b ⊆ O)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r t, 0 ≤ r → Φ s r t = 0 →
      r ≤ R ^ 2 ∧ t ∈ Icc a b ∨ ∀ s, Φ s r t = 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r t, 0 ≤ r → Φ s r t = 0 → deriv (fun t => Φ s r t) t = 0 →
      r * deriv (fun r => Φ s r t) r ≠ 0) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily O Θ ∧
      ∀ q, Φ 1 (‖(Θ 1 q).1‖ ^ 2) (Θ 1 q).2 = 0 ↔ Φ 0 (‖q.1‖ ^ 2) q.2 = 0 := by
  have hn : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => Φ p.1 (‖p.2.1‖ ^ 2) p.2.2 :=
    hΦ.comp (contDiff_fst.prodMk ((hn.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)))
  refine FurtherNotions.exists_isSupportedFamily_of_regular
    (G := fun s q => Φ s (‖q.1‖ ^ 2) q.2) hG hO
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_Icc (a := a) (b := b))) hsub
    (fun s hs q hq => (hfix s hs _ _ (sq_nonneg _) hq).imp_left fun h =>
      ⟨mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' h.1 hR).2, h.2⟩) fun s hs q _ hq h => ?_
  have hs' : ContDiff ℝ ∞ fun q : ℂ × ℝ => Φ s (‖q.1‖ ^ 2) q.2 :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  -- the derivatives along lines
  have hd : ∀ {l : ℝ → ℂ × ℝ} {v : ℂ × ℝ} {u : ℝ}, HasDerivAt l v u → l u = q →
      HasDerivAt (fun u => Φ s (‖(l u).1‖ ^ 2) (l u).2) 0 u := fun {l v u} hl hlu => by
    have h1 : HasFDerivAt (fun q : ℂ × ℝ => Φ s (‖q.1‖ ^ 2) q.2) (0 : ℂ × ℝ →L[ℝ] ℝ) (l u) := by
      rw [hlu, ← h]
      exact (hs'.differentiable (by simp) q).hasFDerivAt
    exact h1.comp_hasDerivAt u hl
  have h1 := hd (l := fun u => (q.1, u)) ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)) rfl
  refine hreg s hs _ _ (sq_nonneg _) hq h1.deriv ?_
  have h2 := hd (l := fun u : ℝ => (u • q.1, q.2)) (((hasDerivAt_id (1 : ℝ)).smul_const q.1).prodMk
    (hasDerivAt_const (1 : ℝ) q.2)) (by simp)
  have h3 : ContDiff ℝ ∞ fun r => Φ s r q.2 :=
    hΦ.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
  have h4 : HasDerivAt (fun u : ℝ => u ^ 2 * ‖q.1‖ ^ 2) (2 * ‖q.1‖ ^ 2) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (‖q.1‖ ^ 2)
  have h5 : HasDerivAt (fun r => Φ s r q.2) (deriv (fun r => Φ s r q.2) (‖q.1‖ ^ 2))
      (1 ^ 2 * ‖q.1‖ ^ 2) := by
    rw [one_pow, one_mul]
    exact (h3.differentiable (by simp) _).hasDerivAt
  have h6 := h2.unique ((h5.comp (1 : ℝ) h4).congr_of_eventuallyEq (.of_forall fun u => by
    simp [mul_pow]))
  linarith

/-- A function that vanishes up to `4` and increases from there on. -/
def bulge (r : ℝ) : ℝ := expNegInvGlue (r - 4)

theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)

theorem bulge_nonneg (r : ℝ) : 0 ≤ bulge r := expNegInvGlue.nonneg _

theorem bulge_of_le {r : ℝ} (h : r ≤ 4) : bulge r = 0 :=
  expNegInvGlue.zero_of_nonpos (by linarith)

theorem hasDerivAt_bulge (r : ℝ) : HasDerivAt bulge (((r - 4) ^ 2)⁻¹ * bulge r) r := by
  have h := (expNegInvGlue.hasDerivAt (r - 4)).comp r ((hasDerivAt_id r).sub_const 4)
  rwa [mul_one] at h

theorem lt_bulge {r : ℝ} (h : 5 ≤ r) : 1 / 3 < bulge r := by
  have h1 : 0 < r - 4 := by linarith
  have h2 : (r - 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [bulge, expNegInvGlue, if_neg h1.not_ge]
  have h3 := Real.exp_neg_one_gt_d9
  have h4 := Real.exp_le_exp.2 (neg_le_neg h2)
  linarith

/-- A closed surface of revolution with a flat bottom is a sphere. -/
theorem exists_bulgeWindow : ∃ g : ℂ × ℝ → ℂ × ℝ, IsWindow {q | 1 < q.2} g ∧
    g '' sphere = {q | (q.2 - 2) * (q.2 - 3) + bulge (‖q.1‖ ^ 2) = 0} := by
  have hO : IsOpen {q : ℂ × ℝ | 1 < q.2} := isOpen_lt continuous_const continuous_snd
  -- the surface is isotopic to an ellipsoid
  obtain ⟨Θ, hΘ, h⟩ : ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily {q | 1 < q.2} Θ ∧ ∀ q,
      ((Θ 1 q).2 - 2) * ((Θ 1 q).2 - 3) + ‖(Θ 1 q).1‖ ^ 2 / 4 = 0 ↔
        (q.2 - 2) * (q.2 - 3) + bulge (‖q.1‖ ^ 2) = 0 := by
    have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        (p.2.2 - 2) * (p.2.2 - 3) + ((1 - p.1) * bulge p.2.1 + p.1 * (p.2.1 / 4)) := by
      have := contDiff_bulge
      fun_prop
    have key := exists_isSupportedFamily_profile (a := 2) (b := 3) (R := 3)
      (Φ := fun s r t => (t - 2) * (t - 3) + ((1 - s) * bulge r + s * (r / 4))) hΦ hO (by norm_num)
      (fun q hq => by
        have := hq.2.1
        simp only [mem_ofPred_eq]
        linarith)
      (fun s hs r t hr h => ?_) fun s hs r t hr h h1 h2 => ?_
    · simpa using key
    · have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have h1 : 0 ≤ (1 - s) * bulge r + s * (r / 4) :=
        add_nonneg (mul_nonneg h0 (bulge_nonneg r)) (mul_nonneg hs.1 (by linarith))
      refine Or.inl ⟨?_, by nlinarith, by nlinarith⟩
      by_contra! h2
      nlinarith [mul_le_mul_of_nonneg_left (lt_bulge (r := r) (by linarith)).le h0,
        mul_le_mul_of_nonneg_left (show 1 / 2 ≤ r / 4 by linarith) hs.1, sq_nonneg (t - 5 / 2)]
    · have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
      have h3 : HasDerivAt (fun t : ℝ => (t - 2) * (t - 3) + ((1 - s) * bulge r + s * (r / 4)))
          (2 * t - 5) t := by
        refine ((((hasDerivAt_id t).sub_const 2).mul ((hasDerivAt_id t).sub_const 3)).add_const
          _).congr_deriv ?_
        simp
        ring
      have h4 : HasDerivAt (fun r : ℝ => (t - 2) * (t - 3) + ((1 - s) * bulge r + s * (r / 4)))
          ((1 - s) * (((r - 4) ^ 2)⁻¹ * bulge r) + s * (1 / 4)) r :=
        (((hasDerivAt_bulge r).const_mul _).add (((hasDerivAt_id r).div_const 4).const_mul
          s)).const_add _
      rw [h3.deriv] at h1
      rw [h4.deriv] at h2
      have h5 := bulge_nonneg r
      obtain rfl : t = 5 / 2 := by linarith
      rcases mul_eq_zero.1 h2 with rfl | h2
      · rw [bulge_of_le (by norm_num)] at h
        linarith
      have h6 : 0 ≤ (1 - s) * (((r - 4) ^ 2)⁻¹ * bulge r) := by positivity
      obtain rfl : s = 0 := le_antisymm (by linarith) hs.1
      have h7 : bulge r = 1 / 4 := by linarith
      rw [h7] at h2
      have h8 : r - 4 = 0 := by simpa using h2
      rw [bulge_of_le (by linarith)] at h7
      linarith
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨e, he, hes⟩ := exists_ballWindow
  have he' : IsWindow {q | 1 < q.2} (squeeze (1 / 2) (5 / 2) ∘ e) :=
    he.comp (contDiff_squeeze _ _) (injective_squeeze (by norm_num) _)
      (bijective_fderiv_squeeze (by norm_num) _) fun q hq => by
        have := hq.2.1
        simp only [squeeze, mem_ofPred_eq]
        linarith
  refine ⟨_, he'.comp (hΘ'.contDiff 1) (hΘ'.bijective 1).1 (hΘ'.bijective_fderiv 1)
    (hΘ'.mapsTo 1), ?_⟩
  ext q
  rw [image_comp, image_comp, hes, mem_ofPred_eq, ← h]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
    rw [(hinv 1 _).2]
    simp only [squeeze]
    linear_combination hp / 4
  · intro h0
    refine ⟨Θ 1 q, ⟨((Θ 1 q).1, 2 * (Θ 1 q).2 - 5), ?_, Prod.ext rfl ?_⟩, (hinv 1 q).1⟩
    · show ‖(Θ 1 q).1‖ ^ 2 + (2 * (Θ 1 q).2 - 5) ^ 2 = 1
      linear_combination 4 * h0
    · simp only [squeeze]
      ring

theorem antitone_handleCut : Antitone handleCut := fun _ _ h =>
  sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) 1

/-- In the middle between its values the function decreases. -/
theorem deriv_handleCut_ne_zero {r : ℝ} (h : handleCut r = 1 / 2) : deriv handleCut r ≠ 0 := by
  obtain rfl : r = 3 / 4 := by
    have := Real.smoothTransition_eq_half_iff.1
      (by rw [handleCut] at h; linarith : Real.smoothTransition (2 * r - 1) = 1 / 2)
    linarith
  have h7 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 (3 / 4) := by
    simpa using ((hasDerivAt_id (3 / 4 : ℝ)).const_mul 2).sub_const 1
  have h8 : HasDerivAt Real.smoothTransition 2 (2 * (3 / 4) - 1) := by
    convert Real.smoothTransition_hasDerivAt_half using 1
    norm_num
  have h6 : HasDerivAt handleCut (-(2 * 2)) (3 / 4) := by
    exact (HasDerivAt.comp (3 / 4 : ℝ) h8 h7).const_sub 1
  rw [h6.deriv]
  norm_num

/-- A plane and a sphere beside it, joined by a tube. -/
def balloon : Set (ℂ × ℝ) := {q | ((q.2 - 1) * (q.2 - 2) + handleCut (‖q.1‖ ^ 2) / 2) * (q.2 - 3) +
  (q.2 - 1) * bulge (‖q.1‖ ^ 2) = 0}

/-- **The balloon is a plane.** -/
theorem isotopicIn_balloon : IsotopicIn univ balloon {q | q.2 = 1} := by
  let k : ℝ → ℝ := fun r => 3 * expNegInvGlue (9 - r)
  have hk : ContDiff ℝ ∞ k := contDiff_const.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hk0 : ∀ r, 0 ≤ k r := fun r => mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)
  have hk3 : ∀ r, k r ≤ 3 := fun r => by
    have h : expNegInvGlue (9 - r) ≤ 1 := by
      rw [expNegInvGlue]
      split_ifs with h
      · exact zero_le_one
      · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le))
    simp only [k]
    linarith
  have hk9 : ∀ r, 9 ≤ r → k r = 0 := fun r hr => by
    simp only [k]
    rw [expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]
  have hk1 : 8 / 3 ≤ k 0 := by
    have h := Real.add_one_le_exp (-(9 - 0 : ℝ)⁻¹)
    simp only [k]
    rw [expNegInvGlue, if_neg (by norm_num)]
    norm_num at h ⊢
    linarith
  have hkd : ∀ r, HasDerivAt k (-(((9 - r) ^ 2)⁻¹ * k r)) r := fun r => by
    have h := (expNegInvGlue.hasDerivAt (9 - r)).comp r ((hasDerivAt_id r).const_sub 9)
    refine (h.const_mul 3).congr_deriv ?_
    simp only [k]
    ring
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 - p.1) * (((p.2.2 - 1) * (p.2.2 - 2) +
      handleCut p.2.1 / 2) * (p.2.2 - 3) + (p.2.2 - 1) * bulge p.2.1) +
        2 * p.1 * (p.2.2 - 1 - (1 - p.1) * k p.2.1) := by
    have h1 := contDiff_bulge
    have h2 := contDiff_handleCut
    fun_prop
  have comb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ F E : ℝ, F < 0 → E < 0 → (1 - s) * F + 2 * s * E ≠ 0 :=
    fun s hs F E hF hE h => by
      rcases hs.1.eq_or_lt with rfl | h0
      · linarith
      · nlinarith [mul_neg_of_pos_of_neg h0 hE, mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 hs.2) hF.le]
  have low : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r t, (1 - s) * (((t - 1) * (t - 2) + handleCut r / 2) *
      (t - 3) + (t - 1) * bulge r) + 2 * s * (t - 1 - (1 - s) * k r) = 0 → 1 ≤ t := by
    intro s hs r t h
    by_contra! ht
    refine comb s hs _ _ ?_ ?_ h
    · have h1 := handleCut_nonneg r
      have h2 : 0 < (t - 1) * (t - 2) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      nlinarith [bulge_nonneg r, mul_pos (show 0 < (t - 1) * (t - 2) + handleCut r / 2 by linarith)
        (show 0 < 3 - t by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (hk0 r)]
  have top : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r t, 9 ≤ r → (1 - s) * (((t - 1) * (t - 2) +
      handleCut r / 2) * (t - 3) + (t - 1) * bulge r) + 2 * s * (t - 1 - (1 - s) * k r) = 0 →
        t = 1 := by
    intro s hs r t hr h
    rw [hk9 r hr, handleCut_of_ge (by linarith)] at h
    have h1 := lt_bulge (r := r) (by linarith)
    have h2 : (t - 1) * ((1 - s) * ((t - 2) * (t - 3) + bulge r) + 2 * s) = 0 := by
      linear_combination h
    refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right fun h3 => ?_)
    exact comb s hs (-((t - 2) * (t - 3) + bulge r)) (-1) (by nlinarith [sq_nonneg (t - 5 / 2)])
      (by norm_num) (by linarith)
  have key := exists_isSupportedFamily_profile (a := 1) (b := 4) (R := 3)
    (Φ := fun s r t => (1 - s) * (((t - 1) * (t - 2) + handleCut r / 2) * (t - 3) +
      (t - 1) * bulge r) + 2 * s * (t - 1 - (1 - s) * k r)) hΦ isOpen_univ (by norm_num)
    (subset_univ _) (fun s hs r t hr h => ?_) fun s hs r t hr h h1 h2 => ?_
  · obtain ⟨Θ, hΘ, h⟩ := key
    refine ⟨Θ, hΘ, fun q => ?_⟩
    simpa [balloon, sub_eq_zero] using h q
  · rcases le_or_gt 9 r with h9 | h9
    · refine Or.inr fun s' => ?_
      rw [top s hs r t h9 h, hk9 r h9, handleCut_of_ge (by linarith)]
      ring
    · refine Or.inl ⟨by linarith, low s hs r t h, ?_⟩
      by_contra! h4
      have h1 := handleCut_nonneg r
      have h2 : 0 < (t - 1) * (t - 2) := mul_pos (by linarith) (by linarith)
      refine comb s hs (-(((t - 1) * (t - 2) + handleCut r / 2) * (t - 3) + (t - 1) * bulge r))
        (-(t - 1 - (1 - s) * k r)) ?_ ?_ (by linarith)
      · have h3 := mul_pos (show 0 < (t - 1) * (t - 2) + handleCut r / 2 by linarith)
          (show 0 < t - 3 by linarith)
        have h5 := mul_nonneg (show 0 ≤ t - 1 by linarith) (bulge_nonneg r)
        linarith
      · nlinarith [hk3 r, mul_nonneg hs.1 (hk0 r)]
  · -- the derivatives
    have h3 : HasDerivAt (fun t : ℝ => (1 - s) * (((t - 1) * (t - 2) + handleCut r / 2) * (t - 3) +
        (t - 1) * bulge r) + 2 * s * (t - 1 - (1 - s) * k r)) ((1 - s) * ((2 * t - 3) * (t - 3) +
          ((t - 1) * (t - 2) + handleCut r / 2) + bulge r) + 2 * s) t := by
      have hc : ∀ c : ℝ, HasDerivAt (fun t : ℝ => t - c) 1 t := (hasDerivAt_id t).sub_const
      refine ((((((hc 1).mul (hc 2)).add_const (handleCut r / 2)).mul (hc 3)).add
        ((hc 1).mul_const (bulge r))).const_mul (1 - s) |>.add
          (((hc 1).sub_const ((1 - s) * k r)).const_mul (2 * s))).congr_deriv ?_
      simp only [Pi.mul_apply]
      ring
    have h4 : HasDerivAt (fun r : ℝ => (1 - s) * (((t - 1) * (t - 2) + handleCut r / 2) * (t - 3) +
        (t - 1) * bulge r) + 2 * s * (t - 1 - (1 - s) * k r)) ((1 - s) *
          (deriv handleCut r / 2 * (t - 3) + (t - 1) * (((r - 4) ^ 2)⁻¹ * bulge r) +
            2 * s * (((9 - r) ^ 2)⁻¹ * k r))) r := by
      have hc : HasDerivAt handleCut (deriv handleCut r) r :=
        (contDiff_handleCut.differentiable (by simp) r).hasDerivAt
      refine (((((hc.div_const 2).const_add ((t - 1) * (t - 2))).mul_const (t - 3)).add
        ((hasDerivAt_bulge r).const_mul (t - 1))).const_mul (1 - s) |>.add
          ((((hkd r).const_mul (1 - s)).const_sub (t - 1)).const_mul (2 * s))).congr_deriv ?_
      ring
    rw [h3.deriv] at h1
    rw [h4.deriv] at h2
    have hs0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have ht := low s hs r t h
    have hc := handleCut_nonneg r
    have hb := bulge_nonneg r
    -- positive slopes in the direction of the axis
    have up : ∀ a, 0 < a → (1 - s) * a + 2 * s ≠ 0 := fun a ha h =>
      comb s hs (-a) (-1) (by linarith) (by norm_num) (by linarith)
    have ht3 : t < 3 := by
      by_contra! h5
      have h6 : 0 < (t - 1) * (t - 2) := mul_pos (by linarith) (by linarith)
      exact up _ (by nlinarith) h1
    have hs1 : 0 < 1 - s := hs0.lt_of_ne fun h5 => by
      rw [← h5, zero_mul, zero_add] at h1
      linarith
    rcases mul_eq_zero.1 h2 with rfl | h2
    · -- on the axis
      rw [handleCut_of_le (by norm_num), bulge_of_le (by norm_num)] at h h1
      refine comb s hs _ _ ?_ ?_ h
      · nlinarith [sq_nonneg (t - 3 / 2)]
      · have h5 : s ≤ 1 / 5 := by nlinarith [mul_nonneg hs0 (sq_nonneg (t - 2))]
        have h6 : (t - 2) ^ 2 ≤ 1 / 6 := by nlinarith [hs.1]
        nlinarith
    · have hr4 : 0 ≤ ((r - 4) ^ 2)⁻¹ * bulge r := by positivity
      have hr9 : 0 ≤ ((9 - r) ^ 2)⁻¹ * k r := mul_nonneg (by positivity) (hk0 r)
      have h5 := antitone_handleCut.deriv_nonpos (x := r)
      have h6 := (mul_eq_zero.1 h2).resolve_left hs1.ne'
      have h7 : 0 ≤ deriv handleCut r / 2 * (t - 3) := by nlinarith
      have h8 := mul_nonneg (sub_nonneg.2 ht) hr4
      have h9 := mul_nonneg (mul_nonneg zero_le_two hs.1) hr9
      have ht1 : t ≠ 1 := fun h10 => by
        rw [h10] at h1
        exact up _ (by linarith) h1
      have hk9' : 0 < ((9 - r) ^ 2)⁻¹ * k r := by
        have h10 : 0 < 9 - r := sub_pos.2 (not_le.1 fun h10 => ht1 (top s hs r t h10 h))
        exact mul_pos (by positivity) (mul_pos three_pos (expNegInvGlue.pos_of_pos h10))
      obtain rfl : s = 0 := by
        have h10 : 2 * s * (((9 - r) ^ 2)⁻¹ * k r) = 0 := by linarith
        simpa using (mul_eq_zero.1 h10).resolve_right hk9'.ne'
      have h10 : (t - 1) * (((r - 4) ^ 2)⁻¹ * bulge r) = 0 := by linarith
      have h11 : bulge r = 0 := by
        rcases le_or_gt r 4 with h12 | h12
        · exact bulge_of_le h12
        · have h13 : ((r - 4) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (sub_pos.2 h12).ne')
          simpa [sub_eq_zero, ht1, h13] using h10
      rw [h11] at h h1
      have h12 : (t - 1) * (t - 2) + handleCut r / 2 = 0 :=
        (mul_eq_zero.1 (by linarith : ((t - 1) * (t - 2) + handleCut r / 2) * (t - 3) =
          0)).resolve_right (by linarith)
      have h13 : 2 * t - 3 = 0 :=
        (mul_eq_zero.1 (by linarith : (2 * t - 3) * (t - 3) = 0)).resolve_right (by linarith)
      obtain rfl : t = 3 / 2 := by linarith
      have h14 := deriv_handleCut_ne_zero (r := r) (by linarith)
      exact h14 (by linarith)

/-- A plane and a sphere beside it, in a window of which they are the planes `re z = 1` and
`re z = 2`; when these are joined by a tube, the result is isotopic to the plane. -/
theorem exists_balloonWindow : ∃ g f : ℂ × ℝ → ℂ × ℝ, IsWindow {q | 1 < q.2} g ∧ IsWindow univ f ∧
    f ⁻¹' ({q | q.2 = 1} ∪ g '' sphere) = planes 2 ∧ (f (1, 0)).2 = 1 ∧ f (2, 0) ∈ g '' sphere ∧
    IsotopicIn univ (implant f ({q | q.2 = 1} ∪ g '' sphere) tube) {q | q.2 = 1} := by
  obtain ⟨g, hg, hgs⟩ := exists_bulgeWindow
  obtain ⟨φ, hφ, hφi, hφd, hφr, hφ1⟩ := FurtherNotions.exists_embedding_ball (0 : ℂ) one_pos one_lt_two
  obtain ⟨θ, hθ, hθi, hθd, hθr, hθ1⟩ := FurtherNotions.exists_embedding_ball (3 / 2 : ℝ)
    (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)
  have hθ1' : ∀ t ∈ Icc (1 : ℝ) 2, θ t = t := fun t ht => hθ1 t (by
    rw [Real.closedBall_eq_Icc]
    constructor <;> linarith [ht.1, ht.2])
  have hθr' : ∀ t, θ t < 5 / 2 := fun t => by
    have h := hθr (mem_range_self t)
    rw [Real.ball_eq_Ioo] at h
    linarith [h.2]
  have hφ4 : ∀ z, ‖φ z‖ ^ 2 ≤ 4 := fun z => by
    have h := mem_ball_zero_iff.1 (hφr (mem_range_self z))
    nlinarith [norm_nonneg (φ z)]
  let β : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, θ q.2)
  have hβ : IsWindow univ β := by
    refine ⟨(hφ.comp contDiff_fst).prodMk (hθ.comp contDiff_snd), fun x y h =>
      Prod.ext (hφi (congrArg Prod.fst h)) (hθi (congrArg Prod.snd h)), fun q => ?_, subset_univ _⟩
    have h1 : HasFDerivAt β ((fderiv ℝ φ q.1).prodMap (fderiv ℝ θ q.2)) q :=
      (hφ.differentiable (by simp) _).hasFDerivAt.prodMap q
        (hθ.differentiable (by simp) _).hasFDerivAt
    rw [h1.fderiv]
    exact (hφd _).prodMap (hθd _)
  -- the functions in the window
  have hθ' : ∀ c ∈ Icc (1 : ℝ) 2, ∀ t, θ t = c ↔ t = c := fun c hc t =>
    ⟨fun h => hθi (h.trans (hθ1' c hc).symm), fun h => by rw [h, hθ1' c hc]⟩
  have hφ' : ∀ z, handleCut (‖φ z‖ ^ 2) = handleCut (‖z‖ ^ 2) := fun z => by
    by_cases hz : ‖z‖ ≤ 1
    · rw [hφ1 z (mem_closedBall_zero_iff.2 hz)]
    · have h1 : ¬‖φ z‖ ≤ 1 := fun h =>
        hz (hφi (hφ1 (φ z) (mem_closedBall_zero_iff.2 h)) ▸ h)
      rw [handleCut_of_ge (by nlinarith), handleCut_of_ge (by nlinarith)]
  have hX : ∀ q, β q ∈ {q | q.2 = 1} ∪ g '' sphere ↔ q.2 = 1 ∨ q.2 = 2 := fun q => by
    rw [hgs, mem_union, mem_ofPred_eq, mem_ofPred_eq]
    show θ q.2 = 1 ∨ (θ q.2 - 2) * (θ q.2 - 3) + bulge (‖φ q.1‖ ^ 2) = 0 ↔ _
    rw [bulge_of_le (hφ4 _), add_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
      or_iff_left (a := θ q.2 = 2) (by linarith [hθr' q.2]), hθ' 1 (by simp), hθ' 2 (by simp)]
  have hT : ∀ q, β q ∈ balloon ↔
      (q.2 - 1) * (q.2 - 2) + handleCut (‖q.1‖ ^ 2) / 2 = 0 := fun q => by
    show ((θ q.2 - 1) * (θ q.2 - 2) + handleCut (‖φ q.1‖ ^ 2) / 2) * (θ q.2 - 3) +
      (θ q.2 - 1) * bulge (‖φ q.1‖ ^ 2) = 0 ↔ _
    rw [bulge_of_le (hφ4 _), mul_zero, add_zero, mul_eq_zero,
      or_iff_left (by linarith [hθr' q.2]), hφ']
    have h1 := handleCut_nonneg (‖q.1‖ ^ 2)
    constructor <;> intro h
    · have h2 : θ q.2 ∈ Icc (1 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
      rwa [hθi (hθ1' _ h2)] at h
    · rwa [hθ1' q.2 ⟨by nlinarith, by nlinarith⟩]
  refine ⟨g, β ∘ swapAxes, hg, hβ.comp_of_inverse swapAxes.contDiff swapAxes.contDiff
    swapAxes_swapAxes swapAxes_swapAxes, ?_, ?_, ?_, ?_⟩
  · ext q
    rw [mem_preimage, comp_apply, hX, swapAxes_apply]
    simp [planes, Fin.exists_fin_two, one_add_one_eq_two]
  · simp [β, swapAxes_apply, hθ1' 1]
  · have h1 := (hX (swapAxes (2, 0))).2 (Or.inr (by simp [swapAxes_apply]))
    refine h1.resolve_left fun h2 => ?_
    have h3 : θ (swapAxes (2, 0)).2 = 1 := h2
    rw [hθ' 1 (by simp), swapAxes_apply] at h3
    norm_num at h3
  · have h1 : implant (β ∘ swapAxes) ({q | q.2 = 1} ∪ g '' sphere) tube = balloon := by
      ext p
      by_cases hp : p ∈ range (β ∘ swapAxes)
      · obtain ⟨q, rfl⟩ := hp
        rw [mem_implant (hβ.injective.comp (LeftInverse.injective swapAxes_swapAxes)), comp_apply,
          hT, swapAxes_apply, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity),
          add_comm (q.2 ^ 2)]
        rfl
      · rw [mem_implant_of_notMem hp]
        obtain ⟨z, t⟩ := p
        rw [hgs]
        show t = 1 ∨ (t - 2) * (t - 3) + bulge (‖z‖ ^ 2) = 0 ↔
          ((t - 1) * (t - 2) + handleCut (‖z‖ ^ 2) / 2) * (t - 3) + (t - 1) * bulge (‖z‖ ^ 2) = 0
        rcases le_or_gt 1 (‖z‖ ^ 2) with hz | hz
        · rw [handleCut_of_ge hz, ← sub_eq_zero (a := t), ← mul_eq_zero]
          ring_nf
        · have ht : t ∉ Icc (1 : ℝ) 2 := fun ht => hp ⟨swapAxes (z, t), by
            rw [comp_apply, swapAxes_swapAxes]
            exact Prod.ext (hφ1 z (mem_closedBall_zero_iff.2 (by nlinarith))) (hθ1' t ht)⟩
          have h1 : 0 < (t - 1) * (t - 2) := by
            rw [mem_Icc, not_and_or, not_le, not_le] at ht
            rcases ht with ht | ht <;> nlinarith
          have h2 := handleCut_nonneg (‖z‖ ^ 2)
          have h3 : t ≠ 1 := fun h => by simp [h] at h1
          have h4 : t - 2 ≠ 0 := fun h => by simp [h] at h1
          rw [bulge_of_le (by linarith), add_zero, mul_zero, add_zero, mul_eq_zero, mul_eq_zero,
            or_iff_right h3, or_iff_right h4, or_iff_right (by linarith)]
    rw [h1]
    exact isotopicIn_balloon

end RefinedNotions.EmbeddedLocal
