/-
Coordinates of the open solid cylinder in which collars are cones.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Alexander
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundSphere
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conical coordinates of the open solid cylinder

A surface in the solid cylinder has a standard collar if it is vertical near the two discs and,
near the side wall, consists of the half-planes through the axis over given points of the circle.
There is a diffeomorphism from space to the inside of the cylinder such that the preimages of all
these surfaces are cones outside a ball.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.HasCollar P ε C`: the set `C` has a standard collar.
* `ComparisonTheorems.WehrliEmbedded.conical`: the diffeomorphism.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isWindow_conical`, `range_conical`: it is one.
* `ComparisonTheorems.WehrliEmbedded.HasCollar.exists_cone`: collars are cones.
-/

open Set Function Metric BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism

/-- A smooth map with a smooth left inverse is a window. -/
theorem isWindow_of_leftInverse {O : Set (ℂ × ℝ)} {e g : ℂ × ℝ → ℂ × ℝ} (he : ContDiff ℝ ∞ e)
    (hg : ∀ q, ContDiffAt ℝ ∞ g (e q)) (hge : LeftInverse g e) (hO : ∀ q, e q ∈ O) :
    IsWindow O e where
  contDiff := he
  injective := hge.injective
  bijective_fderiv q := by
    have h1 := ((hg q).differentiableAt (by simp)).hasFDerivAt.comp q
      (he.differentiable (by simp) q).hasFDerivAt
    rw [hge.comp_eq_id] at h1
    have h2 : Injective (fderiv ℝ e q) := LeftInverse.injective (g := fderiv ℝ g (e q)) fun v =>
      congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) (h1.unique (hasFDerivAt_id q))
    exact ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ e q).toLinearMap) h2⟩
  range_subset := range_subset_iff.2 hO

/-- A positive smooth function on the line, which is `u ^ 2` for `1 ≤ |u|`. -/
def coneWidth (u : ℝ) : ℝ := u ^ 2 + (1 - Real.smoothTransition (u ^ 2))

/-- The function is positive. -/
theorem coneWidth_pos (u : ℝ) : 0 < coneWidth u := by
  have h1 := Real.smoothTransition.le_one (u ^ 2)
  rcases eq_or_ne u 0 with rfl | h
  · simp [coneWidth]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    unfold coneWidth
    linarith

/-- The function is smooth. -/
theorem contDiff_coneWidth : ContDiff ℝ ∞ coneWidth :=
  (contDiff_id.pow 2).add (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.pow 2)))

/-- The function is bounded by `u ^ 2 + 1`. -/
theorem coneWidth_le (u : ℝ) : coneWidth u ≤ u ^ 2 + 1 := by
  have := Real.smoothTransition.nonneg (u ^ 2)
  unfold coneWidth
  linarith

/-- Far out the function is the square. -/
theorem coneWidth_of_one_le {u : ℝ} (h : 1 ≤ |u|) : coneWidth u = u ^ 2 := by
  have h1 : 1 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
  rw [coneWidth, Real.smoothTransition.one_of_one_le h1, sub_self, add_zero]

/-- The diffeomorphism from space to the inside of the solid cylinder that makes collars cones. -/
def conical (q : ℂ × ℝ) : ℂ × ℝ :=
  ((√(coneWidth q.2 + ‖q.1‖ ^ 2))⁻¹ • q.1, (1 + q.2 / √(1 + q.2 ^ 2)) / 2)

/-- The inverse diffeomorphism. -/
def conicalInv (q : ℂ × ℝ) : ℂ × ℝ :=
  (√(coneWidth ((2 * q.2 - 1) / √(1 - (2 * q.2 - 1) ^ 2)) / (1 - ‖q.1‖ ^ 2)) • q.1,
    (2 * q.2 - 1) / √(1 - (2 * q.2 - 1) ^ 2))

/-- The radicand in the diffeomorphism is positive. -/
theorem coneWidth_add_pos (q : ℂ × ℝ) : 0 < coneWidth q.2 + ‖q.1‖ ^ 2 :=
  add_pos_of_pos_of_nonneg (coneWidth_pos _) (sq_nonneg _)

/-- The distance of the image from the axis. -/
theorem norm_conical_sq (q : ℂ × ℝ) :
    ‖(conical q).1‖ ^ 2 = ‖q.1‖ ^ 2 / (coneWidth q.2 + ‖q.1‖ ^ 2) := by
  rw [conical, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (coneWidth_add_pos q).le, inv_mul_eq_div]

/-- The diffeomorphism maps into the inside of the cylinder. -/
theorem conical_mem (q : ℂ × ℝ) : conical q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  constructor
  · have h1 : ‖(conical q).1‖ ^ 2 < 1 := by
      rw [norm_conical_sq, div_lt_one (coneWidth_add_pos q)]
      linarith [coneWidth_pos q.2]
    rw [mem_ball_zero_iff]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1
  · have h1 : |q.2 / √(1 + q.2 ^ 2)| < 1 := by
      have h2 : 0 < √(1 + q.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      rw [abs_div, abs_of_pos h2, div_lt_one h2]
      exact Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    constructor <;> dsimp only [conical] <;> linarith

/-- The diffeomorphism is smooth. -/
theorem contDiff_conical : ContDiff ℝ ∞ conical := by
  refine ContDiff.prodMk (ContDiff.smul (ContDiff.inv (ContDiff.sqrt ((contDiff_coneWidth.comp
    contDiff_snd).add ((contDiff_norm_sq ℝ).comp contDiff_fst)) fun q => ?_) fun q => ?_)
    contDiff_fst) (((contDiff_const.add (contDiff_snd.div (ContDiff.sqrt (contDiff_const.add
      (contDiff_snd.pow 2)) fun q => ?_) fun q => ?_))).div_const _)
  · exact (coneWidth_add_pos q).ne'
  · exact (Real.sqrt_pos.2 (coneWidth_add_pos q)).ne'
  · positivity
  · positivity

/-- The inverse of the diffeomorphism is smooth. -/
theorem contDiffAt_conicalInv {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ conicalInv q := by
  have h1 : 0 < 1 - (2 * q.2 - 1) ^ 2 := by nlinarith [hq.2.1, hq.2.2]
  have h2 : 0 < 1 - ‖q.1‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hq.1
    nlinarith [norm_nonneg q.1]
  have h3 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => 2 * q.2 - 1) q :=
    (contDiffAt_const.mul contDiffAt_snd).sub contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (2 * q.2 - 1) / √(1 - (2 * q.2 - 1) ^ 2)) q :=
    h3.div ((contDiffAt_const.sub (h3.pow 2)).sqrt h1.ne') (Real.sqrt_pos.2 h1).ne'
  have h5 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => 1 - ‖q.1‖ ^ 2) q :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst)
  exact ((((contDiff_coneWidth.contDiffAt.comp q h4).div h5 h2.ne').sqrt
    (div_pos (coneWidth_pos _) h2).ne').smul contDiffAt_fst).prodMk h4

/-- The first map is inverse to the second one. -/
theorem conicalInv_conical (q : ℂ × ℝ) : conicalInv (conical q) = q := by
  have h1 : (2 * (conical q).2 - 1) / √(1 - (2 * (conical q).2 - 1) ^ 2) = q.2 := by
    have h2 : 0 < 1 + q.2 ^ 2 := by positivity
    have h3 : 2 * (conical q).2 - 1 = q.2 / √(1 + q.2 ^ 2) := by
      simp only [conical]
      ring
    have h4 : 1 - (q.2 / √(1 + q.2 ^ 2)) ^ 2 = (1 + q.2 ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt h2.le]
      field_simp
      ring
    rw [h3, h4, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.2 h2).ne']
  refine Prod.ext ?_ h1
  have h2 := coneWidth_add_pos q
  have h3 : coneWidth q.2 / (1 - ‖(conical q).1‖ ^ 2) = coneWidth q.2 + ‖q.1‖ ^ 2 := by
    have := coneWidth_pos q.2
    rw [norm_conical_sq, one_sub_div h2.ne', add_sub_cancel_right, div_div_cancel₀ this.ne']
  simp only [conicalInv]
  rw [h1, h3, conical, smul_inv_smul₀ (Real.sqrt_pos.2 h2).ne']

/-- The second map is inverse to the first one. -/
theorem conical_conicalInv {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    conical (conicalInv q) = q := by
  have h1 : 0 < 1 - (2 * q.2 - 1) ^ 2 := by nlinarith [hq.2.1, hq.2.2]
  have h2 : 0 < 1 - ‖q.1‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hq.1
    nlinarith [norm_nonneg q.1]
  refine Prod.ext ?_ ?_
  · have h3 := coneWidth_pos (conicalInv q).2
    have h4 : coneWidth (conicalInv q).2 + ‖(conicalInv q).1‖ ^ 2 =
        coneWidth (conicalInv q).2 / (1 - ‖q.1‖ ^ 2) := by
      have h5 : (conicalInv q).1 = √(coneWidth (conicalInv q).2 / (1 - ‖q.1‖ ^ 2)) • q.1 := rfl
      rw [h5, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [conical, h4]
    exact inv_smul_smul₀ (Real.sqrt_pos.2 (div_pos h3 h2)).ne' _
  · have h3 : 1 + (conicalInv q).2 ^ 2 = (1 - (2 * q.2 - 1) ^ 2)⁻¹ := by
      simp only [conicalInv]
      rw [div_pow, Real.sq_sqrt h1.le]
      field_simp
      ring
    simp only [conical]
    rw [h3, Real.sqrt_inv, div_inv_eq_mul]
    simp only [conicalInv]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 h1).ne']
    ring

/-- The diffeomorphism is a window. -/
theorem isWindow_conical : IsWindow (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1) conical :=
  isWindow_of_leftInverse contDiff_conical (fun q => contDiffAt_conicalInv (conical_mem q))
    conicalInv_conical conical_mem

/-- The diffeomorphism maps onto the inside of the cylinder. -/
theorem range_conical : range conical = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
  isWindow_conical.range_subset.antisymm fun q hq => ⟨conicalInv q, conical_conicalInv hq⟩

/-- The set `C` has a standard collar in the solid cylinder: it is vertical near the two discs, and
near the side wall it consists of the half-planes through the axis over the points of `P`. -/
structure HasCollar (P : Set ℂ) (ε : ℝ) (C : Set (ℂ × ℝ)) : Prop where
  bottom : ∀ z t, ‖z‖ ≤ 1 → 0 ≤ t → t ≤ ε → ((z, t) ∈ C ↔ (z, 0) ∈ C)
  top : ∀ z t, ‖z‖ ≤ 1 → 1 - ε ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ (z, 1) ∈ C)
  wall : ∀ z t, 1 - ε ≤ ‖z‖ → ‖z‖ ≤ 1 → 0 ≤ t → t ≤ 1 → ((z, t) ∈ C ↔ z / ‖z‖ ∈ P)

/-- Far above and below, the diffeomorphism comes near to the two discs. -/
theorem conical_snd_near {q : ℂ × ℝ} {ε : ℝ} (hε : 0 < ε) (h : 1 / ε ≤ q.2 ^ 2) :
    (0 < q.2 → 1 - ε ≤ (conical q).2) ∧ (q.2 < 0 → (conical q).2 ≤ ε) := by
  have h1 : 0 < √(1 + q.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(1 + q.2 ^ 2) ^ 2 = 1 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : 1 ≤ ε * q.2 ^ 2 := by
    rw [div_le_iff₀ hε] at h
    linarith
  have h4 : |q.2| ≤ √(1 + q.2 ^ 2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  have h5 : 1 - ε ≤ |q.2| / √(1 + q.2 ^ 2) := by
    rw [le_div_iff₀ h1]
    have h6 : (1 - ε) * √(1 + q.2 ^ 2) ^ 2 ≤ |q.2| * √(1 + q.2 ^ 2) := by
      have h7 := mul_le_mul_of_nonneg_left h4 (abs_nonneg q.2)
      rw [← pow_two, sq_abs] at h7
      nlinarith
    rw [pow_two, ← mul_assoc] at h6
    exact le_of_mul_le_mul_right h6 h1
  constructor <;> intro h0 <;> simp only [conical]
  · rw [abs_of_pos h0] at h5
    linarith
  · rw [abs_of_neg h0, neg_div] at h5
    linarith

/-- Far from the axis, the diffeomorphism comes near to the side wall. -/
theorem le_norm_conical {q : ℂ × ℝ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (h : coneWidth q.2 ≤ ε * ‖q.1‖ ^ 2) : 1 - ε ≤ ‖(conical q).1‖ := by
  have h1 := coneWidth_add_pos q
  refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_conical_sq, le_div_iff₀ h1]
  have h2 : (1 - ε) ^ 2 * (1 + ε) ≤ 1 := by
    rw [show (1 - ε) ^ 2 * (1 + ε) = (1 - ε) * (1 - ε ^ 2) by ring]
    exact mul_le_one₀ (by linarith) (by nlinarith) (by nlinarith)
  calc (1 - ε) ^ 2 * (coneWidth q.2 + ‖q.1‖ ^ 2)
      ≤ (1 - ε) ^ 2 * ((1 + ε) * ‖q.1‖ ^ 2) := by gcongr; linarith
    _ = (1 - ε) ^ 2 * (1 + ε) * ‖q.1‖ ^ 2 := by ring
    _ ≤ ‖q.1‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) h2

/-- Scaling does not change the direction of a complex number. -/
theorem smul_div_norm_smul {c : ℝ} (hc : 0 < c) (w : ℂ) : c • w / (‖c • w‖ : ℂ) = w / ‖w‖ := by
  rw [norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]

/-- **Collars are cones** outside a ball, and such a cone contains a horizontal direction only if
this is one of the points of `P`. -/
theorem HasCollar.exists_cone {P : Set ℂ} {ε : ℝ} {C : Set (ℂ × ℝ)} (h : HasCollar P ε C)
    (hε : 0 < ε) (hε1 : ε < 1) : ∃ R : ℝ, 0 < R ∧ (∀ (q : ℂ × ℝ) (a : ℝ), R ^ 2 ≤ normSq q →
      1 ≤ a → (conical (a • q) ∈ C ↔ conical q ∈ C)) ∧
        ∀ w : ℂ, ‖w‖ = 1 → ∀ a, R ≤ a → (conical (a • (w, 0)) ∈ C ↔ w ∈ P) := by
  have h1 : 0 < 1 / ε := by positivity
  have hle : ∀ p, ‖(conical p).1‖ ≤ 1 := fun p => (mem_ball_zero_iff.1 (conical_mem p).1).le
  have h01 : ∀ p, 0 ≤ (conical p).2 ∧ (conical p).2 ≤ 1 := fun p =>
    ⟨(conical_mem p).2.1.le, (conical_mem p).2.2.le⟩
  have key : ∀ {p : ℂ × ℝ}, p.2 ^ 2 + 1 ≤ ε * ‖p.1‖ ^ 2 → (conical p ∈ C ↔ p.1 / ‖p.1‖ ∈ P) :=
    fun {p} hp => by
      rw [← smul_div_norm_smul (inv_pos.2 (Real.sqrt_pos.2 (coneWidth_add_pos p)))]
      exact h.wall _ _ (le_norm_conical hε hε1 ((coneWidth_le _).trans hp)) (hle p) (h01 p).1
        (h01 p).2
  refine ⟨1 / ε + (1 / ε + 1) / ε + 1, by positivity, fun q a hq ha => ?_, fun w hw a ha => ?_⟩
  rotate_left
  · have h2 : 1 / ε + 1 ≤ a := by
      have : 0 ≤ (1 / ε + 1) / ε := by positivity
      linarith
    have h3 : 1 ≤ ε * a := by
      have := mul_le_mul_of_nonneg_left h2 hε.le
      rw [mul_add, mul_one_div_cancel hε.ne'] at this
      linarith
    have h4 : ((a • (w, (0 : ℝ)) : ℂ × ℝ)).1 = a • w := rfl
    rw [key, h4, smul_div_norm_smul (by linarith), hw, Complex.ofReal_one, div_one]
    rw [h4, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs, Prod.smul_snd, smul_zero]
    nlinarith
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have hn : ‖(a • q).1‖ ^ 2 = a ^ 2 * ‖q.1‖ ^ 2 := by
    rw [Prod.smul_fst, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hs : (a • q).2 ^ 2 = a ^ 2 * q.2 ^ 2 := by rw [Prod.smul_snd, smul_eq_mul, mul_pow]
  rcases le_or_gt (1 / ε) (q.2 ^ 2) with h2 | h2
  · -- above and below
    have h3 : 1 / ε ≤ (a • q).2 ^ 2 := by
      rw [hs]
      exact h2.trans (le_mul_of_one_le_left (sq_nonneg _) ha1)
    have h4 : ∀ {p : ℂ × ℝ}, 1 / ε ≤ p.2 ^ 2 → coneWidth p.2 = p.2 ^ 2 := fun {p} hp =>
      coneWidth_of_one_le (by
        have h5 : 1 < 1 / ε := by rwa [lt_div_iff₀ hε, one_mul]
        rw [← one_le_sq_iff_one_le_abs]
        linarith)
    have h5 : (conical (a • q)).1 = (conical q).1 := by
      simp only [conical]
      rw [h4 h2, h4 h3, hs, hn, ← mul_add, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0.le,
        Prod.smul_fst, mul_inv, mul_smul, smul_comm, inv_smul_smul₀ ha0.ne']
    have h6 : q.2 ≠ 0 := fun h => by
      rw [h] at h2
      norm_num at h2
      linarith
    have h7 : (a • q).2 = a * q.2 := rfl
    rcases lt_or_gt_of_ne h6 with h8 | h8
    · have key : ∀ {p : ℂ × ℝ}, 1 / ε ≤ p.2 ^ 2 → p.2 < 0 →
          (conical p ∈ C ↔ ((conical p).1, 0) ∈ C) := fun {p} hp hp0 =>
        h.bottom _ _ (hle p) (h01 p).1 ((conical_snd_near hε hp).2 hp0)
      rw [key h3 (by rw [h7]; exact mul_neg_of_pos_of_neg ha0 h8), key h2 h8, h5]
    · have key : ∀ {p : ℂ × ℝ}, 1 / ε ≤ p.2 ^ 2 → 0 < p.2 →
          (conical p ∈ C ↔ ((conical p).1, 1) ∈ C) := fun {p} hp hp0 =>
        h.top _ _ (hle p) ((conical_snd_near hε hp).1 hp0) (h01 p).2
      rw [key h3 (by rw [h7]; exact mul_pos ha0 h8), key h2 h8, h5]
  · -- near the side wall
    have h3 : q.2 ^ 2 + 1 ≤ ε * ‖q.1‖ ^ 2 := by
      have h4 : (1 / ε + (1 / ε + 1) / ε + 1) ≤ (1 / ε + (1 / ε + 1) / ε + 1) ^ 2 := by
        have : 0 ≤ 1 / ε + (1 / ε + 1) / ε := by positivity
        nlinarith
      have h5 : (1 / ε + 1) / ε ≤ ‖q.1‖ ^ 2 := by
        unfold normSq at hq
        linarith
      rw [div_le_iff₀ hε] at h5
      linarith
    rw [key h3, key (p := a • q) (by rw [hs, hn]; nlinarith), Prod.smul_fst,
      smul_div_norm_smul ha0]

end ComparisonTheorems.WehrliEmbedded
