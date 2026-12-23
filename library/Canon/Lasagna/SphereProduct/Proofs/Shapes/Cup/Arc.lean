/-
The arc of a cup of a cable below the old strands.
-/
import Canon.Lasagna.Cable
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The arc of a cup

The new pair of a cable with a further pair lies outside the old strands, so it is joined by an
arc around them through the lower half disc.  The modulus of the arc leaves both ends by a small
multiple of the sine of the angle: so near its ends the arc is nowhere vertical, and a curve that
descends at an end never has the vector `I` as its velocity.  The arc may be run from either end;
`σ` is the direction of the strand at the end where it stops.

## Main definitions and results

* `Lasagna.Cup.point σ c₀ c₁`: the arc from modulus `c₀` to modulus `c₁`.
* `Lasagna.cupArc k i`: the arc of the cup of a further pair, `Lasagna.cupBound k i` a bound.
* `Lasagna.Cup.angle σ`: the angle along the arc, smooth off a half line.
* `Lasagna.cupArc_ne_of_im_nonneg`, `Lasagna.cupArc_ne_of_norm`, `Lasagna.exists_cupArc_strip`:
  places off the arc.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Lasagna

namespace Cup

/-- The amplitude of the sine in the modulus of the arc. -/
def margin (c₀ c₁ : ℝ) : ℝ := (1 - max c₀ c₁) / 4

/-- The modulus of the arc at the angle `t`. -/
def modulus (c₀ c₁ t : ℝ) : ℝ :=
  c₀ + margin c₀ c₁ * Real.sin t + (c₁ - c₀) * (1 - Real.cos t) / 2

/-- The arc from `-σ c₀` through the lower half plane to `σ c₁`. -/
def point (σ c₀ c₁ t : ℝ) : ℂ :=
  ⟨-σ * (modulus c₀ c₁ t * Real.cos t), -(modulus c₀ c₁ t * Real.sin t)⟩

/-- The reflection that makes the arc start at the angle `0` and run anticlockwise. -/
def flipPlace (σ : ℝ) (z : ℂ) : ℂ := ⟨-σ * z.re, -z.im⟩

/-- The angle along the arc. -/
def angle (σ : ℝ) (z : ℂ) : ℝ := Real.pi / 2 + (-Complex.I * flipPlace σ z).arg

/-- The plane without the half line opposite to the middle of the arc. -/
def slit (σ : ℝ) : Set ℂ := (fun z => -Complex.I * flipPlace σ z) ⁻¹' Complex.slitPlane

variable {σ c₀ c₁ : ℝ} (h₀ : c₀ ∈ Ico (1 / 2 : ℝ) 1) (h₁ : c₁ ∈ Ico (1 / 2 : ℝ) 1)

theorem contDiff_point : ContDiff ℝ ∞ (point σ c₀ c₁) := by
  have hR : ContDiff ℝ ∞ (modulus c₀ c₁) :=
    ((contDiff_const.add (contDiff_const.mul Real.contDiff_sin)).add
      ((contDiff_const.mul (contDiff_const.sub Real.contDiff_cos)).div_const 2))
  have e : point σ c₀ c₁ = fun t => ((-σ * (modulus c₀ c₁ t * Real.cos t) : ℝ) : ℂ) +
      ((-(modulus c₀ c₁ t * Real.sin t) : ℝ) : ℂ) * Complex.I :=
    funext fun t => (Complex.mk_eq_add_mul_I _ _)
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hR.mul Real.contDiff_cos))).add
    ((Complex.ofRealCLM.contDiff.comp (hR.mul Real.contDiff_sin).neg).mul contDiff_const)

include h₀ h₁ in
theorem margin_mem : margin c₀ c₁ ∈ Ioc (0 : ℝ) (1 / 8) := by
  have h : max c₀ c₁ < 1 := max_lt h₀.2 h₁.2
  have h' : (1 / 2 : ℝ) ≤ max c₀ c₁ := h₀.1.trans (le_max_left _ _)
  unfold margin
  constructor <;> linarith

include h₀ h₁ in
theorem modulus_mem (t : ℝ) : modulus c₀ c₁ t ∈ Icc (3 / 8 : ℝ) (max c₀ c₁ + margin c₀ c₁) := by
  obtain ⟨hm, hm'⟩ := margin_mem h₀ h₁
  have hs := Real.neg_one_le_sin t
  have hs' := Real.sin_le_one t
  have hc := Real.neg_one_le_cos t
  have hc' := Real.cos_le_one t
  have hu : c₀ + (c₁ - c₀) * (1 - Real.cos t) / 2 ∈ Icc (min c₀ c₁) (max c₀ c₁) := by
    have e : c₀ + (c₁ - c₀) * (1 - Real.cos t) / 2 =
        (1 - (1 - Real.cos t) / 2) * c₀ + (1 - Real.cos t) / 2 * c₁ := by ring
    rw [e]
    exact (convex_Icc (min c₀ c₁) (max c₀ c₁)) (x := c₀) ⟨min_le_left _ _, le_max_left _ _⟩
      (y := c₁) ⟨min_le_right _ _, le_max_right _ _⟩ (a := 1 - (1 - Real.cos t) / 2)
      (b := (1 - Real.cos t) / 2) (by linarith) (by linarith) (by ring)
  have hmin : (1 / 2 : ℝ) ≤ min c₀ c₁ := le_min h₀.1 h₁.1
  unfold modulus
  constructor <;> nlinarith [hu.1, hu.2]

include h₀ h₁ in
theorem modulus_pos (t : ℝ) : 0 < modulus c₀ c₁ t := by
  linarith [(modulus_mem h₀ h₁ t).1]

theorem norm_point (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ‖point σ c₀ c₁ t‖ = |modulus c₀ c₁ t| := by
  rw [← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [point]
  have := Real.cos_sq_add_sin_sq t
  rcases hσ with rfl | rfl <;> linear_combination (modulus c₀ c₁ t ^ 2) * this

theorem point_ends : point σ c₀ c₁ 0 = ((-σ * c₀ : ℝ) : ℂ) ∧
    point σ c₀ c₁ Real.pi = ((σ * c₁ : ℝ) : ℂ) := by
  constructor <;> apply Complex.ext <;> simp [point, modulus]
  ring

/-- The arc run from the other end. -/
theorem point_reverse (t : ℝ) : point (-1) c₁ c₀ t = point 1 c₀ c₁ (Real.pi - t) := by
  have hm : margin c₁ c₀ = margin c₀ c₁ := by rw [margin, margin, max_comm]
  have hR : modulus c₁ c₀ t = modulus c₀ c₁ (Real.pi - t) := by
    simp only [modulus, hm, Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  apply Complex.ext <;> simp [point, hR, Real.cos_pi_sub, Real.sin_pi_sub]

include h₀ h₁ in
theorem im_point_neg {t : ℝ} (ht : 0 < Real.sin t) : (point σ c₀ c₁ t).im < 0 := by
  simpa [point] using mul_pos (modulus_pos h₀ h₁ t) ht

include h₀ h₁ in
theorem im_point_pos {t : ℝ} (ht : Real.sin t < 0) : 0 < (point σ c₀ c₁ t).im := by
  simpa [point] using mul_neg_of_pos_of_neg (modulus_pos h₀ h₁ t) ht

theorem flipPlace_point (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : flipPlace σ (point σ c₀ c₁ t) =
    (modulus c₀ c₁ t : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  apply Complex.ext <;> rcases hσ with rfl | rfl <;>
    simp [flipPlace, point, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

include h₀ h₁ in
/-- The angle of a point of the arc. -/
theorem angle_point (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (ht : t ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2)) :
    point σ c₀ c₁ t ∈ slit σ ∧ angle σ (point σ c₀ c₁ t) = t := by
  have hR := modulus_pos h₀ h₁ t
  have e : -Complex.I * flipPlace σ (point σ c₀ c₁ t) = (modulus c₀ c₁ t : ℂ) *
      Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [flipPlace_point hσ, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      show ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; rfl,
      Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    ring
  have harg : (-Complex.I * flipPlace σ (point σ c₀ c₁ t)).arg = t - Real.pi / 2 := by
    rw [e, Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨?_, by rw [angle, harg]; ring⟩
  rw [slit, mem_preimage, Complex.mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [harg] at h
    linarith [ht.2]
  · have := congrArg norm h
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real] at this
    simp [hR.ne'] at this

theorem isOpen_slit (σ : ℝ) : IsOpen (slit σ) := by
  refine Complex.isOpen_slitPlane.preimage (continuous_const.mul ?_)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul Complex.continuous_re).prodMk Complex.continuous_im.neg)

theorem contDiffAt_angle {z : ℂ} (hz : z ∈ slit σ) : ContDiffAt ℝ ∞ (angle σ) z := by
  have hflip : ContDiff ℝ ∞ (flipPlace σ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.mul Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff.neg)
  have h : ContDiffAt ℝ ∞
      (fun w : ℂ => Complex.imCLM (Complex.log (-Complex.I * flipPlace σ w))) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z
      (ContDiffAt.comp z (g := Complex.log) (f := fun w => -Complex.I * flipPlace σ w)
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
        ((contDiff_const (c := -Complex.I)).mul hflip).contDiffAt)
  refine ((contDiffAt_const (c := Real.pi / 2)).add h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => ?_)
  simp [angle, Complex.log_im]

include h₀ h₁ in
/-- Different angles give different points. -/
theorem point_injective (hσ : σ = 1 ∨ σ = -1) {s t : ℝ}
    (hs : s ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2))
    (ht : t ∈ Ioo (-(Real.pi / 2)) (3 * Real.pi / 2))
    (h : point σ c₀ c₁ s = point σ c₀ c₁ t) : s = t := by
  rw [← (angle_point h₀ h₁ hσ hs).2, h, (angle_point h₀ h₁ hσ ht).2]

include h₀ h₁ in
/-- Near its start the arc is not vertical. -/
theorem deriv_point_re_ne_zero (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : |t| ≤ margin c₀ c₁ / 4) :
    (deriv (point σ c₀ c₁) t).re ≠ 0 := by
  obtain ⟨hm, hm'⟩ := margin_mem h₀ h₁
  obtain ⟨hR0, hR1⟩ := modulus_mem h₀ h₁ t
  have hmax : max c₀ c₁ < 1 := max_lt h₀.2 h₁.2
  have hd : HasDerivAt (fun s => (point σ c₀ c₁ s).re)
      (-σ * ((margin c₀ c₁ * Real.cos t + (c₁ - c₀) * Real.sin t / 2) * Real.cos t +
        modulus c₀ c₁ t * (-Real.sin t))) t := by
    have hR : HasDerivAt (modulus c₀ c₁)
        (margin c₀ c₁ * Real.cos t + (c₁ - c₀) * Real.sin t / 2) t := by
      have := (((Real.hasDerivAt_sin t).const_mul (margin c₀ c₁)).const_add c₀).add
        ((((Real.hasDerivAt_cos t).const_sub 1).const_mul (c₁ - c₀)).div_const 2)
      exact this.congr_deriv (by ring)
    exact (hR.mul (Real.hasDerivAt_cos t)).const_mul (-σ)
  have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((contDiff_point (σ := σ) (c₀ := c₀) (c₁ := c₁)).differentiable (by simp) t).hasDerivAt).unique hd
  rw [Complex.reCLM_apply] at h
  rw [h]
  refine mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (ne_of_gt ?_)
  have hs : |Real.sin t| ≤ margin c₀ c₁ / 4 := Real.abs_sin_le_abs.trans ht
  have hc : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hc1 := Real.cos_le_one t
  have ht2 : t ^ 2 ≤ 1 / 16 := by
    nlinarith [abs_le.1 ht]
  have hc9 : (31 / 32 : ℝ) ≤ Real.cos t := by linarith
  have hd' : |c₁ - c₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith [h₀.2, h₁.1], by linarith [h₀.1, h₁.2]⟩
  have hA : |(c₁ - c₀) / 2 * Real.cos t - modulus c₀ c₁ t| ≤ 3 / 2 :=
    abs_le.2 ⟨by nlinarith [abs_le.1 hd'], by nlinarith [abs_le.1 hd']⟩
  have hB : -(margin c₀ c₁ / 4 * (3 / 2)) ≤
      Real.sin t * ((c₁ - c₀) / 2 * Real.cos t - modulus c₀ c₁ t) := by
    have := (abs_mul (Real.sin t) _).trans_le (mul_le_mul hs hA (abs_nonneg _) (by positivity))
    exact (abs_le.1 this).1
  have hC : margin c₀ c₁ * (31 / 32) ^ 2 ≤ margin c₀ c₁ * Real.cos t ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hc9 2) hm.le
  nlinarith [hB, hC]

end Cup

/-! ### The cup of a further pair -/

variable {m : ℕ} (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m)

/-- The arc of the cup of a further pair along the `i`-th component, from the new strand directed
against the component through the lower half disc to the other. -/
def cupArc (t : ℝ) : ℂ := Cup.point 1 (copyRadius (k.2 i)) (copyRadius (k.1 i)) t

/-- A bound for the moduli of the points of the arc. -/
def cupBound : ℝ := (1 + max (copyRadius (k.2 i)) (copyRadius (k.1 i))) / 2

theorem copyRadius_mem_Ico (j : ℕ) : copyRadius j ∈ Ico (1 / 2 : ℝ) 1 := by
  rw [copyRadius]
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith

theorem continuous_cupArc : Continuous (cupArc k i) := Cup.contDiff_point.continuous

/-- The ends of the arc. -/
theorem cupArc_ends : cupArc k i 0 = ((-copyRadius (k.2 i) : ℝ) : ℂ) ∧
    cupArc k i Real.pi = (copyRadius (k.1 i) : ℂ) := by
  obtain ⟨h, h'⟩ := Cup.point_ends (σ := 1) (c₀ := copyRadius (k.2 i)) (c₁ := copyRadius (k.1 i))
  exact ⟨h.trans (by simp), h'.trans (by simp)⟩

/-- Between the ends the arc is below the axis. -/
theorem cupArc_im_neg {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : (cupArc k i t).im < 0 :=
  Cup.im_point_neg (copyRadius_mem_Ico _) (copyRadius_mem_Ico _)
    (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)

/-- A point on or above the axis off the new places is off the arc. -/
theorem cupArc_ne_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im)
    (h0 : z ≠ ((-copyRadius (k.2 i) : ℝ) : ℂ)) (h1 : z ≠ (copyRadius (k.1 i) : ℂ)) :
    z ∉ cupArc k i '' Icc 0 Real.pi := by
  rintro ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · exact h0 (cupArc_ends k i).1
  rcases eq_or_lt_of_le ht.2 with rfl | h'
  · exact h1 (cupArc_ends k i).2
  · linarith [cupArc_im_neg k i ⟨h, h'⟩]

theorem cupBound_lt_one : cupBound k i < 1 := by
  have := max_lt (copyRadius_mem_Ico (k.2 i)).2 (copyRadius_mem_Ico (k.1 i)).2
  unfold cupBound
  linarith

/-- A point of modulus at least the bound is off the arc. -/
theorem cupArc_ne_of_norm {z : ℂ} (hz : cupBound k i ≤ ‖z‖) :
    z ∉ cupArc k i '' Icc 0 Real.pi := by
  rintro ⟨t, -, rfl⟩
  have h₀ := copyRadius_mem_Ico (k.2 i)
  have h₁ := copyRadius_mem_Ico (k.1 i)
  obtain ⟨-, hR⟩ := Cup.modulus_mem h₀ h₁ t
  rw [cupArc, Cup.norm_point (.inl rfl), abs_of_pos (Cup.modulus_pos h₀ h₁ t), cupBound] at hz
  have := max_lt h₀.2 h₁.2
  unfold Cup.margin at hR
  linarith

/-- Below an interval of the axis between the new places a strip is off the arc. -/
theorem exists_cupArc_strip {x y : ℝ} (hx : -copyRadius (k.2 i) < x)
    (hy : y < copyRadius (k.1 i)) :
    ∃ δ > 0, ∀ z : ℂ, z.re ∈ Icc x y → -δ ≤ z.im → z ∉ cupArc k i '' Icc 0 Real.pi := by
  set K := Icc (0 : ℝ) Real.pi ∩ (fun t => (cupArc k i t).re) ⁻¹' Icc x y
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_Icc.preimage (Complex.continuous_re.comp (continuous_cupArc k i)))
  have hneg : ∀ t ∈ K, (cupArc k i t).im < 0 := by
    rintro t ⟨⟨ht0, ht1⟩, hre⟩
    refine cupArc_im_neg k i ⟨lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_⟩ <;> rintro rfl
    · rw [mem_preimage, (cupArc_ends k i).1, Complex.ofReal_re] at hre
      linarith [hre.1]
    · rw [mem_preimage, (cupArc_ends k i).2, Complex.ofReal_re] at hre
      linarith [hre.2]
  obtain ⟨δ, hδ, hlt⟩ := hK.exists_forall_le' (a := 0)
    ((Complex.continuous_im.comp (continuous_cupArc k i)).neg.continuousOn)
    fun t ht => by simpa using hneg t ht
  refine ⟨δ / 2, by linarith, fun z hre him => ?_⟩
  rintro ⟨t, ht, rfl⟩
  have h := hlt t ⟨ht, hre⟩
  simp only [Pi.neg_apply, Function.comp_apply] at h
  linarith

end Lasagna

end
