/-
The open square as the open disc.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# The square and the disc

The open square `(-1, 1)²` is mapped onto the open unit disc by a closed formula which extends to
the sides without the corners.  A smooth curve which leaves the square across a side, transversally
to it, is eventually transversal to the circles about the centre.

## Main definitions

* `DefectTQFT.Plane.squareToDisc`, `DefectTQFT.Plane.discToSquare`: the two maps.

## Main results

* `DefectTQFT.Plane.eventually_deriv_normSq_ne`: transversality to the circles.
-/

open Set Filter Function Metric
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Plane

/-- The open square. -/
def openSquare : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1

theorem isOpen_openSquare : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo

/-- The product of the distances from the sides. -/
def sideProduct (s : ℝ × ℝ) : ℝ := (1 - s.1 ^ 2) * (1 - s.2 ^ 2)

/-- The square of the denominator of `squareToDisc`. -/
def discDenom (s : ℝ × ℝ) : ℝ :=
  sideProduct s ^ 2 + (s.1 * (1 - s.2 ^ 2)) ^ 2 + (s.2 * (1 - s.1 ^ 2)) ^ 2

/-- The map of the square to the disc. -/
def squareToDisc (s : ℝ × ℝ) : ℂ :=
  (√(discDenom s))⁻¹ •
    ((s.1 * (1 - s.2 ^ 2) : ℝ) + (s.2 * (1 - s.1 ^ 2) : ℝ) * Complex.I)

/-- Its inverse on the open disc. -/
def discToSquare (z : ℂ) : ℝ × ℝ :=
  (2 * (z.re / √(1 - Complex.normSq z)) / (1 + √(1 + 4 * (z.re / √(1 - Complex.normSq z)) ^ 2)),
    2 * (z.im / √(1 - Complex.normSq z)) / (1 + √(1 + 4 * (z.im / √(1 - Complex.normSq z)) ^ 2)))

theorem one_sub_sq_pos {x : ℝ} (h : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
  nlinarith [h.1, h.2]

theorem sideProduct_pos {s : ℝ × ℝ} (h : s ∈ openSquare) : 0 < sideProduct s :=
  mul_pos (one_sub_sq_pos h.1) (one_sub_sq_pos h.2)

theorem discDenom_pos {s : ℝ × ℝ} (h : s ∈ openSquare) : 0 < discDenom s := by
  have := sideProduct_pos h
  unfold discDenom
  positivity

theorem contDiff_sideProduct : ContDiff ℝ ∞ sideProduct :=
  (contDiff_const.sub (contDiff_fst.pow 2)).mul (contDiff_const.sub (contDiff_snd.pow 2))

theorem contDiff_discDenom : ContDiff ℝ ∞ discDenom :=
  ((contDiff_sideProduct.pow 2).add ((contDiff_fst.mul (contDiff_const.sub
    (contDiff_snd.pow 2))).pow 2)).add ((contDiff_snd.mul (contDiff_const.sub
      (contDiff_fst.pow 2))).pow 2)

theorem contDiffAt_squareToDisc {s : ℝ × ℝ} (h : discDenom s ≠ 0) :
    ContDiffAt ℝ ∞ squareToDisc s := by
  have h1 : 0 ≤ discDenom s := by unfold discDenom; positivity
  refine (((Real.contDiffAt_sqrt h).comp s contDiff_discDenom.contDiffAt).inv
    (Real.sqrt_pos.2 (h1.lt_of_ne h.symm)).ne').smul (ContDiff.contDiffAt ?_)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (contDiff_const.sub
    (contDiff_snd.pow 2)))).add ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul
      (contDiff_const.sub (contDiff_fst.pow 2)))).mul contDiff_const)

theorem normSq_squareToDisc {s : ℝ × ℝ} (h : discDenom s ≠ 0) :
    Complex.normSq (squareToDisc s) = 1 - sideProduct s ^ 2 / discDenom s := by
  have h1 : 0 ≤ discDenom s := by unfold discDenom; positivity
  rw [squareToDisc, Complex.normSq_apply]
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul,
    mul_zero, sub_zero, add_zero, mul_one, zero_add]
  rw [show ∀ a b c : ℝ, a * b * (a * b) + a * c * (a * c) = a ^ 2 * (b ^ 2 + c ^ 2) from
    fun a b c => by ring, inv_pow, Real.sq_sqrt h1, eq_sub_iff_add_eq, inv_mul_eq_div, ← add_div,
    div_eq_one_iff_eq h, discDenom]
  ring

theorem mapsTo_squareToDisc : MapsTo squareToDisc openSquare (ball 0 1) := fun s hs => by
  have h := normSq_squareToDisc (discDenom_pos hs).ne'
  have : 0 < sideProduct s ^ 2 / discDenom s :=
    div_pos (pow_pos (sideProduct_pos hs) 2) (discDenom_pos hs)
  rw [mem_ball_zero_iff, ← abs_norm, ← sq_lt_one_iff_abs_lt_one, ← Complex.normSq_eq_norm_sq]
  linarith

theorem discToSquare_mem (z : ℂ) : discToSquare z ∈ openSquare := by
  have key : ∀ a : ℝ, 2 * a / (1 + √(1 + 4 * a ^ 2)) ∈ Ioo (-1 : ℝ) 1 := fun a => by
    have hw : |2 * a| ≤ √(1 + 4 * a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hpos : 0 < 1 + √(1 + 4 * a ^ 2) := by positivity
    obtain ⟨h1, h2⟩ := abs_le.1 hw
    constructor
    · rw [lt_div_iff₀ hpos]; linarith
    · rw [div_lt_one hpos]; linarith
  exact ⟨key _, key _⟩

/-- The one variable part of the map is inverted. -/
theorem two_mul_div_add_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    2 * (x / (1 - x ^ 2)) / (1 + √(1 + 4 * (x / (1 - x ^ 2)) ^ 2)) = x := by
  have h := one_sub_sq_pos hx
  have h2 : √(1 + 4 * (x / (1 - x ^ 2)) ^ 2) = (1 + x ^ 2) / (1 - x ^ 2) := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    field_simp
    ring
  rw [h2]
  field_simp
  ring

theorem discToSquare_squareToDisc {s : ℝ × ℝ} (hs : s ∈ openSquare) :
    discToSquare (squareToDisc s) = s := by
  have hD := discDenom_pos hs
  have hE := sideProduct_pos hs
  have h1 := one_sub_sq_pos hs.1
  have h2 := one_sub_sq_pos hs.2
  have hden : √(1 - Complex.normSq (squareToDisc s)) = sideProduct s / √(discDenom s) := by
    rw [normSq_squareToDisc hD.ne', sub_sub_cancel, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq hE.le]
  have hre : (squareToDisc s).re / √(1 - Complex.normSq (squareToDisc s)) =
      s.1 / (1 - s.1 ^ 2) := by
    rw [hden, squareToDisc]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    have := (Real.sqrt_pos.2 hD).ne'
    rw [sideProduct]
    field_simp
  have him : (squareToDisc s).im / √(1 - Complex.normSq (squareToDisc s)) =
      s.2 / (1 - s.2 ^ 2) := by
    rw [hden, squareToDisc]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero,
      mul_one, zero_add]
    have := (Real.sqrt_pos.2 hD).ne'
    rw [sideProduct]
    field_simp
  rw [discToSquare, hre, him, two_mul_div_add_sqrt hs.1, two_mul_div_add_sqrt hs.2]

theorem squareToDisc_discToSquare {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    squareToDisc (discToSquare z) = z := by
  have hn : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z]
  have key : ∀ a : ℝ, let x := 2 * a / (1 + √(1 + 4 * a ^ 2)); x = a * (1 - x ^ 2) := fun a => by
    have hw := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 4 * a ^ 2 by positivity)
    have hpos : 0 < 1 + √(1 + 4 * a ^ 2) := by positivity
    intro x
    simp only [x]
    generalize √(1 + 4 * a ^ 2) = w at *
    field_simp
    linear_combination (-a) * hw
  have hs := discToSquare_mem z
  set r := √(1 - Complex.normSq z) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hn
  have hx : (discToSquare z).1 = z.re / r * (1 - (discToSquare z).1 ^ 2) := key _
  have hy : (discToSquare z).2 = z.im / r * (1 - (discToSquare z).2 ^ 2) := key _
  set s := discToSquare z
  have h1 := one_sub_sq_pos hs.1
  have h2 := one_sub_sq_pos hs.2
  have e1 : s.1 * (1 - s.2 ^ 2) = sideProduct s / r * z.re := by
    nth_rw 1 [hx]
    rw [sideProduct]
    ring
  have e2 : s.2 * (1 - s.1 ^ 2) = sideProduct s / r * z.im := by
    nth_rw 1 [hy]
    rw [sideProduct]
    ring
  have hE := sideProduct_pos hs
  have hD : √(discDenom s) = sideProduct s / r := by
    rw [Real.sqrt_eq_iff_eq_sq (by unfold discDenom; positivity) (by positivity), discDenom, e1,
      e2]
    field_simp
    rw [hr, Real.sq_sqrt hn.le, Complex.normSq_apply]
    ring
  rw [squareToDisc, hD, e1, e2]
  apply Complex.ext <;> simp <;> field_simp

theorem contDiffAt_discToSquare {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContDiffAt ℝ ∞ discToSquare z := by
  have hn : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z]
  have hN : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsq : ContDiffAt ℝ ∞ (fun w : ℂ => √(1 - Complex.normSq w)) z :=
    (Real.contDiffAt_sqrt hn.ne').comp z (contDiff_const.sub hN).contDiffAt
  have key : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → ContDiffAt ℝ ∞ (fun w : ℂ =>
      2 * (f w / √(1 - Complex.normSq w)) /
        (1 + √(1 + 4 * (f w / √(1 - Complex.normSq w)) ^ 2))) z := fun f hf => by
    have h1 := hf.contDiffAt.div hsq (Real.sqrt_pos.2 hn).ne'
    refine (contDiffAt_const.mul h1).div (contDiffAt_const.add
      ((Real.contDiffAt_sqrt (by positivity)).comp z
        (contDiffAt_const.add (contDiffAt_const.mul (h1.pow 2))))) (by positivity)
  exact (key _ Complex.reCLM.contDiff).prodMk (key _ Complex.imCLM.contDiff)

/-- Near a point at which it crosses a side transversally, a curve in the square has no critical
point of the squared modulus in the disc. -/
theorem eventually_deriv_normSq_ne {γ : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγ : ContDiffAt ℝ ∞ γ t₀)
    (hG : discDenom (γ t₀) ≠ 0) (hE : sideProduct (γ t₀) = 0)
    (hE' : deriv (fun t => sideProduct (γ t)) t₀ ≠ 0) :
    ∀ᶠ t in 𝓝 t₀, γ t ∈ openSquare →
      deriv (fun t => Complex.normSq (squareToDisc (γ t))) t ≠ 0 := by
  set E : ℝ → ℝ := fun t => sideProduct (γ t)
  set G : ℝ → ℝ := fun t => discDenom (γ t)
  set M : ℝ → ℝ := fun t => 2 * deriv E t * G t - E t * deriv G t with hMdef
  have hEs : ContDiffAt ℝ ∞ E t₀ := contDiff_sideProduct.contDiffAt.comp t₀ hγ
  have hGs : ContDiffAt ℝ ∞ G t₀ := contDiff_discDenom.contDiffAt.comp t₀ hγ
  have hdc : ∀ {f : ℝ → ℝ}, ContDiffAt ℝ ∞ f t₀ → ContinuousAt (deriv f) t₀ := fun {f} hf => by
    obtain ⟨u, hu, hfu⟩ := (hf.of_le (m := 1) (by simp)).contDiffOn le_rfl (by simp)
    obtain ⟨v, hvu, hv, htv⟩ := _root_.mem_nhds_iff.1 hu
    exact ((hfu.mono hvu).continuousOn_deriv_of_isOpen hv le_rfl).continuousAt
      (hv.mem_nhds htv)
  have hM : ContinuousAt M t₀ := ((continuousAt_const.mul (hdc hEs)).mul hGs.continuousAt).sub
    (hEs.continuousAt.mul (hdc hGs))
  have hM0 : M t₀ ≠ 0 := by
    simp only [hMdef, show E t₀ = 0 from hE, zero_mul, sub_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hE') hG
  obtain ⟨u, hu, hγu⟩ := (hγ.of_le (m := 1) (by simp)).contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, htv⟩ := _root_.mem_nhds_iff.1 hu
  filter_upwards [hv.mem_nhds htv, hM.eventually_ne hM0] with t ht hMt hsq
  have hd : DifferentiableAt ℝ γ t :=
    ((hγu.mono hvu).contDiffAt (hv.mem_nhds ht)).differentiableAt one_ne_zero
  have hGt : 0 < G t := discDenom_pos hsq
  have hEt : 0 < E t := sideProduct_pos hsq
  have hEd : DifferentiableAt ℝ E t :=
    ((contDiff_sideProduct.differentiable (by simp)) _).comp t hd
  have hGd : DifferentiableAt ℝ G t :=
    ((contDiff_discDenom.differentiable (by simp)) _).comp t hd
  have hev : (fun t => Complex.normSq (squareToDisc (γ t))) =ᶠ[𝓝 t]
      fun t => 1 - E t ^ 2 / G t := by
    filter_upwards [hGd.continuousAt.eventually_ne hGt.ne'] with w hw
    exact normSq_squareToDisc hw
  have h1 := ((hEd.hasDerivAt.pow 2).div hGd.hasDerivAt hGt.ne').const_sub 1
  rw [hev.deriv_eq]
  show deriv (fun v => 1 - (E ^ 2 / G) v) t ≠ 0
  rw [h1.deriv]
  refine neg_ne_zero.2 (div_ne_zero ?_ (pow_ne_zero 2 hGt.ne'))
  have : ((2 : ℕ) : ℝ) * E t ^ (2 - 1) * deriv E t * G t - E t ^ 2 * deriv G t = E t * M t := by
    simp [hMdef]
    ring
  simp only [Pi.pow_apply]
  rw [this]
  exact mul_ne_zero hEt.ne' hMt

end DefectTQFT.Plane

end
