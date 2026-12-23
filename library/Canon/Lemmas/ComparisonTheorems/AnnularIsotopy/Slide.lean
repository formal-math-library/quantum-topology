/-
Sliding the part of a plane curve on one side of a graph up or down.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.SameWord

/-!
# Sliding one side of a plane curve

Let `c` be a graph over the vertical axis. The points on one side of it move to other heights and
keep their relative position between a vertical line and the graph `c`. So a curve that does not
meet `c` is cut into two parts that slide independently of each other.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The place of the point `z` at the time `σ` when the heights move to their images under `φ` on
segments: the point keeps its relative position between the vertical line at `e` and the graph `c`.
-/
noncomputable def slide (c : ℝ → ℝ) (e : ℝ) (φ : ℝ → ℝ) (σ : ℝ) (z : ℂ) : ℂ :=
  ⟨e + (z.re - e) * ((c (z.im + σ * (φ z.im - z.im)) - e) / (c z.im - e)),
    z.im + σ * (φ z.im - z.im)⟩

variable {c φ : ℝ → ℝ} {e σ : ℝ} {z : ℂ}

/-- Points whose height is fixed do not move. -/
theorem slide_of_eq (he : c z.im ≠ e) (h : φ z.im = z.im) : slide c e φ σ z = z := by
  rw [slide, h, sub_self, mul_zero, add_zero, div_self (sub_ne_zero.2 he)]
  refine Complex.ext ?_ rfl
  simp

/-- At the beginning nothing has moved. -/
theorem slide_zero (he : c z.im ≠ e) : slide c e φ 0 z = z := by
  rw [slide, zero_mul, add_zero, div_self (sub_ne_zero.2 he)]
  refine Complex.ext ?_ rfl
  simp

/-- The place of a point after sliding, by its relative position. -/
theorem slide_re (c : ℝ → ℝ) (e : ℝ) (φ : ℝ → ℝ) (σ : ℝ) (z : ℂ) :
    (slide c e φ σ z).re =
      e + (z.re - e) / (c z.im - e) * (c (slide c e φ σ z).im - e) := by
  simp only [slide]
  ring

/-- The distance from the graph is rescaled. -/
theorem slide_re_sub (φ : ℝ → ℝ) (σ : ℝ) (he : c z.im ≠ e) :
    (slide c e φ σ z).re - c (slide c e φ σ z).im =
      (z.re - c z.im) * ((c (slide c e φ σ z).im - e) / (c z.im - e)) := by
  have h1 := sub_ne_zero.2 he
  simp only [slide]
  field_simp
  ring

/-- Sliding with the inverse map of heights leads back. -/
theorem slide_invFun_slide (he : ∀ y, c y ≠ e) (hφ : IsIncrDiffeo φ) (z : ℂ) :
    slide c e (invFun φ) 1 (slide c e φ 1 z) = z := by
  have h1 := sub_ne_zero.2 (he z.im)
  have h2 := sub_ne_zero.2 (he (φ z.im))
  have h3 := hφ.invFun_apply z.im
  simp only [slide, one_mul, add_sub_cancel, h3]
  refine Complex.ext ?_ rfl
  simp only
  field_simp
  ring

/-- Sliding back and sliding again leads to the same point. -/
theorem slide_slide_invFun (he : ∀ y, c y ≠ e) (hφ : IsIncrDiffeo φ) (z : ℂ) :
    slide c e φ 1 (slide c e (invFun φ) 1 z) = z := by
  have h1 := sub_ne_zero.2 (he z.im)
  have h2 := sub_ne_zero.2 (he (invFun φ z.im))
  have h3 := hφ.apply_invFun z.im
  simp only [slide, one_mul, add_sub_cancel, h3]
  refine Complex.ext ?_ rfl
  simp only
  field_simp
  ring

/-- The change of the horizontal scale depends smoothly on time and height. -/
theorem contDiff_scale (hc : ContDiff ℝ ∞ c) (he : ∀ y, c y ≠ e) (hφ : IsIncrDiffeo φ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (c (q.2 + q.1 * (φ q.2 - q.2)) - e) / (c q.2 - e) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 + q.1 * (φ q.2 - q.2) :=
    contDiff_snd.add (contDiff_fst.mul ((hφ.contDiff.comp contDiff_snd).sub contDiff_snd))
  exact ((hc.comp h1).sub contDiff_const).div ((hc.comp contDiff_snd).sub contDiff_const)
    fun q => sub_ne_zero.2 (he q.2)

/-- Sliding is smooth in time and place. -/
theorem contDiff_slide (hc : ContDiff ℝ ∞ c) (he : ∀ y, c y ≠ e) (hφ : IsIncrDiffeo φ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => slide c e φ q.1 q.2 := by
  have him : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
      (c (q.2.im + q.1 * (φ q.2.im - q.2.im)) - e) / (c q.2.im - e) :=
    (contDiff_scale hc he hφ).comp (contDiff_fst.prodMk him)
  exact contDiff_mk (contDiff_const.add ((hre.sub contDiff_const).mul h1))
    (him.add (contDiff_fst.mul ((hφ.contDiff.comp him).sub him)))

/-- The velocity of a curve after sliding: if the curve is not horizontal it is not horizontal
afterwards, and if it is horizontal its horizontal velocity is rescaled. -/
theorem deriv_slide_ne_zero (hc : ContDiff ℝ ∞ c) (he : ∀ y, c y ≠ e) (hφ : IsIncrDiffeo φ)
    (hσ : σ ∈ Icc (0 : ℝ) 1) {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (t : ℝ) :
    (deriv y t ≠ 0 → (deriv (fun t => slide c e φ σ ⟨x t, y t⟩) t).im ≠ 0) ∧
      (deriv y t = 0 → deriv x t ≠ 0 →
        (deriv (fun t => slide c e φ σ ⟨x t, y t⟩) t).re ≠ 0) := by
  let R : ℝ → ℝ := fun y => (c (y + σ * (φ y - y)) - e) / (c y - e)
  have hR : ContDiff ℝ ∞ R := (contDiff_scale hc he hφ).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t =>
    ((hf.differentiable (by simp)) t).hasDerivAt
  have h1 : deriv (fun t => slide c e φ σ ⟨x t, y t⟩) t =
      ⟨deriv (fun t => e + (x t - e) * R (y t)) t,
        deriv (fun t => y t + σ * (φ (y t) - y t)) t⟩ :=
    deriv_mk (contDiff_const.add ((hx.sub contDiff_const).mul (hR.comp hy)))
      (hy.add (contDiff_const.mul ((hφ.contDiff.comp hy).sub hy))) t
  rw [h1]
  constructor
  · intro hy0
    have h2 : HasDerivAt (fun t => y t + σ * (φ (y t) - y t))
        (deriv y t + σ * (deriv φ (y t) * deriv y t - deriv y t)) t :=
      (hd hy t).add ((((hφ.hasDerivAt (y t)).comp t (hd hy t)).sub (hd hy t)).const_mul σ)
    have h3 : deriv y t + σ * (deriv φ (y t) * deriv y t - deriv y t) =
        (1 + σ * (deriv φ (y t) - 1)) * deriv y t := by ring
    have h4 := add_mul_sub_lt hσ zero_lt_one (hφ.deriv_pos (y t))
    simp only [zero_add, mul_zero, sub_self] at h4
    simp only
    rw [h2.deriv, h3]
    exact mul_ne_zero h4.ne' hy0
  · intro hy0 hx0
    have h2 : HasDerivAt (fun t => e + (x t - e) * R (y t))
        (deriv x t * R (y t) + (x t - e) * (deriv R (y t) * deriv y t)) t :=
      (((hd hx t).sub_const e).mul ((hd hR (y t)).comp t (hd hy t))).const_add e
    simp only
    rw [h2.deriv, hy0, mul_zero, mul_zero, add_zero]
    exact mul_ne_zero hx0 (div_ne_zero (sub_ne_zero.2 (he _)) (sub_ne_zero.2 (he _)))

/-- A height that moves under an increasing map moves at all times. -/
theorem apply_ne_of_ne {χ : ℝ → ℝ} (hχ : StrictMono χ) {y σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hy : χ y ≠ y) : χ (y + σ * (χ y - y)) ≠ y + σ * (χ y - y) := by
  intro h
  rcases hy.lt_or_gt with h1 | h1
  · have h2 : y + σ * (χ y - y) ≤ y := by nlinarith [hσ.1]
    have h3 : χ y ≤ y + σ * (χ y - y) := by nlinarith [hσ.2]
    rcases h2.lt_or_eq with h4 | h4
    · have := hχ h4
      linarith
    · rw [h4] at h
      exact hy h
  · have h2 : y ≤ y + σ * (χ y - y) := by nlinarith [hσ.1]
    have h3 : y + σ * (χ y - y) ≤ χ y := by nlinarith [hσ.2]
    rcases h2.lt_or_eq with h4 | h4
    · have := hχ h4
      linarith
    · rw [← h4] at h
      exact hy h

/-- An increasing map that fixes all numbers outside an interval maps the interval to itself. -/
theorem apply_mem_Ioo {χ : ℝ → ℝ} (hχ : StrictMono χ) {a b : ℝ} (hfix : ∀ y ∉ Ioo a b, χ y = y)
    {y : ℝ} (hy : y ∈ Ioo a b) : χ y ∈ Ioo a b := by
  by_contra h
  exact h ((hχ.injective (hfix _ h)).symm ▸ hy)

end ComparisonTheorems.AnnularIsotopy
