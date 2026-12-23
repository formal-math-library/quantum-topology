/-
The band of a collar of a circle in angle and height.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The band of a collar of a circle

A point of the band of a collar of width `r` is named by a point of the circle and a number `a`
with `|a| < 2`, its height being `r a / 2`.  In angle and height the collar is a positive
parametrisation of the band.

## Main definitions

* `DefectTQFT.FRS.bandPoint r φ a`: the point of the sphere.
* `DefectTQFT.FRS.discPoint w`: the plane, shrunk into the disc of radius `1 / 2`.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.isPositivePair_band`: the collar in angle and height.
* `DefectTQFT.FRS.det_discPoint_pos`: the shrinking keeps the orientation.
-/

open CategoryTheory Real
open RibbonGraphB (det3)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The point of the unit sphere over the point `φ` of the circle at the height `r a / 2`. -/
def bandPoint (r : ℝ) (φ : ℂ) (a : ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - (r / 2 * a) ^ 2) * φ.re, √(1 - (r / 2 * a) ^ 2) * φ.im, r / 2 * a)

/-- The plane, shrunk radially into the disc of radius `1 / 2`. -/
def discPoint (x y : ℝ) : ℝ × ℝ :=
  (x / (2 * √(1 + x ^ 2 + y ^ 2)), y / (2 * √(1 + x ^ 2 + y ^ 2)))

theorem sq_add_sq_discPoint (x y : ℝ) :
    (discPoint x y).1 ^ 2 + (discPoint x y).2 ^ 2 =
      (x ^ 2 + y ^ 2) / (4 * (1 + x ^ 2 + y ^ 2)) := by
  have h : √(1 + x ^ 2 + y ^ 2) ^ 2 = 1 + x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have h0 : (0 : ℝ) < √(1 + x ^ 2 + y ^ 2) := sqrt_pos.2 (by positivity)
  simp only [discPoint]
  field_simp
  rw [h]
  ring

/-- The shrunk plane lies in the disc. -/
theorem abs_discPoint_lt (x y : ℝ) : |(discPoint x y).1| < 1 / 2 ∧ |(discPoint x y).2| < 1 / 2 := by
  have h := sq_add_sq_discPoint x y
  have h' : (x ^ 2 + y ^ 2) / (4 * (1 + x ^ 2 + y ^ 2)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  constructor <;> rw [← abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), ← sq_lt_sq] <;>
    nlinarith [sq_nonneg (discPoint x y).1, sq_nonneg (discPoint x y).2]

/-- The plane is found again. -/
theorem discPoint_injective : Function.Injective fun q : ℝ × ℝ => discPoint q.1 q.2 := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h1 := congrArg (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) h
  simp only [sq_add_sq_discPoint] at h1
  have hn : x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at h1
    nlinarith
  have hs : √(1 + x ^ 2 + y ^ 2) = √(1 + x' ^ 2 + y' ^ 2) := by
    rw [add_assoc, hn, ← add_assoc]
  simp only [discPoint, hs, Prod.mk.injEq] at h
  have h0 : (2 * √(1 + x' ^ 2 + y' ^ 2)) ≠ 0 := by positivity
  exact Prod.ext ((div_left_inj' h0).1 h.1) ((div_left_inj' h0).1 h.2)

theorem contDiff_discPoint : ContDiff ℝ ∞ fun q : ℝ × ℝ => discPoint q.1 q.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * √(1 + q.1 ^ 2 + q.2 ^ 2) :=
    contDiff_const.mul ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 + q.1 ^ 2 + q.2 ^ 2).sqrt
      fun q => by positivity)
  exact (contDiff_fst.div hs fun q => by positivity).prodMk
    (contDiff_snd.div hs fun q => by positivity)

/-- The four partial derivatives of the shrinking have a positive determinant. -/
theorem det_discPoint_pos (x y : ℝ) :
    0 < deriv (fun t => (discPoint t y).1) x * deriv (fun t => (discPoint x t).2) y -
      deriv (fun t => (discPoint x t).1) y * deriv (fun t => (discPoint t y).2) x := by
  set n := √(1 + x ^ 2 + y ^ 2) with hn
  have hn0 : 0 < n := sqrt_pos.2 (by positivity)
  have hn2 : n ^ 2 = 1 + x ^ 2 + y ^ 2 := sq_sqrt (by positivity)
  have hx : HasDerivAt (fun t => √(1 + t ^ 2 + y ^ 2)) (2 * x / (2 * n)) x := by
    simpa using ((((hasDerivAt_id x).pow 2).const_add 1).add_const (y ^ 2)).sqrt
      (by simp; positivity)
  have hy : HasDerivAt (fun t => √(1 + x ^ 2 + t ^ 2)) (2 * y / (2 * n)) y := by
    simpa using (((hasDerivAt_id y).pow 2).const_add (1 + x ^ 2)).sqrt (by simp; positivity)
  have d11 : HasDerivAt (fun t => (discPoint t y).1) ((2 * n - x * (2 * (2 * x / (2 * n)))) /
      (2 * n) ^ 2) x := by
    simpa [discPoint, ← hn, Pi.div_def] using (hasDerivAt_id x).div (hx.const_mul 2) (by positivity)
  have d22 : HasDerivAt (fun t => (discPoint x t).2) ((2 * n - y * (2 * (2 * y / (2 * n)))) /
      (2 * n) ^ 2) y := by
    simpa [discPoint, ← hn, Pi.div_def] using (hasDerivAt_id y).div (hy.const_mul 2) (by positivity)
  have d12 : HasDerivAt (fun t => (discPoint x t).1) (-(x * (2 * (2 * y / (2 * n)))) /
      (2 * n) ^ 2) y := by
    simpa [discPoint, ← hn, Pi.div_def] using
      (hasDerivAt_const y x).div (hy.const_mul 2) (by positivity)
  have d21 : HasDerivAt (fun t => (discPoint t y).2) (-(y * (2 * (2 * x / (2 * n)))) /
      (2 * n) ^ 2) x := by
    simpa [discPoint, ← hn, Pi.div_def] using
      (hasDerivAt_const x y).div (hx.const_mul 2) (by positivity)
  rw [d11.deriv, d22.deriv, d12.deriv, d21.deriv]
  field_simp
  nlinarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}

/-- The points of the band are points of the sphere of height below the width. -/
theorem bandPoint_mem (hr : 0 < r ∧ r < 1) {φ : ℂ} (hφ : ‖φ‖ = 1) {a : ℝ} (ha : |a| < 2) :
    bandPoint r φ a ∈ equatorialAnnulus r := by
  have hz : |r / 2 * a| < r := by
    rw [abs_mul, abs_of_pos (by linarith [hr.1] : 0 < r / 2)]
    nlinarith [hr.1]
  have hz1 : (r / 2 * a) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (r / 2 * a), hr.2]
  have hn : φ.re ^ 2 + φ.im ^ 2 = 1 := by
    have h := Complex.sq_norm φ
    rw [hφ, Complex.normSq_apply] at h
    linarith
  refine ⟨?_, hz⟩
  show (√(1 - (r / 2 * a) ^ 2) * φ.re) ^ 2 + (√(1 - (r / 2 * a) ^ 2) * φ.im) ^ 2 +
    (r / 2 * a) ^ 2 = 1
  have := sq_sqrt (sub_nonneg.2 hz1)
  linear_combination (φ.re ^ 2 + φ.im ^ 2) * this + (1 - (r / 2 * a) ^ 2) * hn

/-- The band in the angle `q.1` and `a = q.2`. -/
theorem contMDiffAt_band (hf : IsCircleCollar X f r) {q : ℝ × ℝ} (hq : |q.2| < 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
      (fun p : ℝ × ℝ => f (bandPoint r (Complex.exp (p.1 * Complex.I)) p.2)) q := by
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have hm := bandPoint_mem hf.width (Complex.norm_exp_ofReal_mul_I q.1) hq
  refine (hs.contMDiffAt (hO.mem_nhds (hsub hm))).comp q (contMDiffAt_iff_contDiffAt.2 ?_)
  have hpos : 0 < 1 - (r / 2 * q.2) ^ 2 := by
    have h := hm.2
    have h' : |r / 2 * q.2| < r := h
    rw [← sq_abs]
    nlinarith [abs_nonneg (r / 2 * q.2), hf.width.2, hf.width.1]
  have he : (fun p : ℝ × ℝ => bandPoint r (Complex.exp (p.1 * Complex.I)) p.2) = fun p =>
      (√(1 - (r / 2 * p.2) ^ 2) * cos p.1, √(1 - (r / 2 * p.2) ^ 2) * sin p.1, r / 2 * p.2) :=
    funext fun p => by
      simp [bandPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [he]
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(1 - (r / 2 * p.2) ^ 2)) q :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => 1 - (r / 2 * p.2) ^ 2) q).sqrt hpos.ne'
  exact (h1.mul (by fun_prop)).prodMk ((h1.mul (by fun_prop)).prodMk (by fun_prop))

/-- **The collar in angle and height is positive.** -/
theorem IsCircleCollar.isPositivePair_band (hf : IsCircleCollar X f r) {q : ℝ × ℝ}
    (hq : |q.2| < 2) :
    IsPositivePair X.orientation (f (bandPoint r (Complex.exp (q.1 * Complex.I)) q.2))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
        (fun p : ℝ × ℝ => f (bandPoint r (Complex.exp (p.1 * Complex.I)) p.2)) q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
        (fun p : ℝ × ℝ => f (bandPoint r (Complex.exp (p.1 * Complex.I)) p.2)) q (0, 1)) := by
  set z := r / 2 * q.2 with hz
  set R := √(1 - z ^ 2)
  set g : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => bandPoint r (Complex.exp (p.1 * Complex.I)) p.2 with hg
  have hm : g q ∈ equatorialAnnulus r :=
    bandPoint_mem hf.width (Complex.norm_exp_ofReal_mul_I q.1) hq
  have hz1 : z ^ 2 < 1 := by
    rw [← sq_abs]
    have : |z| < r := hm.2
    nlinarith [abs_nonneg z, hf.width.2, hf.width.1]
  have hR : 0 < R := sqrt_pos.2 (sub_pos.2 hz1)
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have hfd := (hs.contMDiffAt (hO.mem_nhds (hsub hm))).mdifferentiableAt (n := ∞) (by simp)
  -- the derivative of the point of the sphere
  have hg1 : HasDerivAt (fun t => g (t, q.2)) (-(R * sin q.1), R * cos q.1, 0) q.1 := by
    have e : (fun t => g (t, q.2)) = fun t => (R * cos t, R * sin t, z) :=
      funext fun t => by
        simp [hg, bandPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, R, z]
    rw [e, ← mul_neg]
    exact ((hasDerivAt_cos q.1).const_mul R).prodMk
      (((hasDerivAt_sin q.1).const_mul R).prodMk (hasDerivAt_const q.1 z))
  set D := -(r / 2 * z) / R
  have hg2 : HasDerivAt (fun t => g (q.1, t)) (D * cos q.1, D * sin q.1, r / 2) q.2 := by
    have e : (fun t => g (q.1, t)) = fun t =>
        (√(1 - (r / 2 * t) ^ 2) * cos q.1, √(1 - (r / 2 * t) ^ 2) * sin q.1, r / 2 * t) :=
      funext fun t => by
        simp [hg, bandPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => √(1 - (r / 2 * t) ^ 2)) D q.2 := by
      have := ((((hasDerivAt_id q.2).const_mul (r / 2)).pow 2).const_sub 1).sqrt
        (show 1 - (r / 2 * id q.2) ^ 2 ≠ 0 from (sub_pos.2 hz1).ne')
      refine this.congr_deriv ?_
      simp only [id, D, R, z, Pi.pow_apply]
      push_cast
      field_simp
    rw [e]
    exact (hd.mul_const _).prodMk ((hd.mul_const _).prodMk
      (by simpa using (hasDerivAt_id q.2).const_mul (r / 2)))
  have hgd : DifferentiableAt ℝ g q := by
    have hpos : 1 - (r / 2 * q.2) ^ 2 ≠ 0 := (sub_pos.2 hz1).ne'
    simp only [hg, bandPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    fun_prop (disch := exact hpos)
  have p1 : fderiv ℝ g q (1, 0) = (-(R * sin q.1), R * cos q.1, 0) := by
    have h := hgd.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
    exact h.unique hg1
  have p2 : fderiv ℝ g q (0, 1) = (D * cos q.1, D * sin q.1, r / 2) := by
    have h := hgd.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
    exact h.unique hg2
  have hcomp : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f ∘ g) q v : EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) f (g q) (fderiv ℝ g q v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply q hfd hgd.mdifferentiableAt v
  have hpt : g q = (R * cos q.1, R * sin q.1, z) := by
    simp [hg, bandPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, R, z]
  have key := hf.positive (g q) hm (fderiv ℝ g q (1, 0)) (fderiv ℝ g q (0, 1)) (by
      rw [p1, hpt]; ring) (by
      rw [p2, hpt]
      show R * cos q.1 * (D * cos q.1) + R * sin q.1 * (D * sin q.1) + z * (r / 2) = 0
      have hRD : R * D = -(r / 2 * z) := by simp only [D]; field_simp
      linear_combination (R * D) * cos_sq_add_sin_sq q.1 + hRD) (by
      rw [p1, p2, hpt]
      have hRD : R * D = -(r / 2 * z) := by simp only [D]; field_simp
      have : det3 (R * cos q.1, R * sin q.1, z) (-(R * sin q.1), R * cos q.1, 0)
          (D * cos q.1, D * sin q.1, r / 2) = r / 2 * (R ^ 2 + z ^ 2) := by
        simp only [det3]
        linear_combination (r / 2 * R ^ 2 - z * (R * D)) * cos_sq_add_sin_sq q.1 - z * hRD
      rw [this]
      nlinarith [hf.width.1, mul_pos hR hR])
  have e1 := hcomp (1, 0)
  have e2 := hcomp (0, 1)
  exact (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 2) =>
    IsPositivePair X.orientation (f (g q)) u v) e1 e2).mpr key

end DefectTQFT.FRS

end
