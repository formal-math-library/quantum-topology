/-
The weighted scaling of the plane of two complex numbers onto the 3-sphere.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted scaling

The weights three and two of the trefoil act on pairs of complex numbers by
`(z, w) ↦ (μ³ z, μ² w)`.  Every pair other than zero meets the unit sphere in exactly one of its
positive multiples, which depends smoothly on the pair.

## Main definitions

* `Knot.CassonGordon.Hex.point`, `Knot.CassonGordon.Hex.weightRoot`,
  `Knot.CassonGordon.Hex.scale`, `Knot.CassonGordon.Hex.unitPoint`.

## Main results

* `Knot.CassonGordon.Hex.unitPoint_mem`, `Knot.CassonGordon.Hex.unitPoint_weighted`,
  `Knot.CassonGordon.Hex.contDiffAt_scale`.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The first complex coordinate of a point of four-space. -/
def fstC (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 0, x 1⟩

/-- The second complex coordinate of a point of four-space. -/
def sndC (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 2, x 3⟩

/-- A point of four-space from two complex numbers. -/
def point (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![z.re, z.im, w.re, w.im]

@[simp] theorem fstC_point (z w : ℂ) : fstC (point z w) = z := rfl

@[simp] theorem sndC_point (z w : ℂ) : sndC (point z w) = w := rfl

@[simp] theorem point_fstC_sndC (x : EuclideanSpace ℝ (Fin 4)) : point (fstC x) (sndC x) = x := by
  ext i
  fin_cases i <;> rfl

theorem norm_sq_point (z w : ℂ) : ‖point z w‖ ^ 2 = Complex.normSq z + Complex.normSq w := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [point, Complex.normSq_apply]
  ring

theorem contDiff_fstC : ContDiff ℝ ∞ fstC := by
  have h : fstC = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [fstC]) (by simp [fstC])
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

theorem contDiff_sndC : ContDiff ℝ ∞ sndC := by
  have h : sndC = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [sndC]) (by simp [sndC])
  rw [h]
  exact (Complex.ofRealCLM.contDiff.comp (by fun_prop)).add
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

theorem contDiff_point : ContDiff ℝ ∞ fun q : ℂ × ℂ => point q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- A cubic `r³ - b r - a` with `a` and `b` not negative, not both zero, has a positive root. -/
theorem exists_weightRoot {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ r, 0 < r ∧ r ^ 3 = a + b * r := by
  have hs : √b ≤ 1 + a + b := by nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b]
  have h0 : √b ^ 3 - b * √b - a ≤ 0 := by nlinarith [Real.sq_sqrt hb]
  have h1 : 0 ≤ (1 + a + b) ^ 3 - b * (1 + a + b) - a := by
    nlinarith [mul_nonneg ha hb, mul_nonneg ha ha, mul_nonneg hb hb]
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hs
    (f := fun r : ℝ => r ^ 3 - b * r - a) (by fun_prop) ⟨h0, h1⟩
  simp only at hr'
  refine ⟨r, lt_of_le_of_ne ((Real.sqrt_nonneg b).trans hr.1) ?_, by linarith⟩
  rintro rfl
  have hb0 : b = 0 := le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm hr.1 (Real.sqrt_nonneg b))) hb
  exact h.elim (fun ha' => ha' (by simpa using hr')) fun hb' => hb' hb0

/-- The positive root is unique. -/
theorem weightRoot_unique {a b r r' : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hr' : 0 < r')
    (h : r ^ 3 = a + b * r) (h' : r' ^ 3 = a + b * r') : r = r' := by
  have hb : b ≤ r ^ 2 := by nlinarith
  have hf : (r' - r) * (r' ^ 2 + r' * r + r ^ 2 - b) = 0 := by linear_combination h' - h
  rcases mul_eq_zero.1 hf with hf | hf
  · linarith
  · nlinarith [mul_pos hr hr']

open Classical in
/-- The positive root of `r³ = a + b r`. -/
def weightRoot (a b : ℝ) : ℝ :=
  if h : ∃ r, 0 < r ∧ r ^ 3 = a + b * r then h.choose else 1

theorem weightRoot_spec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ 0 ∨ b ≠ 0) :
    0 < weightRoot a b ∧ weightRoot a b ^ 3 = a + b * weightRoot a b := by
  rw [weightRoot, dif_pos (exists_weightRoot ha hb h)]
  exact (exists_weightRoot ha hb h).choose_spec

theorem weightRoot_eq {a b r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (h : r ^ 3 = a + b * r) :
    weightRoot a b = r := by
  have he : ∃ r, 0 < r ∧ r ^ 3 = a + b * r := ⟨r, hr, h⟩
  rw [weightRoot, dif_pos he]
  exact weightRoot_unique ha he.choose_spec.1 hr he.choose_spec.2 h

/-- The weight which carries the pair onto the sphere. -/
def scale (z w : ℂ) : ℝ := (√(weightRoot (Complex.normSq z) (Complex.normSq w)))⁻¹

theorem normSq_ne_zero_or {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) :
    Complex.normSq z ≠ 0 ∨ Complex.normSq w ≠ 0 :=
  h.imp (fun hz => fun e => hz (Complex.normSq_eq_zero.1 e))
    fun hw => fun e => hw (Complex.normSq_eq_zero.1 e)

theorem scale_pos {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) : 0 < scale z w :=
  inv_pos.2 (Real.sqrt_pos.2 (weightRoot_spec (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)
    (normSq_ne_zero_or h)).1)

/-- The point of the sphere on the weighted ray of the pair. -/
def unitPoint (z w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  point ((scale z w : ℂ) ^ 3 * z) ((scale z w : ℂ) ^ 2 * w)

theorem norm_sq_weighted (μ : ℝ) (z w : ℂ) :
    ‖point ((μ : ℂ) ^ 3 * z) ((μ : ℂ) ^ 2 * w)‖ ^ 2 =
      μ ^ 6 * Complex.normSq z + μ ^ 4 * Complex.normSq w := by
  rw [norm_sq_point, map_mul, map_mul, map_pow, map_pow, Complex.normSq_ofReal]
  ring

theorem scale_equation {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) :
    scale z w ^ 6 * Complex.normSq z + scale z w ^ 4 * Complex.normSq w = 1 := by
  obtain ⟨hr, he⟩ := weightRoot_spec (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)
    (normSq_ne_zero_or h)
  have h2 := Real.sq_sqrt hr.le
  have hs : √(weightRoot (Complex.normSq z) (Complex.normSq w)) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  set S := √(weightRoot (Complex.normSq z) (Complex.normSq w)) with hS
  have h6 : S ^ 6 = Complex.normSq z + Complex.normSq w * S ^ 2 := by
    rw [show S ^ 6 = (S ^ 2) ^ 3 by ring, h2]
    exact he
  rw [scale, ← hS]
  field_simp
  linear_combination -h6

theorem unitPoint_mem {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) :
    unitPoint z w ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, unitPoint]
  have h2 := norm_sq_weighted (scale z w) z w
  rw [scale_equation h] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- The weight is the only positive one that carries the pair onto the sphere. -/
theorem scale_eq {z w : ℂ} {μ : ℝ} (hμ : 0 < μ)
    (h : μ ^ 6 * Complex.normSq z + μ ^ 4 * Complex.normSq w = 1) : scale z w = μ := by
  have hr : weightRoot (Complex.normSq z) (Complex.normSq w) = (μ ^ 2)⁻¹ := by
    refine weightRoot_eq (Complex.normSq_nonneg z) (by positivity) ?_
    field_simp
    linear_combination -h
  rw [scale, hr, Real.sqrt_inv, Real.sqrt_sq hμ.le, inv_inv]

theorem scale_weighted {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    scale ((μ : ℂ) ^ 3 * z) ((μ : ℂ) ^ 2 * w) = scale z w / μ := by
  refine scale_eq (div_pos (scale_pos h) hμ) ?_
  rw [map_mul, map_mul, map_pow, map_pow, Complex.normSq_ofReal]
  have := scale_equation h
  field_simp
  linear_combination this

theorem unitPoint_weighted {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    unitPoint ((μ : ℂ) ^ 3 * z) ((μ : ℂ) ^ 2 * w) = unitPoint z w := by
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  rw [unitPoint, unitPoint, scale_weighted h hμ]
  congr 1 <;> push_cast <;> field_simp

/-- **The weight depends smoothly on the pair.** -/
theorem contDiffAt_scale {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => scale q.1 q.2) (z, w) := by
  set a := Complex.normSq z
  set b := Complex.normSq w
  obtain ⟨hr, he⟩ := weightRoot_spec (Complex.normSq_nonneg z) (Complex.normSq_nonneg w)
    (normSq_ne_zero_or h)
  set r := weightRoot a b
  -- the inverse of `(r, b) ↦ (r³ - b r, b)`
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 ^ 3 - q.2 * q.1, q.2)
  have hd : 3 * r ^ 2 - b ≠ 0 := by
    nlinarith [pow_pos hr 3, Complex.normSq_nonneg z, mul_pos hr hr]
  let A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((3 * r ^ 2 - b) • ContinuousLinearMap.fst ℝ ℝ ℝ - r • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    simp only [A, ContinuousLinearMap.prod_apply, sub_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk_eq_zero] at hv
    obtain ⟨h1, h2⟩ := hv
    rw [h2, mul_zero, sub_zero] at h1
    exact Prod.ext ((mul_eq_zero.1 h1).resolve_left hd) h2
  let e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
  have hF : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (r, b) := by
    have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, b) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, b) :=
      hasFDerivAt_snd
    refine (((hfst.pow 3).sub (hsnd.mul hfst)).prodMk hsnd).congr_fderiv ?_
    have he' : ∀ v, e v = A v := fun _ => rfl
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) v = A v from he' v]
    refine Prod.ext ?_ rfl
    simp [A]
    ring
  have hFc : ContDiffAt ℝ ∞ F (r, b) := by fun_prop
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : ContDiffAt ℝ ∞ (hFc.localInverse hF hn) (a, b) := by
    have h' := hFc.to_localInverse hF hn
    rwa [show F (r, b) = (a, b) from Prod.ext (by simp [F]; linear_combination he) rfl] at h'
  have hval : hFc.localInverse hF hn (a, b) = (r, b) := by
    have h' := hFc.localInverse_apply_image hF hn
    rwa [show F (r, b) = (a, b) from Prod.ext (by simp [F]; linear_combination he) rfl] at h'
  have hq : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (Complex.normSq q.1, Complex.normSq q.2)) (z, w) := by
    have : ∀ v : ℂ, Complex.normSq v = ‖v‖ ^ 2 := Complex.normSq_eq_norm_sq
    simp only [this]
    exact ((contDiff_fst.norm_sq ℝ).prodMk (contDiff_snd.norm_sq ℝ)).contDiffAt
  have hL : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => (hFc.localInverse hF hn (Complex.normSq q.1, Complex.normSq q.2)).1)
      (z, w) := (contDiffAt_fst).comp (z, w) (hinv.comp (z, w) hq)
  have hright : ∀ᶠ y in 𝓝 (a, b), F (hFc.localInverse hF hn y) = y := by
    have h' := (hFc.hasStrictFDerivAt' hF hn).eventually_right_inverse
    rwa [show F (r, b) = (a, b) from Prod.ext (by simp [F]; linear_combination he) rfl] at h'
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (z, w), scale q.1 q.2 =
      (√(hFc.localInverse hF hn (Complex.normSq q.1, Complex.normSq q.2)).1)⁻¹ := by
    have hpos : ∀ᶠ q : ℂ × ℂ in 𝓝 (z, w),
        0 < (hFc.localInverse hF hn (Complex.normSq q.1, Complex.normSq q.2)).1 :=
      hL.continuousAt.eventually (lt_mem_nhds
        (show (0 : ℝ) < (hFc.localInverse hF hn (a, b)).1 by rw [hval]; exact hr))
    have hr' : ∀ᶠ q : ℂ × ℂ in 𝓝 (z, w),
        F (hFc.localInverse hF hn (Complex.normSq q.1, Complex.normSq q.2)) =
          (Complex.normSq q.1, Complex.normSq q.2) := hq.continuousAt.eventually hright
    filter_upwards [hpos, hr'] with q hq1 hq2
    obtain ⟨h1, h2⟩ := Prod.mk.inj hq2
    rw [scale, weightRoot_eq (Complex.normSq_nonneg _) hq1]
    rw [h2] at h1
    linear_combination h1
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have h0 : 0 < (hFc.localInverse hF hn (a, b)).1 := by rw [hval]; exact hr
  exact (hL.sqrt h0.ne').inv (Real.sqrt_pos.2 h0).ne'

theorem contDiffAt_unitPoint {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => unitPoint q.1 q.2) (z, w) := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => (scale q.1 q.2 : ℂ)) (z, w) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_scale h)
  exact contDiff_point.contDiffAt.comp (z, w)
    (((hs.pow 3).mul contDiffAt_fst).prodMk ((hs.pow 2).mul contDiffAt_snd))

end Knot.CassonGordon.Hex

end
