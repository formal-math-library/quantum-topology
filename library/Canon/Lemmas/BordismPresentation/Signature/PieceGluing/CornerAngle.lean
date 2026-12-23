/-
The angle lift of the corner maps.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.BordismPresentation.Signature.AngleMap
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.AngleLift
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The corner maps as one map of angles

The corner maps of `Canon.Lemmas.BordismPresentation.Signature.AngleMap` move angles only.  The
bend of the half plane onto the quadrant, the identity of the fourth quadrant and the unfolding,
read through `(u, w) ↦ (-w, -u)`, in the third quadrant make one map of the plane, the angle map
of a lift with positive derivative: it can then be deformed to the identity through diffeomorphisms
of the punctured plane.

## Main definitions

* `BordismPresentation.Signature.cornerAngle`: the lift; it sends `[0, π]` onto `[0, π/2]`, is the
  identity on `[-π/2, 0]`, and on `[π, 3π/2]` is the inverse of the bend read through
  `α ↦ 3π/2 - α`.
* `BordismPresentation.Signature.cornerTurn`: its angle map.

## Main results

* `contDiff_cornerAngle`, `deriv_cornerAngle_pos`.
* `cornerTurn_of_im_nonneg`, `cornerTurn_of_re_nonneg`, `cornerTurn_of_re_nonpos`: the three
  regions.
-/

open Set Function Filter Topology Real
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Signature

/-- An angle of at most `π/16` lies in the cone where the unfolding is linear. -/
theorem four_mul_abs_sin_le_cos {φ : ℝ} (h : |φ| ≤ π / 16) : 4 * |Real.sin φ| ≤ Real.cos φ := by
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := φ), Real.abs_sin_le_abs (x := φ), pi_lt_d2,
    abs_nonneg φ, sq_abs φ]

/-- The argument is smooth off the slit. -/
theorem contDiffAt_arg_mk {z : ℝ × ℝ} (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => Complex.arg ⟨w.1, w.2⟩) z := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (Complex.equivRealProdCLM.symm z) :=
    (Complex.contDiffAt_log (n := ∞) (Complex.mem_slitPlane_iff.2 (Or.inr (by
      simpa using hz)))).restrict_scalars ℝ
  have h := Complex.imCLM.contDiff.contDiffAt.comp z
    (hlog.comp z Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [comp_apply, Complex.imCLM_apply, Complex.log_im]
  exact congrArg Complex.arg (Complex.ext (by simp) (by simp))

/-- The argument of a point of the unit circle. -/
theorem arg_mk_cos_sin {φ : ℝ} (h : φ ∈ Ioc (-π) π) :
    Complex.arg ⟨Real.cos φ, Real.sin φ⟩ = φ := by
  rw [show (⟨Real.cos φ, Real.sin φ⟩ : ℂ) = Complex.cos φ + Complex.sin φ * Complex.I from
    Complex.ext (by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im])
      (by simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im])]
  exact Complex.arg_cos_add_sin_mul_I h

/-- The angle by which the quadrant is unfolded onto the half plane, continued to the line. -/
def unfoldAngle (φ : ℝ) : ℝ :=
  if φ ≤ 0 then φ else if π / 2 ≤ φ then φ + π / 2 else
    Complex.arg ⟨(cornerUnfold (Real.cos φ, Real.sin φ)).1,
      (cornerUnfold (Real.cos φ, Real.sin φ)).2⟩

/-- The unfolding angle is the identity up to `π/16`. -/
theorem unfoldAngle_of_le {φ : ℝ} (h : φ ≤ π / 16) : unfoldAngle φ = φ := by
  by_cases h0 : φ ≤ 0
  · exact if_pos h0
  rw [unfoldAngle, if_neg h0, if_neg (by linarith [pi_pos]),
    cornerUnfold_of_le (four_mul_abs_sin_le_cos (abs_le.2 ⟨by linarith [not_le.1 h0, pi_pos], h⟩))]
  exact arg_mk_cos_sin ⟨by linarith [not_le.1 h0, pi_pos], by linarith [pi_pos]⟩

/-- The unfolding angle adds `π/2` from `7π/16` on. -/
theorem unfoldAngle_of_ge {φ : ℝ} (h : 7 * π / 16 ≤ φ) : unfoldAngle φ = φ + π / 2 := by
  by_cases h2 : π / 2 ≤ φ
  · rw [unfoldAngle, if_neg (by linarith [pi_pos]), if_pos h2]
  have hc := four_mul_abs_sin_le_cos (φ := π / 2 - φ)
    (abs_le.2 ⟨by linarith [pi_pos, not_le.1 h2], by linarith⟩)
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at hc
  rw [unfoldAngle, if_neg (by linarith [pi_pos]), if_neg h2, cornerUnfold_of_le' hc]
  have he := arg_mk_cos_sin (φ := φ + π / 2)
    ⟨by linarith [pi_pos], by linarith [not_le.1 h2]⟩
  rwa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at he

/-- A point of the open quadrant unfolds into the open half plane. -/
theorem cornerUnfold_snd_pos {w : ℝ × ℝ} (h1 : 0 < w.1) (h2 : 0 < w.2) :
    0 < (cornerUnfold w).2 := by
  simp only [cornerUnfold, if_pos (And.intro h1 h2)]
  exact div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))

/-- Inside the quadrant the cosine and the sine are positive. -/
theorem cos_sin_pos {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) : 0 < Real.cos φ ∧ 0 < Real.sin φ :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩,
    Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])⟩

/-- The unfolding angle inside the quadrant. -/
theorem eventuallyEq_unfoldAngle {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    unfoldAngle =ᶠ[𝓝 φ] fun ψ => Complex.arg ⟨(cornerUnfold (Real.cos ψ, Real.sin ψ)).1,
      (cornerUnfold (Real.cos ψ, Real.sin ψ)).2⟩ := by
  filter_upwards [Ioo_mem_nhds h.1 h.2] with ψ hψ
  rw [unfoldAngle, if_neg (not_le.2 hψ.1), if_neg (not_le.2 hψ.2)]

/-- The unfolding angle is smooth. -/
theorem contDiff_unfoldAngle : ContDiff ℝ ∞ unfoldAngle := contDiff_iff_contDiffAt.2 fun φ => by
  rcases lt_or_ge φ (π / 16) with h | h
  · exact contDiffAt_id.congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds h] with ψ hψ using unfoldAngle_of_le hψ.le)
  rcases lt_or_ge (7 * π / 16) φ with h' | h'
  · exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds h'] with ψ hψ using unfoldAngle_of_ge hψ.le)
  have hm : φ ∈ Ioo 0 (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  obtain ⟨hc, hs⟩ := cos_sin_pos hm
  refine ContDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_unfoldAngle hm)
  refine ContDiffAt.comp φ (g := fun w : ℝ × ℝ => Complex.arg ⟨w.1, w.2⟩)
    (f := fun ψ => cornerUnfold (Real.cos ψ, Real.sin ψ))
    (contDiffAt_arg_mk (cornerUnfold_snd_pos hc hs).ne') ?_
  exact (contDiffOn_cornerUnfold.contDiffAt
    (isOpen_cornerUnfoldDomain.mem_nhds (Or.inl ⟨hc, hs⟩))).comp φ
      (Real.contDiff_cos.contDiffAt.prodMk Real.contDiff_sin.contDiffAt)

/-- A point of the unit circle is its angle. -/
theorem mk_eq_cos_sin_arg {z : ℝ × ℝ} (h : z.1 ^ 2 + z.2 ^ 2 = 1) :
    z = (Real.cos (Complex.arg ⟨z.1, z.2⟩), Real.sin (Complex.arg ⟨z.1, z.2⟩)) := by
  have hn : ‖(⟨z.1, z.2⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one]
  have hne : (⟨z.1, z.2⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hn
  rw [Complex.cos_arg hne, Complex.sin_arg, hn, div_one, div_one]

/-- The unfolding angle inside the quadrant, read through the bend. -/
theorem arg_cornerMap_unfoldAngle {φ : ℝ} (h : φ ∈ Ioo 0 (π / 2)) :
    Complex.arg ⟨(cornerMap (Real.cos (unfoldAngle φ), Real.sin (unfoldAngle φ))).1,
      (cornerMap (Real.cos (unfoldAngle φ), Real.sin (unfoldAngle φ))).2⟩ = φ := by
  obtain ⟨hc, hs⟩ := cos_sin_pos h
  rw [(eventuallyEq_unfoldAngle h).eq_of_nhds, ← mk_eq_cos_sin_arg (by
    rw [sq_cornerUnfold]; exact Real.cos_sq_add_sin_sq φ),
    cornerMap_cornerUnfold hc.le hs.le]
  exact arg_mk_cos_sin ⟨by linarith [h.1, pi_pos], by linarith [h.2, pi_pos]⟩

/-- The unfolding angle has positive derivative. -/
theorem deriv_unfoldAngle_pos (φ : ℝ) : 0 < deriv unfoldAngle φ := by
  have hne : ∀ ψ, deriv unfoldAngle ψ ≠ 0 := fun ψ => by
    rcases lt_or_ge ψ (π / 16) with h | h
    · rw [(show unfoldAngle =ᶠ[𝓝 ψ] id by
        filter_upwards [gt_mem_nhds h] with x hx using unfoldAngle_of_le hx.le).deriv_eq, deriv_id]
      exact one_ne_zero
    rcases lt_or_ge (7 * π / 16) ψ with h' | h'
    · rw [(show unfoldAngle =ᶠ[𝓝 ψ] fun x => x + π / 2 by
        filter_upwards [lt_mem_nhds h'] with x hx using unfoldAngle_of_ge hx.le).deriv_eq]
      simp
    have hm : ψ ∈ Ioo 0 (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    obtain ⟨hc, hs⟩ := cos_sin_pos hm
    intro h0
    set G := fun θ : ℝ =>
      Complex.arg ⟨(cornerMap (Real.cos θ, Real.sin θ)).1,
        (cornerMap (Real.cos θ, Real.sin θ)).2⟩
    have hpos : 0 < Real.sin (unfoldAngle ψ) := by
      have h1 := mk_eq_cos_sin_arg (z := cornerUnfold (Real.cos ψ, Real.sin ψ)) (by
        rw [sq_cornerUnfold]; exact Real.cos_sq_add_sin_sq ψ)
      rw [(eventuallyEq_unfoldAngle hm).eq_of_nhds]
      exact (cornerUnfold_snd_pos hc hs).trans_eq (congrArg Prod.snd h1)
    have hval := arg_cornerMap_unfoldAngle hm
    have hsnd : (cornerMap (Real.cos (unfoldAngle ψ), Real.sin (unfoldAngle ψ))).2 ≠ 0 :=
        fun h1 => by
      simp only [cornerMap, if_pos hpos, div_eq_zero_iff, mul_eq_zero, Real.exp_ne_zero,
        Real.cos_sq_add_sin_sq, Real.sqrt_one, one_ne_zero, or_false, false_or] at h1
      exact (Real.sqrt_pos.2 (by positivity)).ne' h1
    have hGd : DifferentiableAt ℝ G (unfoldAngle ψ) :=
      (ContDiffAt.comp (unfoldAngle ψ) (g := fun w : ℝ × ℝ => Complex.arg ⟨w.1, w.2⟩)
        (f := fun θ => cornerMap (Real.cos θ, Real.sin θ)) (contDiffAt_arg_mk hsnd)
        ((contDiffOn_cornerMap.contDiffAt (isOpen_cornerMapDomain.mem_nhds (Or.inl hpos))).comp
          (unfoldAngle ψ) (Real.contDiff_cos.contDiffAt.prodMk
            Real.contDiff_sin.contDiffAt))).differentiableAt (by simp)
    have hcomp : G ∘ unfoldAngle =ᶠ[𝓝 ψ] id := by
      filter_upwards [Ioo_mem_nhds hm.1 hm.2] with x hx using arg_cornerMap_unfoldAngle hx
    have h2 := (hGd.hasDerivAt.comp ψ
      (contDiff_unfoldAngle.differentiable (by simp) ψ).hasDerivAt).deriv
    rw [hcomp.deriv_eq, deriv_id, h0, mul_zero] at h2
    exact one_ne_zero h2
  by_contra hφ
  have h1 : deriv unfoldAngle (-1) = 1 := by
    rw [(show unfoldAngle =ᶠ[𝓝 (-1 : ℝ)] id by
      filter_upwards [gt_mem_nhds (show (-1 : ℝ) < π / 16 by linarith [pi_pos])] with x hx
        using unfoldAngle_of_le hx.le).deriv_eq, deriv_id]
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge
    (contDiff_unfoldAngle.continuous_deriv (by simp)) ⟨φ, not_lt.1 hφ⟩
      ⟨-1, by rw [h1]; exact zero_le_one⟩
  exact hne c hc

/-- The unfolding angle is strictly increasing. -/
theorem strictMono_unfoldAngle : StrictMono unfoldAngle :=
  strictMono_of_deriv_pos deriv_unfoldAngle_pos

/-- The unfolding angle takes every value. -/
theorem surjective_unfoldAngle : Surjective unfoldAngle := fun s => by
  by_cases h1 : s ≤ π / 16
  · exact ⟨s, unfoldAngle_of_le h1⟩
  by_cases h2 : 7 * π / 16 + π / 2 ≤ s
  · exact ⟨s - π / 2, by rw [unfoldAngle_of_ge (by linarith)]; ring⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := π / 16) (b := 7 * π / 16)
    (by linarith [pi_pos]) contDiff_unfoldAngle.continuous.continuousOn
    (show s ∈ Icc (unfoldAngle (π / 16)) (unfoldAngle (7 * π / 16)) by
      rw [unfoldAngle_of_le le_rfl, unfoldAngle_of_ge le_rfl]
      exact ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩)
  exact ⟨t, ht⟩

/-- The bend of the half plane onto the quadrant, continued up to the angle `3π/2`. -/
def bentAngle (θ : ℝ) : ℝ :=
  if θ ≤ π then invFun unfoldAngle θ else 3 * π / 2 - unfoldAngle (3 * π / 2 - θ)

/-- The bend of the half plane onto the quadrant at an angle up to `π`. -/
theorem bentAngle_of_le {θ : ℝ} (hθ : θ ≤ π) : bentAngle θ = invFun unfoldAngle θ := if_pos hθ

/-- The inverse of the unfolding angle at a value. -/
theorem invFun_unfoldAngle_eq {s t : ℝ} (h : unfoldAngle t = s) : invFun unfoldAngle s = t := by
  rw [← h, MonotoneInterpolation.invFun_apply deriv_unfoldAngle_pos]

/-- The continued bend is the identity up to `π/16`. -/
theorem bentAngle_of_le_eq {θ : ℝ} (hθ : θ ≤ π / 16) : bentAngle θ = θ := by
  rw [bentAngle_of_le (by linarith [pi_pos]),
    invFun_unfoldAngle_eq (unfoldAngle_of_le hθ)]

/-- The continued bend is the identity from `23π/16` on. -/
theorem bentAngle_of_ge_eq {θ : ℝ} (hθ : 23 * π / 16 ≤ θ) : bentAngle θ = θ := by
  rw [bentAngle, if_neg (by linarith [pi_pos]), unfoldAngle_of_le (by linarith)]
  ring

/-- Near `π` the continued bend subtracts `π/2`. -/
theorem bentAngle_of_mem_mid {θ : ℝ} (h1 : 15 * π / 16 ≤ θ) (h2 : θ ≤ 17 * π / 16) :
    bentAngle θ = θ - π / 2 := by
  by_cases h : θ ≤ π
  · rw [bentAngle_of_le h]
    exact invFun_unfoldAngle_eq (by rw [unfoldAngle_of_ge (by linarith)]; ring)
  · rw [bentAngle, if_neg h, unfoldAngle_of_ge (by linarith)]
    ring

/-- The continued bend is smooth, with positive derivative. -/
theorem contDiffAt_bentAngle (θ : ℝ) :
    ContDiffAt ℝ ∞ bentAngle θ ∧ 0 < deriv bentAngle θ := by
  have hinv := MonotoneInterpolation.contDiffAt_invFun contDiff_unfoldAngle deriv_unfoldAngle_pos
    (surjective_unfoldAngle θ)
  rcases lt_trichotomy θ π with h | h | h
  · have he : bentAngle =ᶠ[𝓝 θ] invFun unfoldAngle := by
      filter_upwards [gt_mem_nhds h] with z hz using bentAngle_of_le hz.le
    refine ⟨hinv.congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq]
    exact MonotoneInterpolation.deriv_invFun_pos contDiff_unfoldAngle deriv_unfoldAngle_pos
      (surjective_unfoldAngle θ)
  · have he : bentAngle =ᶠ[𝓝 θ] fun z => z - π / 2 := by
      filter_upwards [Icc_mem_nhds (show 15 * π / 16 < θ by linarith [pi_pos])
        (show θ < 17 * π / 16 by linarith [pi_pos])] with z hz
      exact bentAngle_of_mem_mid hz.1 hz.2
    refine ⟨(contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq]
    simp
  · have he : bentAngle =ᶠ[𝓝 θ] fun z => 3 * π / 2 - unfoldAngle (3 * π / 2 - z) := by
      filter_upwards [lt_mem_nhds h] with z hz using if_neg (not_le.2 hz)
    have hd : HasDerivAt (fun z => 3 * π / 2 - unfoldAngle (3 * π / 2 - z))
        (deriv unfoldAngle (3 * π / 2 - θ)) θ := by
      have h1 := ((contDiff_unfoldAngle.differentiable (by simp) (3 * π / 2 - θ)).hasDerivAt.comp θ
        ((hasDerivAt_id θ).const_sub (3 * π / 2))).const_sub (3 * π / 2)
      simpa using h1
    refine ⟨(contDiffAt_const.sub (contDiff_unfoldAngle.contDiffAt.comp θ
      (contDiffAt_const.sub contDiffAt_id))).congr_of_eventuallyEq he, ?_⟩
    rw [he.deriv_eq, hd.deriv]
    exact deriv_unfoldAngle_pos _

/-- The lift of an angle map which bends `[0, π]` onto `[0, π/2]`: the continued bend, repeated
with period `2π`. -/
def cornerAngle (θ : ℝ) : ℝ :=
  θ + (bentAngle (toIcoMod two_pi_pos 0 θ) - toIcoMod two_pi_pos 0 θ)

/-- The corner angle is a lift of a map of angles. -/
theorem isAngleLift_cornerAngle : IsAngleLift cornerAngle := fun θ => by
  rw [cornerAngle, cornerAngle, toIcoMod_add_right]
  ring

/-- On `[-π/2, 0]` the corner angle is the identity. -/
theorem cornerAngle_of_nonpos {θ : ℝ} (h1 : -π / 2 ≤ θ) (h2 : θ ≤ π / 16) :
    cornerAngle θ = θ := by
  rcases le_or_gt 0 θ with h | h
  · rw [cornerAngle, (toIcoMod_eq_self two_pi_pos).2 ⟨h, by linarith [pi_pos]⟩,
      bentAngle_of_le_eq h2]
    ring
  · have he : toIcoMod two_pi_pos 0 θ = θ + 2 * π := by
      rw [← toIcoMod_add_right]
      exact (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith [pi_pos], by linarith⟩
    rw [cornerAngle, he, bentAngle_of_ge_eq (by linarith [pi_pos])]
    ring

/-- On `[0, 3π/2]` the corner angle is the continued bend. -/
theorem cornerAngle_eq_bentAngle {θ : ℝ} (h1 : 0 ≤ θ) (h2 : θ < 2 * π) :
    cornerAngle θ = bentAngle θ := by
  rw [cornerAngle, (toIcoMod_eq_self two_pi_pos).2 ⟨h1, by simpa using h2⟩]
  ring

/-- Near every point the corner angle is a translate of the continued bend or of the identity. -/
theorem eventuallyEq_cornerAngle (θ : ℝ) : cornerAngle =ᶠ[𝓝 θ] id ∨
    ∃ c, cornerAngle =ᶠ[𝓝 θ] fun z => bentAngle (z - c) + c := by
  set a := toIcoMod two_pi_pos 0 θ with ha
  have hmem : a ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico two_pi_pos 0 θ
  have hθ : θ = a + toIcoDiv two_pi_pos 0 θ • (2 * π) := (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  set c : ℝ := toIcoDiv two_pi_pos 0 θ • (2 * π) with hc
  rcases hmem.1.eq_or_lt with h0 | h0
  · refine Or.inl ?_
    filter_upwards [Ioo_mem_nhds (show θ - π / 16 < θ by linarith [pi_pos])
      (show θ < θ + π / 16 by linarith [pi_pos])] with z hz
    have hz1 : z = (z - c) + toIcoDiv two_pi_pos 0 θ • (2 * π) := by rw [← hc]; ring
    rw [id, hz1, zsmul_eq_mul, isAngleLift_cornerAngle.add_int_mul,
      cornerAngle_of_nonpos (by linarith [pi_pos, hz.1]) (by linarith [hz.2])]
  · refine Or.inr ⟨c, ?_⟩
    filter_upwards [Ioo_mem_nhds (show c < θ by linarith) (show θ < c + 2 * π by linarith [hmem.2])]
      with z hz
    have hz1 : z = (z - c) + toIcoDiv two_pi_pos 0 θ • (2 * π) := by rw [← hc]; ring
    conv_lhs => rw [hz1, zsmul_eq_mul, isAngleLift_cornerAngle.add_int_mul]
    rw [cornerAngle_eq_bentAngle (by linarith [hz.1]) (by linarith [hz.2]), hc, zsmul_eq_mul]

/-- The corner angle is smooth, with positive derivative. -/
theorem contDiff_cornerAngle : ContDiff ℝ ∞ cornerAngle :=
  contDiff_iff_contDiffAt.2 fun θ => by
    rcases eventuallyEq_cornerAngle θ with h | ⟨c, h⟩
    · exact contDiffAt_id.congr_of_eventuallyEq h
    · exact (((contDiffAt_bentAngle _).1.comp θ (contDiffAt_id.sub contDiffAt_const)).add
        contDiffAt_const).congr_of_eventuallyEq h

/-- The corner angle has positive derivative. -/
theorem deriv_cornerAngle_pos (θ : ℝ) : 0 < deriv cornerAngle θ := by
  rcases eventuallyEq_cornerAngle θ with h | ⟨c, h⟩
  · rw [h.deriv_eq, deriv_id]
    exact one_pos
  · rw [h.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact (contDiffAt_bentAngle _).2

/-- The inverse of the corner angle. -/
def cornerAngleInv : ℝ → ℝ := invFun cornerAngle

/-- The inverse of the corner angle is a left inverse. -/
theorem cornerAngleInv_cornerAngle (θ : ℝ) : cornerAngleInv (cornerAngle θ) = θ :=
  MonotoneInterpolation.invFun_apply deriv_cornerAngle_pos θ

/-- On `[0, π/2]` the inverse of the corner angle is the unfolding angle, with values in
`[0, π]`. -/
theorem cornerAngleInv_eq_unfoldAngle {φ : ℝ} (h1 : 0 ≤ φ) (h2 : φ ≤ π / 2) :
    cornerAngleInv φ = unfoldAngle φ ∧ unfoldAngle φ ∈ Icc 0 π := by
  have ha := strictMono_unfoldAngle.monotone h1
  have hb := strictMono_unfoldAngle.monotone h2
  rw [unfoldAngle_of_le (show (0 : ℝ) ≤ π / 16 by positivity)] at ha
  rw [unfoldAngle_of_ge (show 7 * π / 16 ≤ π / 2 by linarith [pi_pos])] at hb
  have hc : unfoldAngle φ ≤ π := by linarith
  refine ⟨?_, ha, hc⟩
  have he : cornerAngle (unfoldAngle φ) = φ := by
    rw [cornerAngle_eq_bentAngle ha (by linarith [pi_pos]), bentAngle_of_le hc,
      invFun_unfoldAngle_eq rfl]
  conv_lhs => rw [← he]
  rw [cornerAngleInv_cornerAngle]

/-- On `[π, 3π/2]` the corner angle is its inverse read through `α ↦ 3π/2 - α`. -/
theorem cornerAngle_reflect {α : ℝ} (h1 : π ≤ α) (h2 : α ≤ 3 * π / 2) :
    cornerAngle α = 3 * π / 2 - cornerAngleInv (3 * π / 2 - α) := by
  rw [(cornerAngleInv_eq_unfoldAngle (by linarith) (by linarith)).1,
    cornerAngle_eq_bentAngle (by linarith [pi_pos]) (by linarith [pi_pos])]
  rcases h1.eq_or_lt with rfl | h
  · rw [bentAngle_of_mem_mid (by linarith [pi_pos]) (by linarith [pi_pos]),
      unfoldAngle_of_ge (by linarith [pi_pos])]
    ring
  · rw [bentAngle, if_neg (not_le.2 h)]

/-! ### The map of the plane -/

/-- Polar coordinates: `r e^{iθ}` as a pair. -/
theorem polar_eq (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)).re = r * Real.cos θ ∧
      ((r : ℂ) * Complex.exp (θ * Complex.I)).im = r * Real.sin θ := by
  constructor <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The unfolding is homogeneous. -/
theorem cornerUnfold_mul {r : ℝ} (hr : 0 ≤ r) (w : ℝ × ℝ) :
    cornerUnfold (r * w.1, r * w.2) = (r * (cornerUnfold w).1, r * (cornerUnfold w).2) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [zero_mul]
    exact cornerUnfold_of_le (w := ((0 : ℝ), (0 : ℝ))) (by simp)
  simp only [cornerUnfold, mul_pos_iff_of_pos_left hr]
  have hle : r * w.2 ≤ 0 ↔ w.2 ≤ 0 := by
    rw [mul_nonpos_iff]
    exact ⟨fun h => by rcases h with h | h <;> linarith [h.1, h.2], fun h => Or.inl ⟨hr.le, h⟩⟩
  by_cases hw : 0 < w.1 ∧ 0 < w.2
  · have hsq : Real.sqrt ((r * w.1) ^ 2 + (r * w.2) ^ 2) =
        r * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := by
      rw [show (r * w.1) ^ 2 + (r * w.2) ^ 2 = r ^ 2 * (w.1 ^ 2 + w.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    simp only [if_pos hw, hsq, mul_div_mul_left _ _ hr.ne']
    exact Prod.ext (by ring) (by ring)
  · simp only [if_neg hw, hle]
    split_ifs
    · rfl
    · exact Prod.ext (by ring) rfl

/-- On `[0, π/2]` the unfolding moves the angle by the unfolding angle. -/
theorem cornerUnfold_polar {r φ : ℝ} (hr : 0 ≤ r) (h1 : 0 ≤ φ) (h2 : φ ≤ π / 2) :
    cornerUnfold (r * Real.cos φ, r * Real.sin φ) =
      (r * Real.cos (unfoldAngle φ), r * Real.sin (unfoldAngle φ)) := by
  have key : cornerUnfold (Real.cos φ, Real.sin φ) =
      (Real.cos (unfoldAngle φ), Real.sin (unfoldAngle φ)) := by
    rcases h1.eq_or_lt with rfl | h1
    · rw [unfoldAngle_of_le (by positivity), cornerUnfold_of_le (by simp)]
    rcases h2.eq_or_lt with rfl | h2
    · rw [unfoldAngle_of_ge (by linarith [pi_pos]), cornerUnfold_of_le' (by simp), add_halves]
      simp
    rw [(eventuallyEq_unfoldAngle ⟨h1, h2⟩).eq_of_nhds]
    exact mk_eq_cos_sin_arg (by rw [sq_cornerUnfold]; exact Real.cos_sq_add_sin_sq φ)
  rw [cornerUnfold_mul hr (Real.cos φ, Real.sin φ), key]

/-- On `[0, π]` the bend moves the angle by the corner angle. -/
theorem cornerMap_polar {r θ : ℝ} (hr : 0 ≤ r) (h1 : 0 ≤ θ) (h2 : θ ≤ π) :
    cornerMap (r * Real.cos θ, r * Real.sin θ) =
      (r * Real.cos (cornerAngle θ), r * Real.sin (cornerAngle θ)) := by
  have hmono : StrictMono cornerAngle := strictMono_of_deriv_pos deriv_cornerAngle_pos
  have h0 : cornerAngle 0 = 0 := cornerAngle_of_nonpos (by linarith [pi_pos]) (by positivity)
  have hπ : cornerAngle π = π / 2 := by
    rw [cornerAngle_eq_bentAngle pi_nonneg (by linarith [pi_pos]),
      bentAngle_of_mem_mid (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  have ha : 0 ≤ cornerAngle θ := h0 ▸ hmono.monotone h1
  have hb : cornerAngle θ ≤ π / 2 := hπ ▸ hmono.monotone h2
  obtain ⟨he, -⟩ := cornerAngleInv_eq_unfoldAngle ha hb
  rw [cornerAngleInv_cornerAngle] at he
  conv_lhs => rw [he, ← cornerUnfold_polar hr ha hb]
  rw [cornerMap_cornerUnfold (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hb⟩))
    (mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos])))]

/-- The map of the plane which bends the half plane onto the quadrant, is the identity on the
fourth quadrant and is the unfolding, read through `(u, w) ↦ (-w, -u)`, on the third. -/
def cornerTurn : ℂ → ℂ := angleMap cornerAngle

/-- The turn as a map of pairs at a point in polar coordinates. -/
theorem cornerTurn_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    (cornerTurn (r * Complex.exp (θ * Complex.I))).re = r * Real.cos (cornerAngle θ) ∧
      (cornerTurn (r * Complex.exp (θ * Complex.I))).im = r * Real.sin (cornerAngle θ) := by
  rw [cornerTurn, angleMap_exp isAngleLift_cornerAngle hr]
  exact polar_eq r _

/-- The polar coordinates of a point. -/
theorem re_im_eq_polar (z : ℂ) :
    z.re = ‖z‖ * Real.cos (Complex.arg z) ∧ z.im = ‖z‖ * Real.sin (Complex.arg z) :=
  ⟨(Complex.norm_mul_cos_arg z).symm, (Complex.norm_mul_sin_arg z).symm⟩

/-- On the upper half plane the turn is the bend. -/
theorem cornerTurn_of_im_nonneg {z : ℂ} (h : 0 ≤ z.im) :
    ((cornerTurn z).re, (cornerTurn z).im) = cornerMap (z.re, z.im) := by
  obtain ⟨hre, him⟩ := re_im_eq_polar z
  rw [hre, him, cornerMap_polar (norm_nonneg z) (Complex.arg_nonneg_iff.2 h) (Complex.arg_le_pi z)]
  obtain ⟨e1, e2⟩ := cornerTurn_polar (norm_nonneg z) (Complex.arg z)
  rw [Complex.norm_mul_exp_arg_mul_I] at e1 e2
  rw [e1, e2]

/-- On the fourth quadrant the turn is the identity. -/
theorem cornerTurn_of_re_nonneg {z : ℂ} (h : 0 ≤ z.re) (h' : z.im ≤ 0) : cornerTurn z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact angleMap_zero _
  refine angleMap_eq_self (cornerAngle_of_nonpos ?_ ?_)
  · linarith [(abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h)).1]
  · rcases h'.eq_or_lt with h'' | h''
    · have : Complex.arg z = 0 := Complex.arg_eq_zero_iff.2 ⟨h, h''⟩
      rw [this]
      positivity
    · linarith [Complex.arg_neg_iff.2 h'', pi_pos]

/-- On the third quadrant the turn is the unfolding read through `(u, w) ↦ (-w, -u)`. -/
theorem cornerTurn_of_re_nonpos {z : ℂ} (h : z.re ≤ 0) (h' : z.im ≤ 0) :
    cornerTurn z = ⟨-(cornerUnfold (-z.im, -z.re)).2, -(cornerUnfold (-z.im, -z.re)).1⟩ := by
  set φ := Complex.arg ⟨-z.im, -z.re⟩ with hφ
  have hφ1 : 0 ≤ φ := Complex.arg_nonneg_iff.2 (by simpa using h)
  have hφ2 : φ ≤ π / 2 :=
    (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using h'))).2
  have hn : ‖(⟨-z.im, -z.re⟩ : ℂ)‖ = ‖z‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply]
    congr 1
    ring
  obtain ⟨e1, e2⟩ := re_im_eq_polar ⟨-z.im, -z.re⟩
  rw [← hφ, hn] at e1 e2
  have hpair : (-z.im, -z.re) = (‖z‖ * Real.cos φ, ‖z‖ * Real.sin φ) := Prod.ext e1 e2
  have hz : z = ‖z‖ * Complex.exp (((3 * π / 2 - φ : ℝ) : ℂ) * Complex.I) := by
    obtain ⟨p1, p2⟩ := polar_eq ‖z‖ (3 * π / 2 - φ)
    refine Complex.ext ?_ ?_
    · rw [p1, show 3 * π / 2 - φ = (π / 2 - φ) + π by ring, Real.cos_add_pi,
        Real.cos_pi_div_two_sub]
      simp only at e2
      linarith
    · rw [p2, show 3 * π / 2 - φ = (π / 2 - φ) + π by ring, Real.sin_add_pi,
        Real.sin_pi_div_two_sub]
      simp only at e1
      linarith
  rw [hpair, cornerUnfold_polar (norm_nonneg z) hφ1 hφ2]
  obtain ⟨t1, t2⟩ := cornerTurn_polar (norm_nonneg z) (3 * π / 2 - φ)
  rw [← hz] at t1 t2
  have hα : cornerAngle (3 * π / 2 - φ) = 3 * π / 2 - unfoldAngle φ := by
    rw [cornerAngle_reflect (by linarith [pi_pos]) (by linarith), sub_sub_cancel,
      (cornerAngleInv_eq_unfoldAngle hφ1 hφ2).1]
  refine Complex.ext ?_ ?_
  · rw [t1, hα, show 3 * π / 2 - unfoldAngle φ = (π / 2 - unfoldAngle φ) + π by ring,
      Real.cos_add_pi, Real.cos_pi_div_two_sub]
    ring
  · rw [t2, hα, show 3 * π / 2 - unfoldAngle φ = (π / 2 - unfoldAngle φ) + π by ring,
      Real.sin_add_pi, Real.sin_pi_div_two_sub]
    ring

end BordismPresentation.Signature
