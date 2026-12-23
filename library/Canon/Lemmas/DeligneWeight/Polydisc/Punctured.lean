/-
Closed forms on a punctured polydisc are logarithmic up to exact forms.
-/
import Canon.Lemmas.DeligneWeight.Log.Local
import Canon.Lemmas.DeligneWeight.Polydisc.ComplexExtension
import Canon.Lemmas.DeligneWeight.Polydisc.Torus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The cohomology of a punctured polydisc

Let `U` be a polydisc about `x` without the hyperplanes `z_i = 0` for `i ∈ S`, where `x_i = 0` for
`i ∈ S`.  Each closed smooth form of positive degree on `U` is, up to the exterior derivative of a
smooth form, a combination of products of the forms `dz_i / z_i` for `i ∈ S` with constant
coefficients, and these are unique.

## Main definitions

* `FurtherNotions.DeligneWeight.toTorus S x c`: the contraction of `U` to a torus.
* `FurtherNotions.DeligneWeight.constLogForm S f`: the logarithmic form with the constant coefficients
  `f`.

## Main results

* `FurtherNotions.DeligneWeight.exists_eq_constLogForm_add`
* `FurtherNotions.DeligneWeight.eq_zero_of_constLogForm_eq_extDeriv`
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d k n : ℕ} {S : Finset (Fin d)} {x : Fin d → ℂ} {r c : ℝ}

/-! ### The contraction to a torus -/

/-- The sign of a complex number is smooth off zero. -/
theorem contDiffAt_sign {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun y : ℂ => y / ‖y‖) w := by
  have h : ContDiffAt ℝ ∞ (fun y : ℂ => (‖y‖ : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  have h0 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (h.inv h0)

/-- The derivative of the sign of a complex number. -/
theorem fderiv_sign {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    fderiv ℝ (fun y : ℂ => y / ‖y‖) w v = w / ‖w‖ * ((v / w).im * Complex.I) := by
  have hd : HasFDerivAt (fun y : ℂ => y / ‖y‖) (fderiv ℝ (fun y : ℂ => y / ‖y‖) w)
      (w * Complex.exp ((0 : ℝ) * (v / w))) := by
    simpa using ((contDiffAt_sign hw).differentiableAt (by simp)).hasFDerivAt
  have he : ∀ a : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (t * a)) a 0 := fun a => by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const a).cexp
  -- the curve `w * exp (t * v / w)` has the velocity `v` at `w`
  have h1 : HasDerivAt (fun t : ℝ => w * Complex.exp (t * (v / w))) v 0 := by
    simpa [mul_div_cancel₀ v hw] using (he (v / w)).const_mul w
  refine (hd.comp_hasDerivAt (0 : ℝ) h1).unique
    (((he ((v / w).im * Complex.I)).const_mul (w / ‖w‖)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
  have h2 : Complex.exp (t * (v / w)) = (Real.exp (t * (v / w).re) : ℂ) *
      Complex.exp (t * ((v / w).im * Complex.I)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (v / w)]
    push_cast
    ring
  have h3 : ‖Complex.exp (t * ((v / w).im * Complex.I))‖ = 1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  show w * Complex.exp (t * (v / w)) / ‖w * Complex.exp (t * (v / w))‖ = _
  rw [norm_mul, h2, norm_mul, h3, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h4 : (Real.exp (t * (v / w).re) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have h5 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  push_cast
  field_simp

/-- The map of the punctured polydisc that moves each coordinate in `S` to the circle of radius `c`,
along its ray, and the other coordinates to those of `x`. -/
def toTorus (S : Finset (Fin d)) (x : Fin d → ℂ) (c : ℝ) (z : Fin d → ℂ) : Fin d → ℂ :=
  fun i => if i ∈ S then c * (z i / ‖z i‖) else x i

theorem contDiffAt_toTorus {z : Fin d → ℂ} (hz : ∀ i ∈ S, z i ≠ 0) :
    ContDiffAt ℝ ∞ (toTorus S x c) z := by
  refine contDiffAt_pi.2 fun i => ?_
  by_cases hi : i ∈ S
  · simp only [toTorus, hi, if_true]
    exact contDiffAt_const.mul
      (ContDiffAt.comp z (contDiffAt_sign (hz i hi)) (contDiff_apply ℝ ℂ i).contDiffAt)
  · simpa only [toTorus, hi, if_false] using contDiffAt_const

theorem fderiv_toTorus {z : Fin d → ℂ} (hz : ∀ i ∈ S, z i ≠ 0) (v : Fin d → ℂ) (i : Fin d) :
    fderiv ℝ (toTorus S x c) z v i =
      if i ∈ S then c * (z i / ‖z i‖) * ((v i / z i).im * Complex.I) else 0 := by
  have h := hasFDerivAt_pi'.1
    ((contDiffAt_toTorus (x := x) (c := c) hz).differentiableAt (by simp)).hasFDerivAt i
  have h1 : fderiv ℝ (toTorus S x c) z v i = fderiv ℝ (fun z => toTorus S x c z i) z v := by
    rw [h.fderiv]
    rfl
  rw [h1]
  split_ifs with hi
  · have h2 : (fun z => toTorus S x c z i) = fun z => (c : ℂ) * ((fun y : ℂ => y / ‖y‖) (z i)) := by
      funext z
      simp [toTorus, hi]
    have h3 := (HasFDerivAt.comp (g := fun y : ℂ => y / ‖y‖) z
      ((contDiffAt_sign (hz i hi)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℂ) i z)).const_mul (c : ℂ)
    rw [h2, mul_assoc, ← fderiv_sign (hz i hi)]
    exact DFunLike.congr_fun h3.fderiv v
  · have h2 : (fun z => toTorus S x c z i) = fun _ => x i := by
      funext z
      simp [toTorus, hi]
    rw [h2, fderiv_fun_const]
    rfl

/-- The segments from the points of the punctured polydisc to their images on the torus lie in
it. -/
theorem add_smul_toTorus_mem (hS : ∀ i ∈ S, x i = 0) (hc : 0 < c) (hcr : c < r) {z : Fin d → ℂ}
    (hz : z ∈ puncturedPolydisc S x r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z + t • (toTorus S x c z - z) ∈ puncturedPolydisc S x r := by
  have hr : 0 < r := hc.trans hcr
  refine ⟨?_, fun i hi h => ?_⟩
  · have h1 : toTorus S x c z ∈ ball x r := by
      refine (dist_pi_lt_iff hr).2 fun i => ?_
      by_cases hi : i ∈ S
      · have h2 : ‖z i‖ ≠ 0 := norm_ne_zero_iff.2 (hz.2 i hi)
        simpa [toTorus, hi, hS i hi, h2, abs_of_pos hc] using hcr
      · simpa [toTorus, hi] using hr
    have h2 := convex_ball x r hz.1 h1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert h2 using 1
    module
  · have h2 : 0 < ‖z i‖ := norm_pos_iff.2 (hz.2 i hi)
    have h3 : (z + t • (toTorus S x c z - z)) i = z i * ((1 - t + t * (c / ‖z i‖) : ℝ) : ℂ) := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, toTorus, hi, if_true, Complex.real_smul]
      push_cast
      ring
    rw [h3] at h
    have h4 : 0 < 1 - t + t * (c / ‖z i‖) := by
      rcases ht.1.eq_or_lt with rfl | h5
      · simp
      · have : 0 < t * (c / ‖z i‖) := by positivity
        linarith [ht.2]
    exact mul_ne_zero (hz.2 i hi) (by exact_mod_cast h4.ne') h

/-- **The contraction of the punctured polydisc to a torus**: a closed form differs from its
pull-back along the map to the torus by the exterior derivative of a smooth form. -/
theorem exists_extDeriv_eq_toTorus_sub (hS : ∀ i ∈ S, x i = 0) (hc : 0 < c) (hcr : c < r)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ ∞ β (puncturedPolydisc S x r))
    (hd : ∀ z ∈ puncturedPolydisc S x r, extDeriv β z = 0) :
    ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
      ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) ∧ ∀ z ∈ puncturedPolydisc S x r,
        extDeriv η z = (β (toTorus S x c z)).compContinuousLinearMap (fderiv ℝ (toTorus S x c) z) -
          β z := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  set H : (Fin d → ℂ) × ℝ → Fin d → ℂ := fun y => y.1 + y.2 • (toTorus S x c y.1 - y.1) with hH
  have hT : ContDiffOn ℝ ∞ (fun y : (Fin d → ℂ) × ℝ => toTorus S x c y.1) (U ×ˢ univ) :=
    fun y hy => ((contDiffAt_toTorus hy.1.2).comp y contDiffAt_fst).contDiffWithinAt
  have hHs : ContDiffOn ℝ ∞ H (U ×ˢ univ) :=
    contDiffOn_fst.add (contDiffOn_snd.smul (hT.sub contDiffOn_fst))
  obtain ⟨η, hη, h⟩ := exists_extDeriv_eq_of_homotopy (H := H) hU
    (hHs.continuousOn.isOpen_inter_preimage (hU.prod isOpen_univ) hU) hU
    (fun z hz t ht => ⟨⟨hz, mem_univ t⟩, add_smul_toTorus_mem hS hc hcr hz ht⟩)
    (hHs.mono inter_subset_left) (fun y hy => hy.2) hβ hd
  refine ⟨η, hη, fun z hz => ?_⟩
  have h0 : (fun y => H (y, 0)) = id := by
    funext y
    simp [hH]
  have h1 : (fun y => H (y, 1)) = toTorus S x c := by
    funext y
    simp [hH]
  rw [h z hz, h0, h1, fderiv_id, show H (z, 1) = toTorus S x c z from congrFun h1 z,
    show H (z, 0) = z from congrFun h0 z]
  congr 1

/-! ### Logarithmic forms with constant coefficients -/

/-- The logarithmic form with the constant coefficients `f`. -/
def constLogForm (S : Finset (Fin d)) (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (z : Fin d → ℂ) :
    (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ :=
  (f.restrictScalars ℝ).compContinuousLinearMap ((frame S z).restrictScalars ℝ)

theorem constLogForm_apply (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (z : Fin d → ℂ)
    (v : Fin n → Fin d → ℂ) : constLogForm S f z v = f fun j => frame S z (v j) := rfl

theorem frame_anchor {z : Fin d → ℂ} (hz : ∀ i ∈ S, z i ≠ 0) (v : Fin d → ℂ) :
    frame S z (anchor S z v) = v := by
  ext i
  rw [frame_apply, anchor_apply]
  split_ifs with hi
  · rw [inv_mul_cancel_left₀ (hz i hi)]
  · rw [one_mul, one_mul]

/-- A logarithmic form with constant coefficients has at most as many poles as its degree. -/
theorem isLogAt_constLogForm (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) (z : Fin d → ℂ) :
    IsLogAt S n (constLogForm S f) z := by
  refine ⟨fun _ => f, Eventually.of_forall fun w => ⟨differentiableAt_const _, fun hw v => ?_,
    fun v T hT _ => ?_⟩⟩
  · rw [constLogForm_apply]
    simp only [frame_anchor hw]
  · exact absurd (T.card_le_univ.trans_eq (Fintype.card_fin n)) (by exact_mod_cast hT.not_ge)

/-- A logarithmic form with constant coefficients is closed. -/
theorem extDeriv_constLogForm (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) {z : Fin d → ℂ}
    (hz : ∀ i ∈ S, z i ≠ 0) : extDeriv (constLogForm S f) z = 0 := by
  have key : ∀ᶠ w in 𝓝 z, ∀ v : Fin n → Fin d → ℂ,
      constLogForm S f w (fun j => anchor S w (v j)) = (fun _ => f) w v :=
    (eventually_ne_zero hz).mono fun w hw v => by
      rw [constLogForm_apply]
      simp only [frame_anchor hw]
  ext v
  have h := extDeriv_anchor hz (differentiableAt_const f) key fun j => frame S z (v j)
  simp only [anchor_frame hz] at h
  rw [h, frameDeriv, fderiv_fun_const]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem contDiffOn_constLogForm (f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (constLogForm S f) (puncturedPolydisc S x r) := by
  intro z hz
  have h1 : ContDiffAt ℝ ∞ (fun z : Fin d → ℂ => fun i => if i ∈ S then (z i)⁻¹ else 1) z := by
    refine contDiffAt_pi.2 fun i => ?_
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      exact (contDiff_apply ℝ ℂ i).contDiffAt.inv (hz.2 i hi)
    · simpa only [hi, if_false] using contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => (frame S z).restrictScalars ℝ) z :=
    ((ContinuousLinearMap.restrictScalarsL ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ ℝ).contDiff.contDiffAt.comp z
      (((ContinuousLinearMap.mul ℂ (Fin d → ℂ)).restrictScalars ℝ).contDiff.contDiffAt.comp z h1))
  have h3 := Manifold.contDiff_alternating_compContinuousLinearMap (E := Fin d → ℂ)
    (E' := Fin d → ℂ) (V := ℂ) (k := n)
  exact (h3.contDiffAt.comp z (contDiffAt_const (c := f.restrictScalars ℝ).prodMk
    h2)).contDiffWithinAt

/-! ### The cohomology of the punctured polydisc -/

/-- The projection to the coordinates in `S`. -/
def coordinates (S : Finset (Fin d)) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℂ (Fin d → ℂ) fun i => if i ∈ S then 1 else 0

theorem coordinates_apply (v : Fin d → ℂ) (i : Fin d) :
    coordinates S v i = if i ∈ S then v i else 0 := by
  show (if i ∈ S then 1 else 0) * v i = _
  split_ifs <;> simp

/-- The pull-back of an invariant form along the map to the torus has constant coefficients with
respect to the angles. -/
theorem exists_pullback_toTorus_eq (hS : ∀ i ∈ S, x i = 0) (hc : 0 < c) (hcr : c < r)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin n]→L[ℝ] ℂ}
    (hβ : ∀ s : Fin d → ℂ, (∀ i, ‖s i‖ = 1) → (∀ i ∉ S, s i = 1) →
      IsInvariantUnder (puncturedPolydisc S x r) β s) :
    ∃ f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ, f.compContinuousLinearMap (coordinates S) = f ∧
      ∀ z ∈ puncturedPolydisc S x r, ∀ v : Fin n → Fin d → ℂ,
        β (toTorus S x c z) (fun j => fderiv ℝ (toTorus S x c) z (v j)) =
          f fun j i => (v j i / z i).im * Complex.I := by
  set p : Fin d → ℂ := fun i => if i ∈ S then (c : ℂ) else x i with hp
  set l : Fin d → ℂ := fun i => if i ∈ S then c * Complex.I else 0 with hl
  have hpU : p ∈ puncturedPolydisc S x r := by
    refine ⟨(dist_pi_lt_iff (hc.trans hcr)).2 fun i => ?_, fun i hi => ?_⟩
    · by_cases hi : i ∈ S
      · simpa [hp, hi, hS i hi, abs_of_pos hc] using hcr
      · simpa [hp, hi] using hc.trans hcr
    · simpa [hp, hi] using hc.ne'
  obtain ⟨f, hf⟩ := exists_complex_extension ((β p).compContinuousLinearMap (scaling l))
  have hfS : f.compContinuousLinearMap (coordinates S) = f := by
    refine eq_of_forall_real fun u => ?_
    have h1 : (fun j => coordinates S fun i => (u j i : ℂ)) =
        fun j i => ((if i ∈ S then u j i else 0 : ℝ) : ℂ) := by
      funext j i
      rw [coordinates_apply]
      split_ifs <;> simp
    show f (fun j => coordinates S fun i => (u j i : ℂ)) = _
    rw [h1, hf, hf]
    refine congrArg (β p) (funext fun j => funext fun i => ?_)
    by_cases hi : i ∈ S <;> simp [hl, hi]
  refine ⟨(Complex.I ^ n)⁻¹ • f, ?_, fun z hz v => ?_⟩
  · conv_rhs => rw [← hfS]
    rfl
  set s : Fin d → ℂ := fun i => if i ∈ S then z i / ‖z i‖ else 1 with hs
  have hn : ∀ i ∈ S, (‖z i‖ : ℂ) ≠ 0 := fun i hi => by simpa using hz.2 i hi
  have h1 : toTorus S x c z = s * p := by
    funext i
    by_cases hi : i ∈ S <;> simp [toTorus, hs, hp, hi, mul_comm]
  have h2 : ∀ j, fderiv ℝ (toTorus S x c) z (v j) =
      s * (l * fun i => (((v j i / z i).im : ℝ) : ℂ)) := fun j => by
    funext i
    rw [fderiv_toTorus hz.2]
    by_cases hi : i ∈ S
    · simp only [hs, hl, hi, if_true, Pi.mul_apply]
      ring
    · simp [hs, hl, hi]
  have h3 := (hβ s (fun i => ?_) (fun i hi => by simp [hs, hi]) p hpU).2
  · have h4 := DFunLike.congr_fun h3 fun j => l * fun i => (((v j i / z i).im : ℝ) : ℂ)
    have h5 : f (fun j i => (v j i / z i).im * Complex.I) =
        Complex.I ^ n * f fun j i => (((v j i / z i).im : ℝ) : ℂ) := by
      have := f.toMultilinearMap.map_smul_univ (fun _ => Complex.I)
        fun j i => (((v j i / z i).im : ℝ) : ℂ)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      refine Eq.trans (congrArg f ?_) this
      funext j i
      exact mul_comm _ _
    show _ = (Complex.I ^ n)⁻¹ * f _
    rw [h5, inv_mul_cancel_left₀ (pow_ne_zero n Complex.I_ne_zero), hf, h1]
    simp only [h2]
    exact h4
  · by_cases hi : i ∈ S
    · simp [hs, hi, norm_ne_zero_iff.2 (hz.2 i hi)]
    · simp [hs, hi]

/-- The pull-back of a logarithmic form with constant coefficients along the map to the torus. -/
theorem constLogForm_toTorus (hc : c ≠ 0) {f : (Fin d → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates S) = f) {z : Fin d → ℂ} (hz : ∀ i ∈ S, z i ≠ 0)
    (v : Fin n → Fin d → ℂ) :
    constLogForm S f (toTorus S x c z) (fun j => fderiv ℝ (toTorus S x c) z (v j)) =
      f fun j i => (v j i / z i).im * Complex.I := by
  rw [constLogForm_apply, ← hf]
  refine congrArg f (funext fun j => funext fun i => ?_)
  show coordinates S _ i = coordinates S _ i
  rw [coordinates_apply, coordinates_apply]
  split_ifs with hi
  · have h1 : (‖z i‖ : ℂ) ≠ 0 := by simpa using hz i hi
    have h2 : z i ≠ 0 := hz i hi
    have h3 : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    show frame S _ (fderiv ℝ (toTorus S x c) z (v j)) i = (v j i / z i).im * Complex.I
    rw [frame_apply, fderiv_toTorus hz]
    simp only [hi, if_true, toTorus]
    field_simp
  · rfl

/-- **The cohomology of the punctured polydisc.**  A closed smooth form of positive degree is the
sum of a logarithmic form with constant coefficients and the exterior derivative of a smooth
form. -/
theorem exists_eq_constLogForm_add (hS : ∀ i ∈ S, x i = 0) (hr : 0 < r)
    {β : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hβ : ContDiffOn ℝ ∞ β (puncturedPolydisc S x r))
    (hd : ∀ z ∈ puncturedPolydisc S x r, extDeriv β z = 0) :
    ∃ f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ, f.compContinuousLinearMap (coordinates S) = f ∧
      ∃ η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ,
        ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) ∧
        ∀ z ∈ puncturedPolydisc S x r, β z = constLogForm S f z + extDeriv η z := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  have hc : 0 < r / 2 := half_pos hr
  have hcr : r / 2 < r := half_lt_self hr
  obtain ⟨η₁, hη₁, hinv⟩ := exists_invariant hS hβ hd
  obtain ⟨f, hf, hfβ⟩ := exists_pullback_toTorus_eq hS hc hcr hinv
  obtain ⟨η₂, hη₂, h2⟩ := exists_extDeriv_eq_toTorus_sub hS hc hcr
    (hβ.add (contDiffOn_extDeriv_of_isOpen hU hη₁)) fun z hz =>
      extDeriv_add_extDeriv hU hβ hη₁ hz (hd z hz)
  obtain ⟨η₃, hη₃, h3⟩ := exists_extDeriv_eq_toTorus_sub (S := S) hS hc hcr
    (contDiffOn_constLogForm f) fun z hz => extDeriv_constLogForm f hz.2
  refine ⟨f, hf, η₃ + (-1 : ℝ) • (η₂ + η₁), hη₃.add ((hη₂.add hη₁).const_smul (-1 : ℝ)),
    fun z hz => ?_⟩
  have hd1 := (hη₁.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hd2 := (hη₂.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hd3 := (hη₃.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have h4 : (β (toTorus S x (r / 2) z) + extDeriv η₁ (toTorus S x (r / 2) z)
      ).compContinuousLinearMap (fderiv ℝ (toTorus S x (r / 2)) z) =
        (constLogForm S f (toTorus S x (r / 2) z)).compContinuousLinearMap
          (fderiv ℝ (toTorus S x (r / 2)) z) := by
    ext v
    exact (hfβ z hz v).trans (constLogForm_toTorus hc.ne' hf hz.2 v).symm
  rw [extDeriv_add hd3 ((hd2.add hd1).const_smul _), extDeriv_smul, extDeriv_add hd2 hd1, h3 z hz,
    h2 z hz, h4]
  module

/-! ### Uniqueness -/

/-- The velocity of the rotation of the coordinate `j`. -/
theorem fderiv_turn_mul_time (j : Fin d) (z : Fin d → ℂ) (t : ℝ) :
    fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (z, t) (0, 1) =
      Pi.single j (2 * Real.pi * Complex.I * (turn j t * z) j) := by
  have hd : HasFDerivAt (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1)
      (fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (z, t)) (z, t) :=
    ((contDiff_turn_mul j).differentiable (by simp) _).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => (z, s)) (0, 1) t :=
    (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
  refine (hd.comp_hasDerivAt t h1).unique (hasDerivAt_pi.2 fun i => ?_)
  by_cases hi : i = j
  · subst hi
    have h2 : HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * s * Complex.I))
        (Complex.exp (2 * Real.pi * t * Complex.I) * (2 * Real.pi * Complex.I)) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
    refine ((h2.mul_const (z i)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp [turn]
      ring
    · simp [turn]
  · refine ((hasDerivAt_const t (z i)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    · simp [hi]
    · simp [turn, hi]

/-- The rotations act linearly on the tangent vectors. -/
theorem fderiv_turn_mul_inl (j : Fin d) (z v : Fin d → ℂ) (t : ℝ) :
    fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (z, t) (v, 0) = turn j t * v := by
  have hd : HasFDerivAt (fun y : Fin d → ℂ => turn j t * y)
      ((fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (z, t)).comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℝ)) z :=
    HasFDerivAt.comp (g := fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1)
      (f := fun y : Fin d → ℂ => (y, t)) z
      ((contDiff_turn_mul j).differentiable (by simp) _).hasFDerivAt (hasFDerivAt_prodMk_left z t)
  exact DFunLike.congr_fun (hd.unique (scaling (turn j t)).hasFDerivAt) v

/-- The velocity of the rotation of the coordinate `j` with respect to the vector fields. -/
def period (j : Fin d) : Fin d → ℂ :=
  Pi.single j (2 * Real.pi * Complex.I)

/-- The pull-back of a logarithmic form with constant coefficients along the rotations, with the
time inserted, does not depend on the time. -/
theorem insertTime_constLogForm {j : Fin d} (hj : j ∈ S) (f : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ)
    {z : Fin d → ℂ} (hz : ∀ i ∈ S, z i ≠ 0) (t : ℝ) :
    insertTime ((constLogForm S f (turn j t * z)).compContinuousLinearMap
      (fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (z, t))) =
        constLogForm S (f.curryLeft (period j)) z := by
  have h0 : ∀ i, turn j t i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [norm_turn_apply])
  ext v
  rw [insertTime_apply, constLogForm_apply]
  refine congrArg f (funext fun l => ?_)
  refine Fin.cases ?_ (fun l => ?_) l
  · show frame S _ (fderiv ℝ _ (z, t) (0, 1)) = period j
    rw [fderiv_turn_mul_time]
    funext i
    rw [frame_apply, period]
    by_cases hi : i = j
    · subst hi
      have := hz i hj
      have := h0 i
      simp only [hj, if_true, Pi.single_eq_same, Pi.mul_apply]
      field_simp
    · simp [hi]
  · show frame S _ (fderiv ℝ _ (z, t) (v l, 0)) = frame S z (v l)
    rw [fderiv_turn_mul_inl]
    funext i
    rw [frame_apply, frame_apply]
    by_cases hi : i ∈ S
    · have := hz i hi
      have := h0 i
      simp only [hi, if_true, Pi.mul_apply]
      field_simp
    · have : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, turn, this]

/-- A complex alternating map in the coordinates of `S` is zero if it vanishes on the velocities of
the rotations. -/
theorem eq_zero_of_curryLeft_period {f : (Fin d → ℂ) [⋀^Fin (n + 1)]→L[ℂ] ℂ}
    (hf : f.compContinuousLinearMap (coordinates S) = f)
    (h : ∀ j ∈ S, f.curryLeft (period j) = 0) : f = 0 := by
  ext v
  have h1 : coordinates S (v 0) = ∑ j ∈ S, (v 0 j / (2 * Real.pi * Complex.I)) • period j := by
    funext i
    have h2 : ∀ j, ((v 0 j / (2 * Real.pi * Complex.I)) • period j) i =
        if i = j then v 0 j else 0 := fun j => by
      by_cases hi : i = j
      · subst hi
        simp [period]
      · simp [period, hi]
    rw [coordinates_apply, Finset.sum_apply]
    simp only [h2, Finset.sum_ite_eq]
  rw [← hf]
  show f (fun i => coordinates S (v i)) = 0
  have h2 : (fun i => coordinates S (v i)) =
      Matrix.vecCons (coordinates S (v 0)) fun i => coordinates S (v i.succ) := by
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  have h3 : f.curryLeft (coordinates S (v 0)) = 0 := by
    rw [h1, map_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [map_smul, h j hj, smul_zero]
  rw [h2]
  exact DFunLike.congr_fun h3 fun i => coordinates S (v i.succ)

/-- The pull-back of a form along the rotations of the coordinate `j`, as a form on the cylinder. -/
def rotated (j : Fin d) (η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (y : (Fin d → ℂ) × ℝ) : ((Fin d → ℂ) × ℝ) [⋀^Fin k]→L[ℝ] ℂ :=
  (η (turn j y.2 * y.1)).compContinuousLinearMap
    (fderiv ℝ (fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) y)

section Rotated

variable {j : Fin d} {η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ}

theorem contDiffOn_rotated (hS : ∀ i ∈ S, x i = 0) (hj : j ∈ S)
    (hη : ContDiffOn ℝ ∞ η (puncturedPolydisc S x r)) :
    ContDiffOn ℝ ∞ (rotated j η) (puncturedPolydisc S x r ×ˢ univ) :=
  contDiffOn_pullback (isOpen_puncturedPolydisc.prod isOpen_univ) (contDiff_turn_mul j).contDiffOn
    (fun _ hy => turn_mul_mem hS hj _ hy.1) hη

/-- After a full turn the form is the same. -/
theorem slice_rotated_one (z : Fin d → ℂ) : slice (rotated j η) 1 z = slice (rotated j η) 0 z := by
  have h0 : turn j 0 = 1 := by simp [turn]
  ext v
  show η (turn j 1 * z) (fun i => fderiv ℝ _ (z, 1) (v i, 0)) =
    η (turn j 0 * z) fun i => fderiv ℝ _ (z, 0) (v i, 0)
  simp only [fderiv_turn_mul_inl, h0, turn_one]

/-- If the exterior derivative of `η` is a logarithmic form with constant coefficients, the integral
over a full turn of the exterior derivative is such a form, too. -/
theorem timeIntegral_extDeriv_rotated (hS : ∀ i ∈ S, x i = 0) (hj : j ∈ S)
    (hη : ContDiffOn ℝ ∞ η (puncturedPolydisc S x r)) {f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ}
    (h : ∀ z ∈ puncturedPolydisc S x r, constLogForm S f z = extDeriv η z) {z : Fin d → ℂ}
    (hz : z ∈ puncturedPolydisc S x r) :
    timeIntegral (fun _ => 1) (extDeriv (rotated j η)) z =
      constLogForm S (f.curryLeft (period j)) z := by
  have h1 : ∀ t, insertTime (extDeriv (rotated j η) (z, t)) =
      constLogForm S (f.curryLeft (period j)) z := fun t => by
    have hm := turn_mul_mem hS hj t hz
    have h2 := extDeriv_pullback (f := fun y : (Fin d → ℂ) × ℝ => turn j y.2 * y.1) (x := (z, t))
      ((hη.differentiableOn (by simp)).differentiableAt (isOpen_puncturedPolydisc.mem_nhds hm))
      (contDiff_turn_mul j).contDiffAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact ENat.LEInfty.out)
    refine (congrArg insertTime h2).trans ?_
    rw [← h _ hm]
    exact insertTime_constLogForm hj f hz.2 t
  simp only [timeIntegral, one_smul, h1, intervalIntegral.integral_const, sub_zero]

end Rotated

/-- **Uniqueness of the constant coefficients**: a logarithmic form of positive degree with constant
coefficients in the coordinates of `S` that is the exterior derivative of a smooth form on the
punctured polydisc is zero. -/
theorem eq_zero_of_constLogForm_eq_extDeriv (hS : ∀ i ∈ S, x i = 0) (k : ℕ)
    (hne : (puncturedPolydisc S x r).Nonempty) :
    ∀ {f : (Fin d → ℂ) [⋀^Fin (k + 1)]→L[ℂ] ℂ} {η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ},
      f.compContinuousLinearMap (coordinates S) = f →
      ContDiffOn ℝ ∞ η (puncturedPolydisc S x r) →
      (∀ z ∈ puncturedPolydisc S x r, constLogForm S f z = extDeriv η z) → f = 0 := by
  set U := puncturedPolydisc S x r
  have hU : IsOpen U := isOpen_puncturedPolydisc
  have hUW : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∈ U ×ˢ (univ : Set ℝ) :=
    fun z hz t _ => ⟨hz, mem_univ t⟩
  obtain ⟨z, hz⟩ := hne
  induction k with
  | zero =>
    intro f η hf hη h
    refine eq_zero_of_curryLeft_period hf fun j hj => ?_
    have h1 := slice_sub_slice_eq (hU.prod isOpen_univ) hUW (contDiffOn_rotated hS hj hη) hz
    rw [slice_rotated_one, sub_self, timeIntegral_extDeriv_rotated hS hj hη h hz] at h1
    ext v
    have h2 := DFunLike.congr_fun h1.symm fun j => anchor S z (v j)
    rw [constLogForm_apply] at h2
    simp only [frame_anchor hz.2] at h2
    exact h2
  | succ k ih =>
    intro f η hf hη h
    refine eq_zero_of_curryLeft_period hf fun j hj => ?_
    refine ih (η := (-1 : ℝ) • timeIntegral (fun _ => 1) (rotated j η)) ?_
      ((contDiffOn_timeIntegral hU (hU.prod isOpen_univ) hUW contDiff_const
        (contDiffOn_rotated hS hj hη)).const_smul (-1 : ℝ)) fun w hw => ?_
    · ext v
      have h1 : ∀ v, f v = f fun i => coordinates S (v i) := fun v => (DFunLike.congr_fun hf v).symm
      refine (h1 _).trans (Eq.trans (congrArg f (funext fun i => ?_)) (h1 _).symm)
      refine Fin.cases rfl (fun i => ?_) i
      show coordinates S (coordinates S (v i)) = coordinates S (v i)
      funext l
      simp only [coordinates_apply]
      split_ifs <;> rfl
    · rw [extDeriv_smul, extDeriv_timeIntegral_one (hU.prod isOpen_univ) hUW
        (contDiffOn_rotated hS hj hη) hw, slice_rotated_one, sub_self,
        timeIntegral_extDeriv_rotated hS hj hη h hw]
      module

end FurtherNotions.DeligneWeight
