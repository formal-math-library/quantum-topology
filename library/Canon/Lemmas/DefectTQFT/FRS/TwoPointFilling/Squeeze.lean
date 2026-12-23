/-
A diffeomorphism of the plane that presses a neighbourhood of the centre towards an axis.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The squeeze of the plane towards the second axis

The map `(x, y) ↦ (x h(x² + y²), y)`, where `h` is `1/8` inside the circle of radius `1/2` and `1`
outside that of radius `√3/2`, is a diffeomorphism of the plane.  It fixes the second axis and the
unit circle, keeps the orientation and maps the unit disc onto itself.

## Main definitions

* `DefectTQFT.TwoPointFilling.squeeze`: the diffeomorphism, with inverse `widen`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointFilling

/-- The factor of the squeeze at the squared radius `t`. -/
def factor (t : ℝ) : ℝ :=
  1 / 8 + 7 / 8 * Real.smoothTransition (2 * t - 1 / 2)

theorem contDiff_factor : ContDiff ℝ ∞ factor :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem le_factor (t : ℝ) : 1 / 8 ≤ factor t :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _))

theorem factor_pos (t : ℝ) : 0 < factor t :=
  lt_of_lt_of_le (by norm_num) (le_factor t)

theorem monotone_factor : Monotone factor := fun s t h => by
  have := Real.smoothTransition.monotone (show 2 * s - 1 / 2 ≤ 2 * t - 1 / 2 by linarith)
  simp only [factor]
  linarith

theorem factor_of_le {t : ℝ} (h : t ≤ 1 / 4) : factor t = 1 / 8 := by
  rw [factor, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem factor_one : factor 1 = 1 := by
  rw [factor, Real.smoothTransition.one_of_one_le (by norm_num)]
  norm_num

/-- The squeeze towards the second axis. -/
def squeeze (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * factor (p.1 ^ 2 + p.2 ^ 2), p.2)

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  (contDiff_fst.mul (contDiff_factor.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).prodMk
    contDiff_snd

theorem squeeze_axis (y : ℝ) : squeeze (0, y) = (0, y) := by
  simp [squeeze]

theorem squeeze_of_le {p : ℝ × ℝ} (h : p.1 ^ 2 + p.2 ^ 2 ≤ 1 / 4) :
    squeeze p = (p.1 / 8, p.2) := by
  rw [squeeze, factor_of_le h]
  ring_nf

theorem strictMono_squeeze (y : ℝ) : StrictMono fun x => (squeeze (x, y)).1 := by
  have hpos : ∀ a b : ℝ, 0 ≤ a → a < b → (squeeze (a, y)).1 < (squeeze (b, y)).1 := fun a b ha h => by
    simp only [squeeze]
    exact mul_lt_mul h (monotone_factor (by nlinarith)) (factor_pos _) (ha.trans h.le)
  have hodd : ∀ a, (squeeze (-a, y)).1 = -(squeeze (a, y)).1 := fun a => by
    simp [squeeze]
  intro a b h
  rcases le_or_gt 0 a with ha | ha
  · exact hpos a b ha h
  rcases le_or_gt 0 b with hb | hb
  · refine lt_of_lt_of_le (b := (0 : ℝ)) ?_ ?_
    · simp only [squeeze]
      exact mul_neg_of_neg_of_pos ha (factor_pos _)
    · simp only [squeeze]
      exact mul_nonneg hb (factor_pos _).le
  · have := hpos (-b) (-a) (by linarith) (by linarith)
    rw [hodd, hodd] at this
    exact neg_lt_neg_iff.1 this

theorem bijective_squeeze : Function.Bijective squeeze := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · obtain rfl | hne := eq_or_ne p q
    · rfl
    · have h2 : p.2 = q.2 := (congrArg Prod.snd h :)
      refine Prod.ext ((strictMono_squeeze q.2).injective ?_) h2
      show (squeeze (p.1, q.2)).1 = (squeeze (q.1, q.2)).1
      rw [← h2]
      conv_rhs => rw [show (q.1, p.2) = q from Prod.ext rfl h2]
      exact congrArg Prod.fst h
  · have hc : Continuous fun x => (squeeze (x, q.2)).1 :=
      (contDiff_squeeze.continuous.comp (continuous_id.prodMk continuous_const)).fst
    set R := 8 * (|q.1| + 1)
    have hR : 0 ≤ R := by positivity
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hc.continuousOn
      (show q.1 ∈ Icc ((squeeze (-R, q.2)).1) ((squeeze (R, q.2)).1) by
        have h1 := le_abs_self q.1
        have h2 := neg_abs_le q.1
        have h3 : |q.1| + 1 ≤ (squeeze (R, q.2)).1 := by
          have := mul_le_mul_of_nonneg_left (le_factor (R ^ 2 + q.2 ^ 2)) hR
          simp only [squeeze]
          simp only [R] at this ⊢
          linarith
        have h4 : (squeeze (-R, q.2)).1 = -(squeeze (R, q.2)).1 := by simp [squeeze]
        constructor <;> linarith)
    exact ⟨(x, q.2), Prod.ext hx rfl⟩

theorem deriv_factor_nonneg (t : ℝ) : 0 ≤ deriv factor t :=
  monotone_factor.deriv_nonneg

/-- The differential of the squeeze. -/
theorem hasFDerivAt_squeeze (p : ℝ × ℝ) :
    HasFDerivAt squeeze
      (((factor (p.1 ^ 2 + p.2 ^ 2) + 2 * p.1 ^ 2 * deriv factor (p.1 ^ 2 + p.2 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.1 * p.2 * deriv factor (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hq : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).congr_fderiv ?_
    simp
  have hf := ((contDiff_factor.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt p hq
  refine ((hasFDerivAt_fst.mul hf).prodMk hasFDerivAt_snd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => Prod.ext ?_ rfl
  simp
  ring

theorem fderiv_squeeze_injective (p : ℝ × ℝ) : Function.Injective (fderiv ℝ squeeze p) := by
  refine fun v w hvw => sub_eq_zero.1 ?_
  have h0 : fderiv ℝ squeeze p (v - w) = 0 := by rw [map_sub, hvw, sub_self]
  rw [(hasFDerivAt_squeeze p).fderiv] at h0
  generalize v - w = u at h0 ⊢
  have h2 : u.2 = 0 := (congrArg Prod.snd h0 :)
  have h1 := congrArg Prod.fst h0
  simp [h2] at h1
  have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * p.1 ^ 2)
    (deriv_factor_nonneg (p.1 ^ 2 + p.2 ^ 2))
  exact Prod.ext (h1.resolve_left (by linarith [factor_pos (p.1 ^ 2 + p.2 ^ 2)])) h2

/-- The differential of the squeeze as an equivalence. -/
def squeezeDeriv (p : ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ squeeze p).toLinearMap
    (fderiv_squeeze_injective p)).toContinuousLinearEquiv

theorem coe_squeezeDeriv (p : ℝ × ℝ) :
    (squeezeDeriv p : ℝ × ℝ →L[ℝ] ℝ × ℝ) = fderiv ℝ squeeze p :=
  ContinuousLinearMap.ext fun _ => rfl

theorem isOpenMap_squeeze : IsOpenMap squeeze :=
  IsOpenMap.of_nhds_le fun p => ge_of_eq
    (HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := squeezeDeriv p)
      (coe_squeezeDeriv p ▸ contDiff_squeeze.contDiffAt.hasStrictFDerivAt (by simp)))

/-- The squeeze as a homeomorphism. -/
def squeezeHomeomorph : (ℝ × ℝ) ≃ₜ ℝ × ℝ :=
  (Equiv.ofBijective squeeze bijective_squeeze).toHomeomorphOfContinuousOpen
    contDiff_squeeze.continuous isOpenMap_squeeze

/-- The inverse of the squeeze. -/
def widen (q : ℝ × ℝ) : ℝ × ℝ :=
  squeezeHomeomorph.symm q

theorem squeeze_widen (q : ℝ × ℝ) : squeeze (widen q) = q :=
  squeezeHomeomorph.apply_symm_apply q

theorem widen_squeeze (p : ℝ × ℝ) : widen (squeeze p) = p :=
  squeezeHomeomorph.symm_apply_apply p

theorem contDiff_widen : ContDiff ℝ ∞ widen :=
  Homeomorph.contDiff_symm squeezeHomeomorph (f₀' := squeezeDeriv)
    (fun p => coe_squeezeDeriv p ▸ ((contDiff_squeeze.differentiable (by simp)) p).hasFDerivAt)
    contDiff_squeeze

/-- The squeeze maps the unit disc onto itself. -/
theorem squeeze_mem_disc_iff (p : ℝ × ℝ) :
    (squeeze p).1 ^ 2 + (squeeze p).2 ^ 2 ≤ 1 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
  simp only [squeeze, mul_pow]
  have hp := factor_pos (p.1 ^ 2 + p.2 ^ 2)
  rcases le_or_gt (p.1 ^ 2 + p.2 ^ 2) 1 with h | h
  · refine iff_of_true ?_ h
    have h1 : factor (p.1 ^ 2 + p.2 ^ 2) ≤ 1 := factor_one ▸ monotone_factor h
    nlinarith [sq_nonneg p.1, mul_le_one₀ h1 hp.le h1]
  · refine iff_of_false ?_ (not_le.2 h)
    have h1 : 1 ≤ factor (p.1 ^ 2 + p.2 ^ 2) := factor_one ▸ monotone_factor h.le
    nlinarith [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h1 h1) (sq_nonneg p.1)]

/-- The inverse keeps the orientation. -/
theorem area_widen (q v w : ℝ × ℝ) :
    (fderiv ℝ widen q v).1 * (fderiv ℝ widen q w).2 -
        (fderiv ℝ widen q v).2 * (fderiv ℝ widen q w).1 < 0 ↔ v.1 * w.2 - v.2 * w.1 < 0 := by
  have hi : ∀ v, fderiv ℝ squeeze (widen q) (fderiv ℝ widen q v) = v := fun v => by
    have h := fderiv_comp q (contDiff_squeeze.differentiable (by simp) _)
      (contDiff_widen.differentiable (by simp) q)
    rw [show squeeze ∘ widen = id from funext squeeze_widen, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  conv_rhs => rw [← hi v, ← hi w]
  rw [(hasFDerivAt_squeeze (widen q)).fderiv]
  generalize fderiv ℝ widen q v = a, fderiv ℝ widen q w = b
  set s := factor ((widen q).1 ^ 2 + (widen q).2 ^ 2) +
    2 * (widen q).1 ^ 2 * deriv factor ((widen q).1 ^ 2 + (widen q).2 ^ 2)
  have hs : 0 < s := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (widen q).1 ^ 2)
      (deriv_factor_nonneg ((widen q).1 ^ 2 + (widen q).2 ^ 2))
    linarith [factor_pos ((widen q).1 ^ 2 + (widen q).2 ^ 2)]
  generalize 2 * (widen q).1 * (widen q).2 * deriv factor ((widen q).1 ^ 2 + (widen q).2 ^ 2) = t
  simp
  constructor <;> intro h <;> nlinarith

end DefectTQFT.TwoPointFilling

end
