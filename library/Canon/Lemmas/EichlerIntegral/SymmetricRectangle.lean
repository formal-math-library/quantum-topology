import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Simple poles on the axis of a symmetric rectangle

For a quotient `g / D` of entire functions whose zeros of `D` in `[-T, T] × [-β, β]` are simple
and lie on the real axis, the integral over the boundary of the rectangle is `2 π i` times the
sum of `g c / D' c`. The proof removes one pole at a time by dividing `g - r · dslope D c`.

## Main results

* `EichlerIntegral.rectangleIntegral_div_eq_sum`
-/

noncomputable section

open Complex MeasureTheory Set

namespace EichlerIntegral

/-- The integral over the boundary of `[-T, T] × [-β, β]`. -/
def rectangleIntegral (f : ℂ → ℂ) (β T : ℝ) : ℂ :=
  (∫ x : ℝ in -T..T, f (x + (-β : ℝ) * I)) - (∫ x : ℝ in -T..T, f (x + β * I)) +
    I * (∫ y : ℝ in -β..β, f (T + y * I)) - I * ∫ y : ℝ in -β..β, f (-T + y * I)

variable {β T : ℝ}

/-- A vertical side seen from a real point at horizontal distance `R`. -/
theorem integral_vertical_inv {R : ℝ} (hR : R ≠ 0) (β : ℝ) :
    ∫ y : ℝ in -β..β, ((R : ℂ) + y * I)⁻¹ = ((2 * Real.arctan (β / R) : ℝ) : ℂ) := by
  have hpos : ∀ y : ℝ, 0 < R ^ 2 + y ^ 2 := fun y => by positivity
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => ((Real.arctan (y / R) : ℝ) : ℂ) -
      ((Real.log (R ^ 2 + y ^ 2) / 2 : ℝ) : ℂ) * I) ((R : ℂ) + y * I)⁻¹ y := fun y => by
    have h1 := (((hasDerivAt_id y).div_const R).arctan).ofReal_comp
    have h2 := ((((hasDerivAt_pow 2 y).const_add (R ^ 2)).log (hpos y).ne').div_const
      2).ofReal_comp
    refine (h1.sub (h2.mul_const I)).congr_deriv ?_
    have hne : (R : ℂ) + y * I ≠ 0 := fun h => hR (by simpa using congr_arg Complex.re h)
    have hc : (R : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (hpos y).ne'
    have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
    simp only [id]
    push_cast
    field_simp
    linear_combination (-((y : ℂ) ^ 2)) * I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((Continuous.inv₀ (by fun_prop) fun y =>
      fun h => hR (by simpa using congr_arg Complex.re h)).intervalIntegrable _ _)]
  rw [neg_div, Real.arctan_neg, neg_sq]
  push_cast
  ring

/-- The boundary integral of a simple fraction with pole on the axis. -/
theorem rectangleIntegral_inv_sub {c : ℝ} (hβ : 0 < β) (hc : |c| < T) :
    rectangleIntegral (fun z => (z - (c : ℂ))⁻¹) β T = 2 * Real.pi * I := by
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hT : 0 < T - c := by linarith
  have hT' : 0 < T + c := by linarith
  have hne : ∀ (s : ℝ), s ≠ 0 → ∀ x : ℝ, (x : ℂ) + (s : ℂ) * I - c ≠ 0 := fun s hs x h =>
    hs (by simpa using congr_arg Complex.im h)
  have hcont : ∀ s : ℝ, s ≠ 0 →
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (s : ℂ) * I - c)⁻¹) volume (-T) T := fun s hs =>
    (Continuous.inv₀ (by fun_prop) (hne s hs)).intervalIntegrable _ _
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((2 * Real.arctan ((x - c) / β) : ℝ) : ℂ) * I)
      (((x : ℂ) + ((-β : ℝ) : ℂ) * I - c)⁻¹ - ((x : ℂ) + (β : ℂ) * I - c)⁻¹) x := fun x => by
    have h := ((((((hasDerivAt_id x).sub_const c).div_const β).arctan).const_mul
      2).ofReal_comp).mul_const I
    refine h.congr_deriv ?_
    have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
    have h1 := hne (-β) (neg_ne_zero.2 hβ.ne') x
    have h2 := hne β hβ.ne' x
    have h3 : (β : ℂ) ^ 2 + ((x : ℂ) - c) ^ 2 ≠ 0 := by
      exact_mod_cast (show β ^ 2 + (x - c) ^ 2 ≠ 0 by positivity)
    have hprod : ((x : ℂ) + ((-β : ℝ) : ℂ) * I - c) * ((x : ℂ) + (β : ℂ) * I - c) =
        (β : ℂ) ^ 2 + ((x : ℂ) - c) ^ 2 := by
      push_cast
      linear_combination (-((β : ℂ) ^ 2)) * I_sq
    rw [inv_sub_inv h1 h2, hprod]
    simp only [id]
    push_cast
    field_simp
    ring
  have hh : (∫ x : ℝ in -T..T, ((x : ℂ) + ((-β : ℝ) : ℂ) * I - c)⁻¹) -
      (∫ x : ℝ in -T..T, ((x : ℂ) + (β : ℂ) * I - c)⁻¹) =
      ((2 * Real.arctan ((T - c) / β) + 2 * Real.arctan ((T + c) / β) : ℝ) : ℂ) * I := by
    rw [← intervalIntegral.integral_sub (hcont _ (neg_ne_zero.2 hβ.ne')) (hcont _ hβ.ne'),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((hcont _ (neg_ne_zero.2 hβ.ne')).sub (hcont _ hβ.ne')),
      show (-T - c) / β = -((T + c) / β) by ring, Real.arctan_neg]
    push_cast
    ring
  have hR := integral_vertical_inv hT.ne' β
  have hL := integral_vertical_inv (neg_ne_zero.2 hT'.ne') β
  rw [div_neg, Real.arctan_neg] at hL
  have e1 : ∀ y : ℝ, (T : ℂ) + y * I - c = ((T - c : ℝ) : ℂ) + y * I := fun y => by
    push_cast; ring
  have e2 : ∀ y : ℝ, -(T : ℂ) + y * I - c = ((-(T + c) : ℝ) : ℂ) + y * I := fun y => by
    push_cast; ring
  have a1 := Real.arctan_inv_of_pos (div_pos hβ hT)
  have a2 := Real.arctan_inv_of_pos (div_pos hβ hT')
  rw [inv_div] at a1 a2
  simp only [rectangleIntegral, e1, e2]
  rw [hR, hL, hh, a1, a2]
  push_cast
  ring

/-- **The residue sum.** -/
theorem rectangleIntegral_div_eq_sum (hβ : 0 < β) (hT : 0 ≤ T) (S : Finset ℂ) :
    ∀ {g D : ℂ → ℂ}, Differentiable ℂ g → Differentiable ℂ D →
      (∀ c ∈ S, c.im = 0 ∧ |c.re| < T) →
      (∀ z : ℂ, |z.re| ≤ T → |z.im| ≤ β → D z = 0 → z ∈ S) →
      (∀ c ∈ S, D c = 0 ∧ deriv D c ≠ 0) →
      rectangleIntegral (fun z => g z / D z) β T =
        2 * Real.pi * I * ∑ c ∈ S, g c / deriv D c := by
  induction S using Finset.induction with
  | empty =>
    intro g D hg hD _ hzero _
    have h0 := integral_boundary_rect_eq_zero_of_differentiableOn (fun z => g z / D z)
      ((-T : ℝ) + ((-β : ℝ) : ℂ) * I) ((T : ℂ) + (β : ℂ) * I) fun z hz => by
        rw [mem_reProdIm] at hz
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, add_im, mul_im, zero_add, uIcc_of_le (neg_le_self hT),
          uIcc_of_le (neg_le_self hβ.le)] at hz
        exact ((hg z).div (hD z) fun h => Finset.notMem_empty z
          (hzero z (abs_le.2 hz.1) (abs_le.2 hz.2) h)).differentiableWithinAt
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul, ofReal_neg] at h0
    simpa [rectangleIntegral] using h0
  | @insert c S hcS ih =>
    intro g D hg hD hS hzero hsimple
    obtain ⟨hD0, hD'⟩ := hsimple c (Finset.mem_insert_self c S)
    obtain ⟨hcim, hcre⟩ := hS c (Finset.mem_insert_self c S)
    set r := g c / deriv D c with hr
    set E := dslope D c with hE
    have hEd : Differentiable ℂ E :=
      differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hD.differentiableOn)
    have hEc : E c = deriv D c := dslope_same D c
    have hDE : ∀ z, D z = (z - c) * E z := fun z => by
      rcases eq_or_ne z c with rfl | hz
      · simp [hD0]
      · rw [hE, dslope_of_ne _ hz, slope_def_field, hD0, sub_zero,
          mul_div_cancel₀ _ (sub_ne_zero.2 hz)]
    set h := fun z => g z - r * E z with hh
    have hhd : Differentiable ℂ h := hg.sub (hEd.const_mul r)
    have hhc : h c = 0 := by simp [hh, hr, hEc, div_mul_cancel₀ _ hD']
    set G := dslope h c
    have hGd : Differentiable ℂ G :=
      differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hhd.differentiableOn)
    have hsplit : ∀ z, z ≠ c → E z ≠ 0 → g z / D z = G z / E z + r * (z - c)⁻¹ := fun z hz he => by
      have : z - c ≠ 0 := sub_ne_zero.2 hz
      simp only [G, dslope_of_ne _ hz, slope_def_field, hhc, sub_zero]
      simp only [hh, hDE z]
      field_simp
      ring
    have hEzero : ∀ z : ℂ, |z.re| ≤ T → |z.im| ≤ β → E z = 0 → z ∈ S := fun z h1 h2 hz => by
      refine (Finset.mem_insert.1 (hzero z h1 h2 (by rw [hDE, hz, mul_zero]))).resolve_left
        fun hzc => hD' ?_
      rw [← hEc, ← hzc, hz]
    have hne : ∀ z : ℂ, |z.re| ≤ T → |z.im| ≤ β → (|z.re| = T ∨ |z.im| = β) →
        z ≠ c ∧ E z ≠ 0 := fun z h1 h2 h3 => by
      have hout : ∀ e : ℂ, e.im = 0 ∧ |e.re| < T → z ≠ e := fun e he hze => by
        subst hze
        rcases h3 with h3 | h3
        · exact absurd h3 he.2.ne
        · rw [he.1, abs_zero] at h3
          exact hβ.ne h3
      exact ⟨hout c ⟨hcim, hcre⟩, fun hz =>
        hout z (hS z (Finset.mem_insert_of_mem (hEzero z h1 h2 hz))) rfl⟩
    have hderiv : ∀ e ∈ S, E e = 0 ∧ deriv E e * (e - c) = deriv D e := fun e he => by
      have hec : e ≠ c := fun h => hcS (h ▸ he)
      have he0 : E e = 0 := by
        have := (hsimple e (Finset.mem_insert_of_mem he)).1
        rw [hDE] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hec)
      refine ⟨he0, ?_⟩
      have hd := (((hasDerivAt_id e).sub_const c).mul (hEd e).hasDerivAt).deriv
      rw [show (fun z => id z - c) * E = D from funext fun z => (hDE z).symm] at hd
      rw [hd, he0]
      simp [mul_comm]
    have hG := ih hGd hEd (fun e he => hS e (Finset.mem_insert_of_mem he)) hEzero fun e he => by
      obtain ⟨he0, hed⟩ := hderiv e he
      refine ⟨he0, fun h => (hsimple e (Finset.mem_insert_of_mem he)).2 ?_⟩
      rw [← hed, h, zero_mul]
    have hI : rectangleIntegral (fun z => (z - c)⁻¹) β T = 2 * Real.pi * I := by
      have he : c = (c.re : ℂ) := Complex.ext (by simp) (by simpa using hcim)
      rw [he]
      exact rectangleIntegral_inv_sub hβ hcre
    have key : rectangleIntegral (fun z => g z / D z) β T =
        rectangleIntegral (fun z => G z / E z) β T +
          r * rectangleIntegral (fun z => (z - c)⁻¹) β T := by
      have side : ∀ (a b : ℝ) (γ : ℝ → ℂ), Continuous γ →
          (∀ x ∈ uIcc a b, |(γ x).re| ≤ T ∧ |(γ x).im| ≤ β ∧
            (|(γ x).re| = T ∨ |(γ x).im| = β)) →
          ∫ x in a..b, g (γ x) / D (γ x) =
            (∫ x in a..b, G (γ x) / E (γ x)) + r * ∫ x in a..b, (γ x - c)⁻¹ := by
        intro a b γ hγ hm
        have hn := fun x hx => hne (γ x) (hm x hx).1 (hm x hx).2.1 (hm x hx).2.2
        rw [intervalIntegral.integral_congr fun x hx => hsplit _ (hn x hx).1 (hn x hx).2,
          intervalIntegral.integral_add, intervalIntegral.integral_const_mul]
        · exact (ContinuousOn.div (hGd.continuous.comp hγ).continuousOn
            (hEd.continuous.comp hγ).continuousOn fun x hx => (hn x hx).2).intervalIntegrable
        · exact (ContinuousOn.mul continuousOn_const ((hγ.sub continuous_const).continuousOn.inv₀
            fun x hx => sub_ne_zero.2 (hn x hx).1)).intervalIntegrable
      have hx : ∀ x ∈ uIcc (-T) T, |x| ≤ T := fun x hx => by
        rw [uIcc_of_le (neg_le_self hT)] at hx
        exact abs_le.2 hx
      have hy : ∀ y ∈ uIcc (-β) β, |y| ≤ β := fun y hy => by
        rw [uIcc_of_le (neg_le_self hβ.le)] at hy
        exact abs_le.2 hy
      simp only [rectangleIntegral]
      rw [side (-T) T (fun x => (x : ℂ) + ((-β : ℝ) : ℂ) * I) (by fun_prop) fun x h => by
          simpa [abs_of_pos hβ] using hx x h,
        side (-T) T (fun x => (x : ℂ) + (β : ℂ) * I) (by fun_prop) fun x h => by
          simpa [abs_of_pos hβ] using hx x h,
        side (-β) β (fun y => (T : ℂ) + y * I) (by fun_prop) fun y h => by
          simpa [abs_of_nonneg hT] using hy y h,
        side (-β) β (fun y => -(T : ℂ) + y * I) (by fun_prop) fun y h => by
          simpa [abs_of_nonneg hT] using hy y h]
      ring
    rw [key, hG, hI, Finset.sum_insert hcS, mul_add, add_comm]
    congr 1
    · rw [mul_comm]
    · congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      have hec : e - c ≠ 0 := sub_ne_zero.2 fun h => hcS (h ▸ he)
      obtain ⟨he0, hed⟩ := hderiv e he
      simp only [G, dslope_of_ne _ (sub_ne_zero.1 hec), slope_def_field, hhc, sub_zero]
      simp only [hh, he0, ← hed]
      field_simp
      ring

end EichlerIntegral
