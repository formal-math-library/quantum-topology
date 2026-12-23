/-
The determinant of four vectors and complex lines in dimension four.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCurve
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Topology.Instances.Matrix

/-!
# The two-form of a complex line

The determinant `fourDet a b v w` of four vectors of `ℂ × ℂ` is an alternating form. For a complex
line, spanned by `v` and `w = J v`, it is a two-form of `a` and `b`, which is nonnegative on complex
lines and of type `(1, 1)`, if `J` is near the standard structure.

## Main definitions

* `EmbeddedContact.fourForm`: the determinant as an alternating form.
* `EmbeddedContact.planeForm`: the two-form of a plane.

## Main results

* `EmbeddedContact.five_vectors`: the relation of five vectors.
* `EmbeddedContact.fourDet_nonneg`: complex lines meet positively.
* `EmbeddedContact.fourDet_apply_apply`: the type of the two-form.
* `EmbeddedContact.sq_norm_le_fourDet`: its trace.
-/

open Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace EmbeddedContact

/-- The real coordinates of a vector. -/
def fourCoord : ℂ × ℂ →ₗ[ℝ] Fin 4 → ℝ where
  toFun x := ![x.1.re, x.1.im, x.2.re, x.2.im]
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- The determinant of four vectors as an alternating form. -/
def fourForm : (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating.compLinearMap fourCoord with
    cont := by
      change Continuous fun v : Fin 4 → ℂ × ℂ => Matrix.det (Matrix.of fun i => fourCoord (v i))
      refine Continuous.matrix_det ?_
      refine continuous_matrix fun i j => ?_
      exact (continuous_apply j).comp ((LinearMap.continuous_of_finiteDimensional fourCoord).comp
        (continuous_apply i)) }

/-- The values of the alternating form, as determinants. -/
theorem fourForm_apply' (v : Fin 4 → ℂ × ℂ) :
    fourForm v = Matrix.det (Matrix.of fun i => fourCoord (v i)) := rfl

/-- The values of the alternating form. -/
theorem fourForm_apply (a b v w : ℂ × ℂ) : fourForm ![a, b, v, w] = fourDet a b v w := by
  rw [fourForm_apply', fourDet, ← Matrix.det_transpose]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant by minors. -/
theorem fourDet_eq (a b v w : ℂ × ℂ) : fourDet a b v w =
    (a.1.re * b.1.im - a.1.im * b.1.re) * (v.2.re * w.2.im - v.2.im * w.2.re) -
      (a.1.re * b.2.re - a.2.re * b.1.re) * (v.1.im * w.2.im - v.2.im * w.1.im) +
      (a.1.re * b.2.im - a.2.im * b.1.re) * (v.1.im * w.2.re - v.2.re * w.1.im) +
      (a.1.im * b.2.re - a.2.re * b.1.im) * (v.1.re * w.2.im - v.2.im * w.1.re) -
      (a.1.im * b.2.im - a.2.im * b.1.im) * (v.1.re * w.2.re - v.2.re * w.1.re) +
      (a.2.re * b.2.im - a.2.im * b.2.re) * (v.1.re * w.1.im - v.1.im * w.1.re) := by
  simp [fourDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The two-form `fourDet · · v w`. -/
def planeForm (v w : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (fourForm.curryLeft v).curryLeft w

/-- The values of the two-form. -/
theorem planeForm_apply (a b v w : ℂ × ℂ) : planeForm v w ![a, b] = fourDet a b v w := by
  rw [planeForm, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply, fourForm_apply, fourDet_eq, fourDet_eq]
  ring

/-- The two-form depends continuously on the vectors. -/
theorem continuous_planeForm : Continuous fun p : (ℂ × ℂ) × ℂ × ℂ => planeForm p.1 p.2 := by
  let L : ((ℂ × ℂ) [⋀^Fin 3]→L[ℝ] ℝ) →ₗᵢ[ℝ] (ℂ × ℂ →L[ℝ] (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.curryLeftLI
  have h₁ : Continuous fun p : (ℂ × ℂ) × ℂ × ℂ => L (fourForm.curryLeft p.1) :=
    L.continuous.comp (fourForm.curryLeft.continuous.comp continuous_fst)
  exact h₁.clm_apply continuous_snd

/-- **Five vectors** in dimension four: the alternating sum of a linear form times the determinant
of the other vectors vanishes. -/
theorem five_vectors (l : ℂ × ℂ →L[ℝ] ℝ) (a b c v w : ℂ × ℂ) :
    l a * fourDet b c v w - l b * fourDet a c v w + l c * fourDet a b v w =
      l v * fourDet a b c w - l w * fourDet a b c v := by
  have hx (x : ℂ × ℂ) : l x = x.1.re * l (1, 0) + x.1.im * l (I, 0) + x.2.re * l (0, 1) +
      x.2.im * l (0, I) := by
    have h₁ : x = x.1.re • (1, 0) + x.1.im • (I, 0) + x.2.re • (0, 1) + x.2.im • (0, I) := by
      ext <;> simp
    conv_lhs => rw [h₁]
    simp only [map_add, map_smul, smul_eq_mul]
  simp only [fourDet_eq, hx a, hx b, hx c, hx v, hx w]
  ring

/-- A linear map multiplies determinants by its determinant. -/
theorem fourDet_map (T : ℂ × ℂ →L[ℝ] ℂ × ℂ) (a b v w : ℂ × ℂ) :
    fourDet (T a) (T b) (T v) (T w) = T.det * fourDet a b v w := by
  let e : Module.Basis (Fin 4) ℝ (ℂ × ℂ) := Module.finBasisOfFinrankEq ℝ _ (by simp)
  have h (u : Fin 4 → ℂ × ℂ) : fourForm u = fourForm e * e.det u :=
    congrArg (fun f : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ => f u)
      (fourForm.toAlternatingMap.eq_smul_basis_det e)
  have h₁ : ![T a, T b, T v, T w] = T ∘ ![a, b, v, w] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₂ : e.det (T ∘ ![a, b, v, w]) = LinearMap.det T.toLinearMap * e.det ![a, b, v, w] :=
    e.det_comp T.toLinearMap ![a, b, v, w]
  rw [← fourForm_apply, ← fourForm_apply, h₁, h (T ∘ _), h ![a, b, v, w], h₂]
  exact mul_left_comm _ _ _

/-- A linear map near the identity has a positive determinant. -/
theorem det_pos_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : ∀ y, ‖T y - y‖ ≤ ‖y‖ / 2) : 0 < T.det := by
  let f : ℝ → ℝ := fun s => (ContinuousLinearMap.id ℝ E + s • (T - ContinuousLinearMap.id ℝ E)).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h₀ : f 0 = 1 := by
    simp [f, ContinuousLinearMap.det]
  have h₁ : f 1 = T.det := by simp [f]
  by_contra hd
  obtain ⟨s, hs, hs₀⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨by rw [h₁]; exact not_lt.1 hd, by simp [h₀]⟩)
  obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.bot_lt_ker_of_det_eq_zero hs₀).ne'
  have h₂ : y = -(s • (T y - y)) := eq_neg_of_add_eq_zero_left hy
  have h₃ : ‖y‖ ≤ ‖y‖ / 2 := by
    conv_lhs => rw [h₂, norm_neg, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hT y)
  have := norm_pos_iff.2 hy₀
  linarith

variable {j : ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- Two complex lines meet positively. -/
theorem fourDet_nonneg (hj : ∀ x, j (j x) = -x) (h : ∀ x, ‖j x - I • x‖ ≤ ‖x‖ / 8) (x v : ℂ × ℂ) :
    0 ≤ fourDet x (j x) v (j v) := by
  obtain ⟨T, hT, hT₁⟩ := exists_equiv_apply_smul hj (θ := 1 / 16) (by norm_num)
    (fun x => (h x).trans_eq (by ring)) one_pos
  have hd : 0 < T.toContinuousLinearMap.det := det_pos_of_norm_sub_le fun y => by
    have := hT₁ y
    rw [one_smul] at this
    exact this.trans (by linarith [norm_nonneg y])
  obtain ⟨x, rfl⟩ := T.surjective x
  obtain ⟨v, rfl⟩ := T.surjective v
  rw [hT, hT]
  refine (mul_nonneg hd.le ?_).trans_eq
    (fourDet_map T.toContinuousLinearMap x (I • x) v (I • v)).symm
  have : fourDet x (I • x) v (I • v) = ‖x.1 * v.2 - x.2 * v.1‖ ^ 2 := by
    rw [fourDet_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [this]
  positivity

/-- The two-form of a complex line is of type `(1, 1)`. -/
theorem fourDet_apply_apply (hj : ∀ x, j (j x) = -x) (h : ∀ x, ‖j x - I • x‖ ≤ ‖x‖ / 8)
    (a b v : ℂ × ℂ) : fourDet (j a) (j b) v (j v) = fourDet a b v (j v) := by
  obtain ⟨T, hT, -⟩ := exists_equiv_apply_smul hj (θ := 1 / 16) (by norm_num)
    (fun x => (h x).trans_eq (by ring)) one_pos
  obtain ⟨a, rfl⟩ := T.surjective a
  obtain ⟨b, rfl⟩ := T.surjective b
  obtain ⟨v, rfl⟩ := T.surjective v
  rw [hT, hT, hT]
  refine (fourDet_map T.toContinuousLinearMap (I • a) (I • b) v (I • v)).trans
    (Eq.trans ?_ (fourDet_map T.toContinuousLinearMap a b v (I • v)).symm)
  congr 1
  rw [fourDet_eq, fourDet_eq]
  simp
  ring

/-- The determinant is bounded. -/
theorem exists_abs_fourDet_le : ∃ C, 0 < C ∧ ∀ a b v w,
    |fourDet a b v w| ≤ C * (‖a‖ * ‖b‖ * (‖v‖ * ‖w‖)) := by
  refine ⟨‖fourForm‖ + 1, by positivity, fun a b v w => ?_⟩
  rw [← fourForm_apply]
  refine (fourForm.le_opNorm _).trans ?_
  rw [Fin.prod_univ_four]
  change ‖fourForm‖ * (‖a‖ * ‖b‖ * ‖v‖ * ‖w‖) ≤ _
  rw [mul_assoc (‖a‖ * ‖b‖)]
  gcongr
  linarith

/-- The trace of the two-form of a complex line. -/
theorem sq_norm_le_fourDet (h : ∀ x, ‖j x - I • x‖ ≤ ‖x‖ / 8) (v : ℂ × ℂ) : ‖v‖ ^ 2 ≤
    2 * (fourDet (1, 0) (I, 0) v (j v) + fourDet (0, 1) (0, I) v (j v)) := by
  obtain ⟨e, he⟩ : ∃ e, e = j v - I • v := ⟨_, rfl⟩
  have h₁ : ‖e‖ ≤ ‖v‖ / 8 := he ▸ h v
  have h₂ : fourDet (1, 0) (I, 0) v (j v) + fourDet (0, 1) (0, I) v (j v) =
      ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 + (conj v.1 * e.1).im + (conj v.2 * e.2).im := by
    rw [(sub_eq_iff_eq_add.1 he.symm : j v = e + I • v), fourDet_eq, fourDet_eq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  have h₃ (a b : ℂ) : -(‖a‖ * ‖b‖) ≤ (conj a * b).im := by
    have := neg_le_of_abs_le (Complex.abs_im_le_norm (conj a * b))
    rwa [norm_mul, RCLike.norm_conj] at this
  have h₄ : ‖v.1‖ * ‖e.1‖ ≤ ‖v.1‖ * (‖v‖ / 8) := by
    gcongr
    exact (norm_fst_le e).trans h₁
  have h₅ : ‖v.2‖ * ‖e.2‖ ≤ ‖v.2‖ * (‖v‖ / 8) := by
    gcongr
    exact (norm_snd_le e).trans h₁
  have h₆ := h₃ v.1 e.1
  have h₇ := h₃ v.2 e.2
  rw [h₂]
  rcases max_choice ‖v.1‖ ‖v.2‖ with h₀ | h₀ <;> rw [Prod.norm_def, h₀] at h₄ h₅ ⊢ <;>
    nlinarith [sq_nonneg (‖v.1‖ - ‖v.2‖), sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]

end EmbeddedContact
