/-
A generic direction of the plane, off finitely many critical cones and lines.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A generic direction of the plane

For a continuously differentiable plane curve `γ`, the directions orthogonal to both a point
`γ t ≠ 0` of the curve and the velocity at this point are the critical values of the angle of
the curve, so they form a null set: the lines through the origin that they span are the image
of the critical set of the map `(t, r) ↦ r • J (γ t)`, where `J (x, y) = (-y, x)` is the
quarter turn.  Hence finitely many curves and finitely many lines leave a direction free.

## Main results

* `Analysis.det_prod_fst_snd`: the determinant of an endomorphism of the plane given by its four
  coefficients.
* `Analysis.hasFDerivAt_smul_rot`: the derivative of `(t, r) ↦ r • J (γ t)`.
* `Analysis.exists_direction_off_cones`: there is a unit vector that is orthogonal to none of
  finitely many given nonzero vectors, and never orthogonal to both a nonzero point and the
  velocity of any of finitely many given continuously differentiable curves.
-/

open MeasureTheory Set

namespace Analysis

/-- The determinant of the endomorphism `(x, y) ↦ (a x + b y, c x + d y)` of the plane. -/
theorem det_prod_fst_snd (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det =
      a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd]

/-- The derivative of the map `(t, r) ↦ r • J (γ t)`, where `J (x, y) = (-y, x)`, at a point
where the curve `γ` has the derivative `γ'`: its columns are `r • J γ'` and `J (γ t)`. -/
theorem hasFDerivAt_smul_rot {γ : ℝ → ℝ × ℝ} {t : ℝ} {γ' : ℝ × ℝ} (hγ : HasDerivAt γ γ' t)
    (r : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => (-(p.2 * (γ p.1).2), p.2 * (γ p.1).1))
      (((-(r * γ'.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(γ t).2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((r * γ'.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (γ t).1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, r) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, r) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, r) :=
    hasFDerivAt_snd
  have hγ' : HasFDerivAt (fun p : ℝ × ℝ => γ p.1) _ (t, r) :=
    hγ.hasFDerivAt.comp (t, r) hfst
  refine ((hsnd.mul hγ'.snd).neg.prodMk (hsnd.mul hγ'.fst)).congr_fderiv ?_
  ext <;> simp

/-- **A generic direction of the plane.**  Given finitely many continuously differentiable plane
curves and finitely many nonzero vectors, there is a unit vector `(c, s)` that is orthogonal to
none of the vectors, and that is never orthogonal to both a point of one of the curves and the
velocity of the curve at this point, unless the point is the origin. -/
theorem exists_direction_off_cones {ι : Type*} [Finite ι] (γ : ι → ℝ → ℝ × ℝ)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (F : Finset (ℝ × ℝ)) (hF : ∀ v ∈ F, v ≠ 0) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      (∀ i t, c * (γ i t).1 + s * (γ i t).2 = 0 →
        c * (deriv (γ i) t).1 + s * (deriv (γ i) t).2 = 0 → γ i t = 0) ∧
      ∀ v ∈ F, c * v.1 + s * v.2 ≠ 0 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  -- the critical cones are null
  have hcone : ∀ i, volume ((fun p : ℝ × ℝ => (-(p.2 * (γ i p.1).2), p.2 * (γ i p.1).1)) ''
      {p | (γ i p.1).1 * (deriv (γ i) p.1).2 - (γ i p.1).2 * (deriv (γ i) p.1).1 = 0}) = 0 := by
    intro i
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun p : ℝ × ℝ => ((-(p.2 * (deriv (γ i) p.1).2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-(γ i p.1).2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((p.2 * (deriv (γ i) p.1).1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (γ i p.1).1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun p _ => (hasFDerivAt_smul_rot
        (((hγ i).differentiable one_ne_zero) p.1).hasDerivAt p.2).hasFDerivWithinAt) ?_
    intro p hp
    rw [det_prod_fst_snd]
    have hp' : (γ i p.1).1 * (deriv (γ i) p.1).2 - (γ i p.1).2 * (deriv (γ i) p.1).1 = 0 := hp
    linear_combination (-p.2) * hp'
  -- the lines orthogonal to the given vectors are null
  have hline : ∀ v ∈ F, volume {w : ℝ × ℝ | w.1 * v.1 + w.2 * v.2 = 0} = 0 := by
    intro v hv
    have hne : LinearMap.ker (v.1 • LinearMap.fst ℝ ℝ ℝ + v.2 • LinearMap.snd ℝ ℝ ℝ) ≠ ⊤ := by
      intro h
      have hv' : v ∈ LinearMap.ker (v.1 • LinearMap.fst ℝ ℝ ℝ + v.2 • LinearMap.snd ℝ ℝ ℝ) :=
        h ▸ Submodule.mem_top
      have h0 : v.1 * v.1 + v.2 * v.2 = 0 := by simpa [LinearMap.mem_ker] using hv'
      have h1 : v.1 * v.1 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      have h2 : v.2 * v.2 = 0 := by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
      exact hF v hv (Prod.ext (mul_self_eq_zero.1 h1) (mul_self_eq_zero.1 h2))
    have h0 := Measure.addHaar_submodule volume _ hne
    have hset : {w : ℝ × ℝ | w.1 * v.1 + w.2 * v.2 = 0} =
        (LinearMap.ker (v.1 • LinearMap.fst ℝ ℝ ℝ + v.2 • LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) := by
      ext w
      simp [LinearMap.mem_ker, mul_comm]
    rw [hset]
    exact h0
  -- a vector outside the cones, the lines and the origin
  have hB : volume ((⋃ i, (fun p : ℝ × ℝ => (-(p.2 * (γ i p.1).2), p.2 * (γ i p.1).1)) ''
      {p | (γ i p.1).1 * (deriv (γ i) p.1).2 - (γ i p.1).2 * (deriv (γ i) p.1).1 = 0}) ∪
      (⋃ v ∈ F, {w : ℝ × ℝ | w.1 * v.1 + w.2 * v.2 = 0}) ∪ {0}) = 0 :=
    measure_union_null (measure_union_null (measure_iUnion_null_iff.2 hcone)
      ((measure_biUnion_null_iff F.countable_toSet).2 hline)) (measure_singleton _)
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w ∉ (⋃ i, (fun p : ℝ × ℝ =>
      (-(p.2 * (γ i p.1).2), p.2 * (γ i p.1).1)) ''
      {p | (γ i p.1).1 * (deriv (γ i) p.1).2 - (γ i p.1).2 * (deriv (γ i) p.1).1 = 0}) ∪
      (⋃ v ∈ F, {w : ℝ × ℝ | w.1 * v.1 + w.2 * v.2 = 0}) ∪ {0} := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon] at hB
    exact isOpen_univ.measure_ne_zero volume univ_nonempty hB
  have hw0 : w ≠ 0 := fun h => hw (Or.inr h)
  have hpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases eq_or_ne w.1 0 with h1 | h1
    · have h2 : w.2 ≠ 0 := fun h2 => hw0 (Prod.ext h1 h2)
      positivity
    · positivity
  have hN : 0 < Real.sqrt (w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_pos.2 hpos
  have hN2 : Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨w.1 / Real.sqrt (w.1 ^ 2 + w.2 ^ 2), w.2 / Real.sqrt (w.1 ^ 2 + w.2 ^ 2), ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hN2, div_self hpos.ne']
  · intro i t h1 h2
    by_contra hne
    have h1' : w.1 * (γ i t).1 + w.2 * (γ i t).2 = 0 := by
      have := congrArg (fun x => x * Real.sqrt (w.1 ^ 2 + w.2 ^ 2)) h1
      field_simp at this
      linarith
    have h2' : w.1 * (deriv (γ i) t).1 + w.2 * (deriv (γ i) t).2 = 0 := by
      have := congrArg (fun x => x * Real.sqrt (w.1 ^ 2 + w.2 ^ 2)) h2
      field_simp at this
      linarith
    have hab : 0 < (γ i t).1 ^ 2 + (γ i t).2 ^ 2 := by
      rcases eq_or_ne (γ i t).1 0 with ha | ha
      · have hb : (γ i t).2 ≠ 0 := fun hb => hne (Prod.ext ha hb)
        positivity
      · positivity
    obtain ⟨r, e1, e2⟩ : ∃ r : ℝ, w.1 = -(r * (γ i t).2) ∧ w.2 = r * (γ i t).1 := by
      refine ⟨(w.2 * (γ i t).1 - w.1 * (γ i t).2) / ((γ i t).1 ^ 2 + (γ i t).2 ^ 2), ?_, ?_⟩
      · field_simp
        linear_combination (γ i t).1 * h1'
      · field_simp
        linear_combination (γ i t).2 * h1'
    have hr : r ≠ 0 := by
      rintro rfl
      exact hw0 (Prod.ext (by simpa using e1) (by simpa using e2))
    have hS : (γ i t).1 * (deriv (γ i) t).2 - (γ i t).2 * (deriv (γ i) t).1 = 0 := by
      refine mul_left_cancel₀ hr ?_
      linear_combination h2' - (deriv (γ i) t).1 * e1 - (deriv (γ i) t).2 * e2
    exact hw (Or.inl (Or.inl (mem_iUnion.2 ⟨i, (t, r), hS, Prod.ext e1.symm e2.symm⟩)))
  · intro v hv h
    refine hw (Or.inl (Or.inr (mem_iUnion₂.2 ⟨v, hv, ?_⟩)))
    have := congrArg (fun x => x * Real.sqrt (w.1 ^ 2 + w.2 ^ 2)) h
    field_simp at this
    show w.1 * v.1 + w.2 * v.2 = 0
    linarith

end Analysis
