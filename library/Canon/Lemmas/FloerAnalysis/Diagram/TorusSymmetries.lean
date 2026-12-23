/-
Reflection, half turn and quarter turn of the torus of two angles.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Symmetries of the torus of two angles

* `FloerAnalysis.TorusSymmetries.reflection`: `(u, v) ↦ (u⁻¹, v)`, whose derivative is
  `z ↦ -conj z` in the charts of the torus, of determinant `-1`.
* `FloerAnalysis.TorusSymmetries.halfTurn`: `(u, v) ↦ (u⁻¹, v⁻¹)`, whose derivative is `z ↦ -z`,
  of determinant `1`.
* `FloerAnalysis.TorusSymmetries.quarterTurn c`: `(u, v) ↦ (c v, u⁻¹)`, a holomorphic map.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer Filter

noncomputable section

namespace FloerAnalysis.TorusSymmetries

variable {F : AngleTorus → AngleTorus} {L : ℂ →L[ℝ] ℂ}

/-- A continuous map of the torus that is the linear map `L` in the charts at every point. -/
def IsChartLinear (F : AngleTorus → AngleTorus) (L : ℂ →L[ℝ] ℂ) : Prop :=
  Continuous F ∧ ∀ p, ∀ w ∈ (AngleTorus.chart p).target,
    AngleTorus.chart (F p) (F ((AngleTorus.chart p).symm w)) = L w

/-- In the charts such a map agrees with the linear map near the point. -/
theorem IsChartLinear.eventuallyEq (h : IsChartLinear F L) (p : AngleTorus) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p F =ᶠ[nhds (extChartAt 𝓘(ℝ, ℂ) p p)] L :=
  eventually_of_mem ((AngleTorus.chart p).open_target.mem_nhds
    ((AngleTorus.chart p).map_source (mem_chart_source ℂ p))) fun w hw => h.2 p w hw

/-- Such a map is smooth. -/
theorem IsChartLinear.contMDiff (h : IsChartLinear F L) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := fun p => by
  rw [contMDiffAt_iff]
  exact ⟨h.1.continuousAt,
    (L.contDiff.contDiffAt.congr_of_eventuallyEq (h.eventuallyEq p)).contDiffWithinAt⟩

/-- Its derivative is the linear map. -/
theorem IsChartLinear.mfderiv_eq (h : IsChartLinear F L) (p : AngleTorus) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p : ℂ →L[ℝ] ℂ) = L := by
  have h' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F p L :=
    ⟨h.1.continuousAt, (L.hasFDerivAt.congr_of_eventuallyEq (h.eventuallyEq p)).hasFDerivWithinAt⟩
  exact h'.mfderiv

/-- The angle coordinate about the inverse point of an inverted point is the negative. -/
theorem angleChart_inv (u₀ : Circle) {x : ℝ} (hx : x ∈ Ioo (-π) π) :
    AngleTorus.angleChart u₀⁻¹ (u₀ * Circle.exp x)⁻¹ = -x := by
  rw [mul_inv, ← Circle.exp_neg,
    AngleTorus.angleChart_mul_exp u₀⁻¹ (by linarith [hx.2]) (by linarith [hx.1])]

/-- The chart coordinates of a point of the target of a chart are less than `π` in size. -/
theorem mem_Ioo_of_mem_target {p : AngleTorus} {w : ℂ} (hw : w ∈ (AngleTorus.chart p).target) :
    w.re ∈ Ioo (-π) π ∧ w.im ∈ Ioo (-π) π :=
  ⟨hw.1, hw.2⟩

/-- The reflection of the first angle. -/
def reflect (q : AngleTorus) : AngleTorus := AngleTorus.mk q.1⁻¹ q.2

/-- The inversion of both angles. -/
def turn (q : AngleTorus) : AngleTorus := AngleTorus.mk q.1⁻¹ q.2⁻¹

/-- The reflection is `z ↦ -conj z` in the charts. -/
theorem isChartLinear_reflect :
    IsChartLinear reflect (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
  refine ⟨AngleTorus.continuous_mk (continuous_fst.inv) continuous_snd, fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart p.1⁻¹ (p.1 * Circle.exp w.re)⁻¹ : ℝ) : ℂ) +
    ((AngleTorus.angleChart p.2 (p.2 * Circle.exp w.im) : ℝ) : ℂ) * Complex.I = _
  rw [angleChart_inv _ h1, AngleTorus.angleChart_mul_exp _ h2.1 h2.2]
  apply Complex.ext <;> simp

/-- The inversion of both angles is `z ↦ -z` in the charts. -/
theorem isChartLinear_turn : IsChartLinear turn (-(ContinuousLinearMap.id ℝ ℂ)) := by
  refine ⟨AngleTorus.continuous_mk (continuous_fst.inv) (continuous_snd.inv), fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart p.1⁻¹ (p.1 * Circle.exp w.re)⁻¹ : ℝ) : ℂ) +
    ((AngleTorus.angleChart p.2⁻¹ (p.2 * Circle.exp w.im)⁻¹ : ℝ) : ℂ) * Complex.I = _
  rw [angleChart_inv _ h1, angleChart_inv _ h2]
  apply Complex.ext <;> simp

/-- The reflection of the torus. -/
def reflection : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := reflect
  invFun := reflect
  left_inv q := Prod.ext (inv_inv q.1) rfl
  right_inv q := Prod.ext (inv_inv q.1) rfl
  contMDiff_toFun := isChartLinear_reflect.contMDiff
  contMDiff_invFun := isChartLinear_reflect.contMDiff

/-- The half turn of the torus. -/
def halfTurn : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := turn
  invFun := turn
  left_inv q := Prod.ext (inv_inv q.1) (inv_inv q.2)
  right_inv q := Prod.ext (inv_inv q.1) (inv_inv q.2)
  contMDiff_toFun := isChartLinear_turn.contMDiff
  contMDiff_invFun := isChartLinear_turn.contMDiff

/-- The derivative of the reflection has determinant `-1`. -/
theorem det_mfderiv_reflection (p : AngleTorus) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) reflection p : ℂ →L[ℝ] ℂ).det = -1 := by
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) reflect p : ℂ →L[ℝ] ℂ).det = -1
  rw [isChartLinear_reflect.mfderiv_eq p]
  change LinearMap.det (-(Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) = -1
  rw [← neg_one_smul ℝ (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ), LinearMap.det_smul,
    Complex.finrank_real_complex]
  exact (congrArg _ Complex.det_conjAe).trans (by norm_num)

/-- The derivative of the half turn has determinant `1`. -/
theorem det_mfderiv_halfTurn (p : AngleTorus) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) halfTurn p : ℂ →L[ℝ] ℂ).det = 1 := by
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) turn p : ℂ →L[ℝ] ℂ).det = 1
  rw [isChartLinear_turn.mfderiv_eq p]
  change LinearMap.det (-LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1
  rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id]
  simp [Complex.finrank_real_complex]

/-- A map that multiplies by a complex number in the charts is holomorphic. -/
theorem IsChartLinear.contMDiff_complex {c : ℂ}
    (h : IsChartLinear F (ContinuousLinearMap.mul ℝ ℂ c)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ F := fun p => by
  rw [contMDiffAt_iff]
  exact ⟨h.1.continuousAt, ((contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq
    (f := fun w => c * w) (h.eventuallyEq p)).contDiffWithinAt⟩

/-- The map `(u, v) ↦ (c v, u⁻¹)` is the multiplication by `-i` in the charts. -/
theorem isChartLinear_quarterTurn (c : Circle) :
    IsChartLinear (fun q => AngleTorus.mk (c * q.2) q.1⁻¹)
      (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)) := by
  refine ⟨AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_snd)
    AngleTorus.continuous_fst.inv, fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart (c * p.2) (c * (p.2 * Circle.exp w.im)) : ℝ) : ℂ) +
    ((AngleTorus.angleChart p.1⁻¹ (p.1 * Circle.exp w.re)⁻¹ : ℝ) : ℂ) * Complex.I = _
  rw [angleChart_inv _ h1, ← mul_assoc, AngleTorus.angleChart_mul_exp _ h2.1 h2.2]
  apply Complex.ext <;> simp

/-- The map `(u, v) ↦ (v⁻¹, c u)` is the multiplication by `i` in the charts. -/
theorem isChartLinear_quarterTurn_symm (c : Circle) :
    IsChartLinear (fun q => AngleTorus.mk q.2⁻¹ (c * q.1))
      (ContinuousLinearMap.mul ℝ ℂ Complex.I) := by
  refine ⟨AngleTorus.continuous_mk AngleTorus.continuous_snd.inv
    (continuous_const.mul AngleTorus.continuous_fst), fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart p.2⁻¹ (p.2 * Circle.exp w.im)⁻¹ : ℝ) : ℂ) +
    ((AngleTorus.angleChart (c * p.1) (c * (p.1 * Circle.exp w.re)) : ℝ) : ℂ) * Complex.I = _
  rw [angleChart_inv _ h2, ← mul_assoc, AngleTorus.angleChart_mul_exp _ h1.1 h1.2]
  apply Complex.ext <;> simp

/-- A quarter turn of the torus, followed by a translation of the first angle. -/
def quarterTurn (c : Circle) : AngleTorus ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus where
  toFun q := AngleTorus.mk (c * q.2) q.1⁻¹
  invFun q := AngleTorus.mk q.2⁻¹ (c⁻¹ * q.1)
  left_inv q := Prod.ext (inv_inv q.1) (inv_mul_cancel_left c q.2)
  right_inv q := Prod.ext (mul_inv_cancel_left c q.1) (inv_inv q.2)
  contMDiff_toFun := (isChartLinear_quarterTurn c).contMDiff_complex
  contMDiff_invFun := (isChartLinear_quarterTurn_symm c⁻¹).contMDiff_complex

end FloerAnalysis.TorusSymmetries
