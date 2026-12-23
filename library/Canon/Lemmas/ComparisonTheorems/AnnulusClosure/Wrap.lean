/-
The strip around the annulus.
-/
import Canon.Homfly.AnnulusClosure.Tangle
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Homfly.Rectangle

/-!
# The strip around the annulus

The map `ComparisonTheorems.AnnulusClosure.wrap n` wraps the strip `[0, n + 1] × [-1, 1]` once around the
annulus. Over the rectangle `[0, n + 1] × [0, 1]` it is an orientation-preserving embedding.

## Main results

* `ComparisonTheorems.AnnulusClosure.fderiv_wrap`: its differential.
* `ComparisonTheorems.AnnulusClosure.isEmbeddingFamily_wrap`: it embeds the thickened rectangle into the
  thickened annulus and preserves the orientation.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Braid.ClosedBraid (cyl)
open Homfly.Annulus (region)
open scoped ContDiff

variable (n : ℕ)

/-- The wrapping of the strip is smooth. -/
theorem contDiff_wrap : ContDiff ℝ ∞ (wrap n) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 - p 0 / ((n : ℝ) + 1) :=
    contDiff_const.sub ((h 0).div_const _)
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.pi * (1 - p 1) :=
    contDiff_const.mul (contDiff_const.sub (h 1))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact h0.mul h1.cos
  · exact h0.mul h1.sin
  · exact h 2

/-- The differential of the wrapping. -/
theorem fderiv_wrap (p u : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (wrap n) p u =
    !₂[-(u 0 / (n + 1)) * Real.cos (Real.pi * (1 - p 1)) +
        (2 - p 0 / (n + 1)) * (Real.pi * u 1 * Real.sin (Real.pi * (1 - p 1))),
      -(u 0 / (n + 1)) * Real.sin (Real.pi * (1 - p 1)) -
        (2 - p 0 / (n + 1)) * (Real.pi * u 1 * Real.cos (Real.pi * (1 - p 1))), u 2] := by
  have h1 : HasDerivAt (fun t : ℝ => wrap n (p + t • u)) (fderiv ℝ (wrap n) p u) 0 := by
    have hp : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p
    have hw := ((contDiff_wrap n).differentiable (by simp) (p + (0 : ℝ) • u)).hasFDerivAt
    simpa [Function.comp_def] using hw.comp_hasDerivAt (0 : ℝ) hp
  have hi : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => p i + t * u i) (u i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u i)).const_add (p i)
  have h0 : HasDerivAt (fun t : ℝ => 2 - (p 0 + t * u 0) / ((n : ℝ) + 1)) (-(u 0 / (n + 1))) 0 := by
    simpa using ((hi 0).div_const ((n : ℝ) + 1)).const_sub 2
  have ha : HasDerivAt (fun t : ℝ => Real.pi * (1 - (p 1 + t * u 1))) (-(Real.pi * u 1)) 0 := by
    simpa using ((hi 1).const_sub 1).const_mul Real.pi
  ext i
  have hc := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h1
  fin_cases i
  · refine hc.unique ((h0.mul ha.cos).congr_deriv ?_)
    simp [mul_comm (Real.sin _)]
  · refine hc.unique ((h0.mul ha.sin).congr_deriv ?_)
    simp
    ring
  · exact hc.unique (hi 2)

/-- The differential of the wrapping keeps the vertical vector. -/
theorem fderiv_wrap_vertical (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (wrap n) p vertical = vertical := by
  rw [fderiv_wrap]
  ext i
  fin_cases i <;> simp [vertical]

/-- Wrapping a curve with vertical field gives the wrapped curve with vertical field. -/
theorem image_pushPoints_wrap {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ)
    (S : Set ℝ) : pushPoints (wrap n) '' framedPointsOn γ (fun _ => vertical) S =
      framedPointsOn (fun t => wrap n (γ t)) (fun _ => vertical) S := by
  have hd : ∀ t, fderiv ℝ (wrap n) (γ t) (deriv γ t) = deriv (fun u => wrap n (γ u)) t := fun t =>
    (((contDiff_wrap n).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ t).hasDerivAt).deriv.symm
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
    exact ⟨t, ht, a, e, b, ha, he, by simp [pushPoints, hd, fderiv_wrap_vertical]⟩
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [pushPoints, hd, fderiv_wrap_vertical]⟩

/-- The distance of a wrapped point from the axis. -/
theorem norm_shadow_wrap {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 < n + 1) :
    ‖shadow (wrap n p)‖ = 2 - p 0 / (n + 1) := by
  have h : p 0 / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 hp
  rw [Annulus.norm_shadow, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by linarith)]
  simp [wrap, cyl]
  linear_combination (2 - p 0 / ((n : ℝ) + 1)) ^ 2 *
    Real.sin_sq_add_cos_sq (Real.pi * (1 - p 1))

/-- The thickened interior of the rectangle. -/
theorem mem_thickening_standardBox {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ thickening (PlanarAlgebra.standardBox n) ↔ (0 < p 0 ∧ p 0 < n + 1) ∧ 0 < p 1 ∧ p 1 < 1 := by
  show shadow p ∈ interior (PlanarAlgebra.standardBox n) ↔ _
  rw [PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm, interior_Icc, interior_Icc]
  rfl

/-- **The wrapping embeds the thickened rectangle into the thickened annulus** and preserves the
orientation. -/
theorem isEmbeddingFamily_wrap : IsEmbeddingFamily (fun _ => PlanarAlgebra.standardBox n) region
    fun _ : Fin 1 => wrap n := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨fun _ => (contDiff_wrap n).contDiffOn, fun _ p hp => ?_,
    fun i j p hp q hq h => ⟨Subsingleton.elim _ _, ?_⟩, fun _ p hp => ?_⟩
  · have hp' := (mem_thickening_standardBox n).1 hp
    have h1 : p 0 / ((n : ℝ) + 1) < 1 := (div_lt_one hn).2 hp'.1.2
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, fderiv_wrap]
    simp
    have hs := Real.sin_sq_add_cos_sq (Real.pi * (1 - p 1))
    have : 0 < (2 - p 0 / ((n : ℝ) + 1)) * Real.pi * ((n : ℝ) + 1)⁻¹ :=
      mul_pos (mul_pos (by linarith) Real.pi_pos) (inv_pos.2 hn)
    nlinarith
  · have hp' := (mem_thickening_standardBox n).1 hp
    have hq' := (mem_thickening_standardBox n).1 hq
    have h0 : p 0 = q 0 := by
      have := congrArg (fun y => ‖shadow y‖) h
      simp only [norm_shadow_wrap n hp'.1.2, norm_shadow_wrap n hq'.1.2] at this
      have := (div_left_inj' hn.ne').1 (sub_right_injective this)
      exact this
    have h1 : p 0 / ((n : ℝ) + 1) < 1 := (div_lt_one hn).2 hp'.1.2
    have hr : 2 - p 0 / ((n : ℝ) + 1) ≠ 0 := by linarith
    have hc : Real.cos (Real.pi * (1 - p 1)) = Real.cos (Real.pi * (1 - q 1)) := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
      simp only [wrap, h0] at this
      simpa [cyl, h0 ▸ hr] using this
    have h2 := Real.injOn_cos
      ⟨by nlinarith [Real.pi_pos, hp'.2.2], by nlinarith [Real.pi_pos, hp'.2.1]⟩
      ⟨by nlinarith [Real.pi_pos, hq'.2.2], by nlinarith [Real.pi_pos, hq'.2.1]⟩ hc
    have h3 : p 1 = q 1 := by
      have := mul_left_cancel₀ Real.pi_ne_zero h2
      linarith
    have h4 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    ext i
    fin_cases i
    · exact h0
    · exact h3
    · simpa [wrap, cyl] using h4
  · have hp' := (mem_thickening_standardBox n).1 hp
    have h1 : p 0 / ((n : ℝ) + 1) < 1 := (div_lt_one hn).2 hp'.1.2
    have h2 : 0 < p 0 / ((n : ℝ) + 1) := div_pos hp'.1.1 hn
    rw [Annulus.mem_thickening_region, norm_shadow_wrap n hp'.1.2]
    constructor <;> linarith

end ComparisonTheorems.AnnulusClosure
