/-
Directions in three-space as points of the Riemann sphere.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldSphere

/-!
# Directions in three-space

The unit vectors of three-space are the points of the Riemann sphere.

## Main definition

* `BareCurves.turnedVector z`: the unit vector of a point.  It is for lemmas only.

## Main results

* `BareCurves.exists_spherePoint`: the direction of a vector depends continuously on the vector.
* `BareCurves.exists_rayTurn`: each vector other than zero can be moved to an axis.
-/

open KnotContact SkeinCount

noncomputable section

namespace BareCurves

/-- The unit vector of a point of the Riemann sphere, after a half turn. -/
def turnedVector (z : OnePoint ℂ) : Space :=
  !₂[-sphereVector z 0, sphereVector z 1, -sphereVector z 2]

/-- The vector depends continuously on the point. -/
theorem continuous_turnedVector : Continuous turnedVector := by
  have h (i : Fin 3) : Continuous fun z => sphereVector z i :=
    (continuous_apply i).comp continuous_sphereVector
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i
  exacts [(h 0).neg, h 1, (h 2).neg]

/-- Different points have different vectors. -/
theorem turnedVector_injective : Function.Injective turnedVector := fun z w h => by
  refine bijective_sphereVector.1 (Subtype.ext (Prod.ext (funext fun i => ?_) rfl))
  have h0 : -sphereVector z 0 = -sphereVector w 0 := congrArg (fun v : Space => v 0) h
  have h1 : sphereVector z 1 = sphereVector w 1 := congrArg (fun v : Space => v 1) h
  have h2 : -sphereVector z 2 = -sphereVector w 2 := congrArg (fun v : Space => v 2) h
  fin_cases i
  exacts [neg_injective h0, h1, neg_injective h2]

private theorem norm_sq (y : Space) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

/-- The coordinate of the point of a vector. -/
theorem norm_smul_turnedVector {y : Space} (h : ‖y‖ + y 2 ≠ 0) : ‖y‖ • turnedVector
    ((⟨-y 0 / (‖y‖ + y 2), -y 1 / (‖y‖ + y 2)⟩ : ℂ) : OnePoint ℂ) = y := by
  have h1 := norm_sq y
  have h2 : ‖y‖ ≠ 0 := fun h2 => h (by
    rw [h2, zero_add, norm_eq_zero.1 h2]
    rfl)
  set z : ℂ := ⟨-y 0 / (‖y‖ + y 2), -y 1 / (‖y‖ + y 2)⟩
  have h3 : 1 + ‖z‖ ^ 2 = 2 * ‖y‖ / (‖y‖ + y 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show 1 + (-y 0 / (‖y‖ + y 2) * (-y 0 / (‖y‖ + y 2)) +
      -y 1 / (‖y‖ + y 2) * (-y 1 / (‖y‖ + y 2))) = _
    field_simp
    linear_combination -h1
  have h4 : ‖z‖ ^ 2 - 1 = -2 * y 2 / (‖y‖ + y 2) := by
    rw [eq_sub_of_add_eq' h3]
    field_simp
    ring
  have h5 : sphereVector (z : OnePoint ℂ) = ![-y 0 / ‖y‖, y 1 / ‖y‖, -y 2 / ‖y‖] := by
    show lineVector z = _
    rw [lineVector, h3, h4]
    ext i
    fin_cases i <;> simp [z] <;> field_simp
  ext i
  fin_cases i <;> simp [turnedVector, h5] <;> field_simp

/-- The vector of zero is on the axis. -/
theorem turnedVector_zero : turnedVector ((0 : ℂ) : OnePoint ℂ) = EuclideanSpace.single 2 1 := by
  have h := norm_smul_turnedVector (y := EuclideanSpace.single 2 1) (by simp)
  have h1 : (⟨-(EuclideanSpace.single 2 1 : Space) 0 / (‖(EuclideanSpace.single 2 1 : Space)‖ +
      (EuclideanSpace.single 2 1 : Space) 2), -(EuclideanSpace.single 2 1 : Space) 1 /
        (‖(EuclideanSpace.single 2 1 : Space)‖ + (EuclideanSpace.single 2 1 : Space) 2)⟩ : ℂ) = 0 :=
    Complex.ext (by simp) (by simp)
  rwa [h1, PiLp.norm_single, norm_one, one_smul] at h

/-- The vectors have length one. -/
theorem norm_turnedVector (z : OnePoint ℂ) : ‖turnedVector z‖ = 1 := by
  have h := (sphereVector_mem z).1.1
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simpa [turnedVector, dotProduct, Fin.sum_univ_three, sq] using h

/-- The direction of a vector that is not zero, as a point of the Riemann sphere. -/
theorem exists_spherePoint {X : Type*} [TopologicalSpace X] {g : X → Space} (hg : Continuous g)
    (h0 : ∀ x, g x ≠ 0) : ∃ f : C(X, OnePoint ℂ), ∀ x, ‖g x‖ • turnedVector (f x) = g x := by
  have h1 (x : X) : ∃ z, ‖g x‖ • turnedVector z = g x := by
    by_cases h : ‖g x‖ + g x 2 = 0
    · have h2 := norm_sq (g x)
      rw [eq_neg_of_add_eq_zero_left h] at h2
      have h3 : g x 0 = 0 := by nlinarith
      have h4 : g x 1 = 0 := by nlinarith
      refine ⟨OnePoint.infty, ?_⟩
      ext i
      fin_cases i
      · simp [turnedVector, sphereVector, h3]
      · simp [turnedVector, sphereVector, h4]
      · simp [turnedVector, sphereVector, ← eq_neg_of_add_eq_zero_right h]
    · exact ⟨_, norm_smul_turnedVector h⟩
  choose f hf using h1
  have h2 : Topology.IsInducing turnedVector :=
    (continuous_turnedVector.isClosedEmbedding turnedVector_injective).isInducing
  refine ⟨⟨f, h2.continuous_iff.2 ?_⟩, hf⟩
  have h3 : turnedVector ∘ f = fun x => ‖g x‖⁻¹ • g x := funext fun x => by
    rw [Function.comp_apply, eq_inv_smul_iff₀ (norm_ne_zero_iff.2 (h0 x)), hf]
  rw [h3]
  exact (hg.norm.inv₀ fun x => norm_ne_zero_iff.2 (h0 x)).smul hg

/-- A vector other than zero can be moved to the axis by linear maps that keep the orientation. -/
theorem exists_rayTurn {c : Space} (hc : c ≠ 0) :
    ∃ R : unitInterval → Space →L[ℝ] Space, Continuous R ∧ R 0 = .id ℝ Space ∧
      (∀ t, 0 < (R t).det) ∧ R 1 c = EuclideanSpace.single 2 1 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)
  have hT (A : Matrix (Fin 3) (Fin 3) ℝ) : (T A).det = A.det := by
    show LinearMap.det (Matrix.toLpLin 2 2 A) = _
    rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  obtain ⟨A, hA, hAc⟩ : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det ∧
      T A c = EuclideanSpace.single 2 1 := by
    obtain ⟨L, hL⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hc
      (y := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp)
    have h1 : (T.symm L).det = (L : Space →L[ℝ] Space).det := by
      rw [← hT, T.apply_symm_apply]
    have h2 : T (T.symm L) c = EuclideanSpace.single 2 1 := by
      rw [T.apply_symm_apply]
      exact hL
    have h0 : (L : Space →L[ℝ] Space).det ≠ 0 := L.toLinearEquiv.isUnit_det'.ne_zero
    rcases h0.lt_or_gt with h | h
    · refine ⟨Matrix.diagonal ![-1, 1, 1] * T.symm L, ?_, ?_⟩
      · rw [Matrix.det_mul, h1, Matrix.det_diagonal, Fin.prod_univ_three]
        have h3 : (-1 : ℝ) * 1 * 1 < 0 := by norm_num
        exact mul_pos_of_neg_of_neg h3 h
      · rw [map_mul, mul_apply_eq_comp, h2]
        ext i
        fin_cases i <;> simp [T, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
    · exact ⟨T.symm L, h1 ▸ h, h2⟩
  obtain ⟨γ, hγ⟩ := (Matrix.joinedIn_detPos_one hA).symm
  have hTc : Continuous T := T.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  refine ⟨fun t => T (γ t), hTc.comp γ.continuous, ?_, fun t => ?_, ?_⟩
  · exact (congrArg T γ.source).trans (map_one T)
  · exact (hγ t).trans_eq (hT _).symm
  · exact (congrArg (fun A => T A c) γ.target).trans hAc

end BareCurves
