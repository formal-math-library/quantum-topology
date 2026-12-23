/-
Orientations of normal forms on the triangle under the cyclic symmetry.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Change

/-!
# Orientations under the cyclic symmetry

The factor of the automorphism is bounded on the triangle, so turning keeps continuity of families
of potentials in the weighted sup norm.  An orientation of the normal forms with the ends `-c`,
`a`, `-b` therefore pulls back to one with the ends `a`, `b`, `c`.

## Main results

* `FarFloer.Signs.exists_bound_rotationFactor`: the bound.
* `FarFloer.Signs.IsTriangleSupContinuous.rotate`: continuity of turned families.
* `FarFloer.Signs.IsTriangleModelSign.rotate`: orientations are pulled back.
-/

open Set Complex SingularInstanton FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ}

/-- A function with a limit at an end is bounded there. -/
theorem exists_norm_le_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) :
    ∃ T C : ℝ, 0 ≤ T ∧ ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C := by
  obtain ⟨T, -, -, hT, -, -, -, hb, -⟩ := h.exists_bounds_ge 0
  obtain ⟨C, hC⟩ := hb.2 0
  refine ⟨T, C, hT, fun p hp ht => ?_⟩
  have h := hC (endMap σ p) ⟨(endMap_mem_strip σ hp).1, show T ≤ (endMap σ p).2 by
    rwa [endMap_apply]⟩
  rwa [norm_iteratedFDerivWithin_zero, Function.comp_apply, endMap_endMap] at h

/-- **The factor of the automorphism is bounded on the triangle.** -/
theorem exists_bound_rotationFactor : ∃ C : ℝ, ∀ p ∈ triangleStrip, ‖rotationFactor p‖ ≤ C := by
  obtain ⟨hk, l, hc⟩ := exists_endLimit_rotationFactor
  obtain ⟨l₁, h₁⟩ := hk 1
  obtain ⟨l₂, h₂⟩ := hk (-1)
  obtain ⟨T₁, C₁, -, b₁⟩ := exists_norm_le_of_endLimit h₁
  obtain ⟨T₂, C₂, -, b₂⟩ := exists_norm_le_of_endLimit h₂
  obtain ⟨T₃, C₃, -, b₃⟩ := exists_norm_le_of_endLimit hc
  obtain ⟨K, hK, hKs, hcase⟩ := triangle_cases (max (max T₁ T₂) T₃)
  obtain ⟨C₀, b₀⟩ := hK.exists_bound_of_continuousOn
    (contDiffOn_rotationFactor.continuousOn.mono hKs)
  refine ⟨max (max C₀ C₁) (max C₂ C₃), fun p hp => ?_⟩
  rcases hcase p hp with h | h | ⟨q, hq, -, hqT, rfl⟩
  · exact (b₀ p h).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_or_gt 0 p.2 with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact (b₁ p hp.1 (by simpa using (le_max_left _ _).trans ((le_max_left _ _).trans h))).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · rw [abs_of_neg h0] at h
      exact (b₂ p hp.1 (by simpa using (le_max_right _ _).trans ((le_max_left _ _).trans h))).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · refine (b₃ q hq ?_).trans ((le_max_right _ _).trans (le_max_right _ _))
    simp
    linarith [le_max_right (max T₁ T₂) T₃]

/-- Turned families of potentials stay continuous. -/
theorem IsTriangleSupContinuous.rotate {P : Type*} [TopologicalSpace P]
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {K : Set P}
    (h : IsTriangleSupContinuous S K) :
    IsTriangleSupContinuous (fun τ => rotatePotential (S τ)) K := by
  obtain ⟨C, hC⟩ := exists_bound_rotationFactor
  intro τ₀ hτ₀ ε hε
  filter_upwards [h τ₀ hτ₀ (ε / (|C| + 1)) (by positivity)] with τ hτ p hp
  have hR := mapsTo_cornerCoord hp
  have hb := hτ _ hR
  rw [norm_smul, Real.norm_of_nonneg (triangleWeight_pos hR.2).le] at hb
  rw [norm_smul, Real.norm_of_nonneg (triangleWeight_pos hp.2).le]
  simp only [rotatePotential]
  rw [← ContinuousLinearMap.comp_sub]
  set D := S τ (cornerCoord p) - S τ₀ (cornerCoord p)
  set k := cornerDeriv 0 (equivRealProdCLM.symm p)
  have hcomp : ‖(scaleBy (conj k) (FloerAnalysis.Gauge.mulI d)).comp D‖ ≤ ‖k‖ * ‖D‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      rw [ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, norm_smul, RCLike.norm_conj,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg _)
  have hw := (triangleWeight_pos hR.2).ne'
  have e : triangleWeight p * ‖k‖ = ‖rotationFactor p‖ * triangleWeight (cornerCoord p) := by
    rw [rotationFactor, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (triangleWeight_pos hp.2).le (triangleWeight_pos hR.2).le)]
    field_simp
    rfl
  calc triangleWeight p * _ ≤ triangleWeight p * (‖k‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left hcomp (triangleWeight_pos hp.2).le
    _ = ‖rotationFactor p‖ * (triangleWeight (cornerCoord p) * ‖D‖) := by
        rw [← mul_assoc, e, mul_assoc]
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) := mul_le_mul ((hC p hp).trans (by linarith [le_abs_self C]))
        hb (mul_nonneg (triangleWeight_pos hR.2).le (norm_nonneg _)) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- **Orientations are pulled back by the automorphism.** -/
theorem IsTriangleModelSign.rotate
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (h : IsTriangleModelSign (-c) a (-b) sgn) :
    IsTriangleModelSign a b c fun S f =>
      sgn (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back) := by
  have hI : ∀ S, IsTrianglePotential a b c S →
      (rotateChange d).Intertwines (triangleModelOperator S)
        (triangleModelOperator (rotatePotential S)) :=
    fun S hS => rotateChange_intertwines hS.isTriangleField
  refine ⟨fun S f hS hf => h.eq_one_or _ _ hS.rotate ((rotateChange d).isFraming (hI S hS) hf),
    fun S f g hS hf hg => ?_, fun S f g σ hS hSc hf hg hσ => ?_⟩
  · rw [h.mul_relSign _ _ _ hS.rotate ((rotateChange d).isFraming (hI S hS) hf)
      ((rotateChange d).isFraming (hI S hS) hg)]
    exact congrArg _ ((rotateChange d).relSign_transport (hI S hS) hf hg)
  · exact h.transport (fun τ => rotatePotential (S τ)) _ _ σ (fun τ hτ => (hS τ hτ).rotate)
      hSc.rotate
      ((rotateChange d).isFraming (hI _ (hS 0 (left_mem_Icc.2 zero_le_one))) hf)
      ((rotateChange d).isFraming (hI _ (hS 1 (right_mem_Icc.2 zero_le_one))) hg)
      ((rotateChange d).transportSign (fun τ hτ => hI _ (hS τ hτ)) hf hg hσ)

end FarFloer.Signs
