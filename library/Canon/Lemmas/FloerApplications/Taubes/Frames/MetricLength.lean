/-
The norms on the tangent spaces of a symplectisation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.ComplexLines

/-!
# Lengths of tangent vectors

The invariant metric of the symplectisation of a contact form gives norms on the tangent spaces. The
height and the Reeb component of a vector are at most as large as the vector, and so is its part in
the contact plane.

## Main results

* `FarFloer.Taubes.metricLength_add_le`: the triangle inequality.
* `FarFloer.Taubes.metricLength_contactPart_le`: the part in the contact plane.
-/

open EmbeddedContact Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

theorem metricForm_self_nonneg (x : M) (w : ℝ × Space) : 0 ≤ metricForm α J x w w := by
  obtain rfl | h := eq_or_ne w 0
  · rw [map_zero]
  · exact (metricForm_self_pos hα hJ x h).le

theorem sq_metricLength (x : M) (w : ℝ × Space) :
    metricLength α J x w ^ 2 = metricForm α J x w w :=
  Real.sq_sqrt (metricForm_self_nonneg hα hJ x w)

/-- **The triangle inequality** for the lengths of tangent vectors. -/
theorem metricLength_add_le (x : M) (w w' : ℝ × Space) :
    metricLength α J x (w + w') ≤ metricLength α J x w + metricLength α J x w' := by
  have h1 (v v' u : ℝ × Space) :
      metricForm α J x (v + v') u = metricForm α J x v u + metricForm α J x v' u := by
    rw [metricForm_comm hα hJ, map_add, metricForm_comm hα hJ, metricForm_comm hα hJ x u v']
  let B : LinearMap.BilinForm ℝ (ℝ × Space) := LinearMap.mk₂ ℝ (fun v u => metricForm α J x v u) h1
    (fun c v u => by rw [metricForm_comm hα hJ, map_smul, metricForm_comm hα hJ])
    (fun v => map_add _) fun c v => map_smul _ c
  have h2 : metricForm α J x w w' ^ 2 ≤ metricForm α J x w w * metricForm α J x w' w' :=
    B.apply_sq_le_of_symm (metricForm_self_nonneg hα hJ x) ⟨metricForm_comm hα hJ x⟩ w w'
  refine Real.sqrt_le_iff.2 ⟨by unfold metricLength; positivity, ?_⟩
  rw [← sq_metricLength hα hJ, ← sq_metricLength hα hJ, ← mul_pow] at h2
  have h3 := le_of_abs_le (abs_le_of_sq_le_sq h2 (by unfold metricLength; positivity))
  rw [h1, map_add, map_add, metricForm_comm hα hJ x w' w, ← sq_metricLength hα hJ x w,
    ← sq_metricLength hα hJ x w']
  linarith

theorem abs_fst_le_metricLength (x : M) (w : ℝ × Space) : |w.1| ≤ metricLength α J x w := by
  refine Real.abs_le_sqrt ?_
  have h1 := metricForm_self_nonneg hα hJ x (0, w.2)
  rw [metricForm_apply] at h1 ⊢
  simp only [zero_mul, zero_add] at h1
  linarith [pow_two w.1]

theorem abs_contactCovector_le_metricLength (x : M) (w : ℝ × Space) :
    |contactCovector α x w.2| ≤ metricLength α J x w := by
  refine Real.abs_le_sqrt ?_
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have h1 : 0 ≤ η ![w.2, L w.2] := (isComplexPlane hα hJ x).form_structure_nonneg
    ((isStableStructure_of_isContactForm hα hJ).complex_field x) w.2
  rw [metricForm_apply]
  change _ ≤ w.1 * w.1 + (_ + η ![w.2, L w.2])
  nlinarith [mul_self_nonneg w.1]

/-- **The part in the contact plane** of a tangent vector is at most as long as the vector. -/
theorem metricLength_contactPart_le (x : M) (w : ℝ × Space) : metricLength α J x
    (0, w.2 - contactCovector α x w.2 • reebVector α x) ≤ metricLength α J x w := by
  have h := isComplexPlane hα hJ x
  set A := contactCovector α x
  set R := reebVector α x
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  let L : Space →L[ℝ] Space := J x
  have hR : L R = 0 := (isStableStructure_of_isContactForm hα hJ).complex_field x
  have h1 : η ![w.2 - A w.2 • R, L (w.2 - A w.2 • R)] = η ![w.2, L w.2] := by
    rw [map_sub, map_smul, hR, smul_zero, sub_zero, sub_eq_add_neg, ← neg_smul]
    exact h.form_add_smul _ _ _
  have h2 : A (w.2 - A w.2 • R) = 0 := by
    rw [map_sub, map_smul, h.apply_reeb, smul_eq_mul, mul_one, sub_self]
  refine Real.sqrt_le_sqrt ?_
  rw [metricForm_apply, metricForm_apply]
  change 0 * 0 + (A (w.2 - A w.2 • R) * A (w.2 - A w.2 • R) +
    η ![w.2 - A w.2 • R, L (w.2 - A w.2 • R)]) ≤ w.1 * w.1 + (A w.2 * A w.2 + η ![w.2, L w.2])
  rw [h1, h2]
  nlinarith [mul_self_nonneg w.1, mul_self_nonneg (A w.2)]

end FarFloer.Taubes
