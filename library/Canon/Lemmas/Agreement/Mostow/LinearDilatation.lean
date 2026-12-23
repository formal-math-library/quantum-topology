/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Agreement.Mostow.QuasiConformal
import Canon.Geometry.Hyperbolic.Isometry
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The linear dilatation of a linear isomorphism

For a linear isomorphism of a real inner product space the displacements from the image of the
centre and the distances between the images of opposite points of a sphere differ by the factor
`2`. So the linear dilatation and the limit of the diametral distortion are both the ratio of the
greatest and the least stretch `‖f‖ * ‖f.symm‖`.

## Main results

* `RefAgreement.Mostow.linearDilatation_continuousLinearEquiv`
* `RefAgreement.Mostow.diametralDistortion_continuousLinearEquiv`
* `RefAgreement.Mostow.linearDilatation_eq_limsup_diametralDistortion`
-/

open scoped ENNReal Topology
open Filter Metric

namespace RefAgreement.Mostow

variable {E : Type*} [NormedAddCommGroup E]

/-- A supremum over a sphere, taken over the unit sphere. -/
theorem iSup_sphere_eq [NormedSpace ℝ E] (p : E) {t : ℝ} (ht : 0 < t) (g : E → ℝ≥0∞) :
    ⨆ q ∈ sphere p t, g q = ⨆ u ∈ sphere (0 : E) 1, g (p + t • u) := by
  refine le_antisymm (iSup₂_le fun q hq => ?_) (iSup₂_le fun u hu => ?_)
  · refine le_iSup₂_of_le (t⁻¹ • (q - p)) ?_ (by rw [smul_inv_smul₀ ht.ne', add_sub_cancel])
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
      ← dist_eq_norm, mem_sphere.1 hq, inv_mul_cancel₀ ht.ne']
  · refine le_iSup₂ (f := fun q (_ : q ∈ sphere p t) => g q) (p + t • u) ?_
    rw [mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      mem_sphere_zero_iff_norm.1 hu, mul_one]

/-- An infimum over a sphere, taken over the unit sphere. -/
theorem iInf_sphere_eq [NormedSpace ℝ E] (p : E) {t : ℝ} (ht : 0 < t) (g : E → ℝ≥0∞) :
    ⨅ q ∈ sphere p t, g q = ⨅ u ∈ sphere (0 : E) 1, g (p + t • u) := by
  refine le_antisymm (le_iInf₂ fun u hu => ?_) (le_iInf₂ fun q hq => ?_)
  · refine iInf₂_le (f := fun q (_ : q ∈ sphere p t) => g q) (p + t • u) ?_
    rw [mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      mem_sphere_zero_iff_norm.1 hu, mul_one]
  · refine iInf₂_le_of_le (t⁻¹ • (q - p)) ?_ (by rw [smul_inv_smul₀ ht.ne', add_sub_cancel])
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
      ← dist_eq_norm, mem_sphere.1 hq, inv_mul_cancel₀ ht.ne']

section Normed

variable [NormedSpace ℝ E]

/-- The greatest stretch of a linear isomorphism on the unit sphere is its norm. -/
theorem iSup_enorm_sphere (f : E ≃L[ℝ] E) :
    ⨆ u ∈ sphere (0 : E) 1, ‖f u‖ₑ = ‖(f : E →L[ℝ] E)‖ₑ := by
  refine le_antisymm (iSup₂_le fun u hu => ?_) ?_
  · refine ((f : E →L[ℝ] E).le_opENorm u).trans ?_
    rw [← ofReal_norm u, mem_sphere_zero_iff_norm.1 hu, ENNReal.ofReal_one, mul_one]
  · refine ContinuousLinearMap.opENorm_le_bound _ fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)
    refine le_trans ?_ (mul_le_mul_left (le_iSup₂ (f := fun u (_ : u ∈ sphere (0 : E) 1) => ‖f u‖ₑ)
      _ hu) ‖x‖ₑ)
    rw [map_smul, enorm_smul, enorm_inv (norm_ne_zero_iff.2 hx), enorm_norm, mul_comm ‖x‖ₑ⁻¹,
      mul_assoc, ENNReal.inv_mul_cancel (enorm_ne_zero.2 hx) enorm_ne_top, mul_one]
    rfl

/-- The least stretch of a linear isomorphism on the unit sphere is the inverse of the norm of
its inverse. -/
theorem iInf_enorm_sphere (f : E ≃L[ℝ] E) :
    ⨅ u ∈ sphere (0 : E) 1, ‖f u‖ₑ = ‖(f.symm : E →L[ℝ] E)‖ₑ⁻¹ := by
  refine le_antisymm ?_ (le_iInf₂ fun u hu => ?_)
  · rw [ENNReal.le_inv_iff_le_inv]
    refine ContinuousLinearMap.opENorm_le_bound _ fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    set y := f.symm x with hy
    have hy0 : y ≠ 0 := by simpa [hy] using hx
    have hu : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy0)
    refine le_trans ?_ (mul_le_mul_left (ENNReal.inv_le_inv.2
      (iInf₂_le (f := fun u (_ : u ∈ sphere (0 : E) 1) => ‖f u‖ₑ) _ hu)) ‖x‖ₑ)
    rw [map_smul, show f y = x from f.apply_symm_apply x, enorm_smul,
      enorm_inv (norm_ne_zero_iff.2 hy0), enorm_norm, ENNReal.mul_inv (Or.inr enorm_ne_top)
        (Or.inr (enorm_ne_zero.2 hx)), inv_inv, mul_assoc,
      ENNReal.inv_mul_cancel (enorm_ne_zero.2 hx) enorm_ne_top, mul_one]
    rfl
  · have h := (f.symm : E →L[ℝ] E).le_opENorm (f u)
    rw [ContinuousLinearEquiv.coe_coe, f.symm_apply_apply, ← ofReal_norm u,
      mem_sphere_zero_iff_norm.1 hu, ENNReal.ofReal_one] at h
    exact (ENNReal.inv_le_iff_le_mul (fun h0 => absurd h0 enorm_ne_top)
      fun h0 => absurd h0 enorm_ne_top).2 h

/-- **The linear dilatation of a linear isomorphism**: the ratio of the greatest and the least
stretch. -/
theorem linearDilatation_continuousLinearEquiv (f : E ≃L[ℝ] E) (p : E) :
    linearDilatation f.toHomeomorph p =
      ‖(f : E →L[ℝ] E)‖ₑ * ‖(f.symm : E →L[ℝ] E)‖ₑ := by
  refine (Tendsto.congr' ?_ tendsto_const_nhds).limsup_eq
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h : ∀ u, edist (f.toHomeomorph p) (f.toHomeomorph (p + t • u)) =
      ENNReal.ofReal t * ‖f u‖ₑ := fun u => by
    change edist (f p) (f (p + t • u)) = _
    rw [edist_comm, edist_eq_enorm_sub, map_add, map_smul, add_sub_cancel_left, enorm_smul,
      Real.enorm_of_nonneg ht.le]
  rw [iSup_sphere_eq p ht, iInf_sphere_eq p ht]
  simp only [h, ← ENNReal.mul_iSup,
    ← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
    iSup_enorm_sphere, iInf_enorm_sphere]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top,
    div_eq_mul_inv, inv_inv]

end Normed

variable [InnerProductSpace ℝ E]

/-- In a real inner product space two points of a sphere about `z` at the distance of twice the
radius are opposite. -/
theorem eq_opposite_of_dist_eq {z x y : E} {r : ℝ} (hx : x ∈ sphere z r)
    (hy : y ∈ sphere z r) (h : dist x y = 2 * r) : y = z - (x - z) := by
  rw [mem_sphere, dist_eq_norm] at hx hy
  rw [dist_eq_norm] at h
  have hp := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [sub_sub_sub_cancel_right, h, hx, hy] at hp
  have h0 : ‖x - z + (y - z)‖ = 0 := by nlinarith [norm_nonneg (x - z + (y - z))]
  rw [norm_eq_zero, add_eq_zero_iff_neg_eq] at h0
  rw [sub_eq_add_neg, h0, add_sub_cancel]

/-- The pairs realising the diameter of a sphere are the opposite points, so the diametral
distortion compares the distances between the images of `z + r • u` and `z - r • u` over the unit
vectors `u`. -/
theorem diametralDistortion_eq_iSup_div_iInf [Nontrivial E] (f : E ≃ₜ E) (z : E) {r : ℝ}
    (hr : 0 < r) :
    f.diametralDistortion z r =
      (⨆ u ∈ sphere (0 : E) 1, edist (f (z + r • u)) (f (z - r • u))) /
        ⨅ u ∈ sphere (0 : E) 1, edist (f (z + r • u)) (f (z - r • u)) := by
  have hdiam : diam (sphere z r) = 2 * r := diam_sphere_eq z hr.le
  have hy : ∀ x ∈ sphere z r, z - (x - z) ∈ sphere z r ∧
      dist x (z - (x - z)) = diam (sphere z r) := fun x hx => by
    refine ⟨by rw [mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, ← dist_eq_norm,
      mem_sphere.1 hx], ?_⟩
    rw [hdiam, dist_eq_norm, show x - (z - (x - z)) = (2 : ℝ) • (x - z) by
      rw [two_smul]; abel, norm_smul, ← dist_eq_norm, mem_sphere.1 hx, Real.norm_two]
  have hsup : (⨆ (x ∈ sphere z r) (y ∈ sphere z r) (_ : dist x y = diam (sphere z r)),
      edist (f x) (f y)) = ⨆ x ∈ sphere z r, edist (f x) (f (z - (x - z))) := by
    refine le_antisymm (iSup₂_le fun x hx => iSup₂_le fun y hy => iSup_le fun h => ?_)
      (iSup₂_le fun x hx => ?_)
    · rw [eq_opposite_of_dist_eq hx hy (h.trans hdiam)]
      exact le_iSup₂ (f := fun x (_ : x ∈ sphere z r) => edist (f x) (f (z - (x - z)))) x hx
    · exact le_iSup₂_of_le x hx (le_iSup₂_of_le _ (hy x hx).1
        (le_iSup_of_le (hy x hx).2 le_rfl))
  have hinf : (⨅ (x ∈ sphere z r) (y ∈ sphere z r) (_ : dist x y = diam (sphere z r)),
      edist (f x) (f y)) = ⨅ x ∈ sphere z r, edist (f x) (f (z - (x - z))) := by
    refine le_antisymm (le_iInf₂ fun x hx => ?_)
      (le_iInf₂ fun x hx => le_iInf₂ fun y hy => le_iInf fun h => ?_)
    · exact iInf₂_le_of_le x hx (iInf₂_le_of_le _ (hy x hx).1
        (iInf_le_of_le (hy x hx).2 le_rfl))
    · rw [eq_opposite_of_dist_eq hx hy (h.trans hdiam)]
      exact iInf₂_le (f := fun x (_ : x ∈ sphere z r) => edist (f x) (f (z - (x - z)))) x hx
  unfold Homeomorph.diametralDistortion
  rw [hsup, hinf, iSup_sphere_eq z hr, iInf_sphere_eq z hr]
  simp only [add_sub_cancel_left]

/-- The diametral distortion of a linear isomorphism on every sphere is the ratio of the greatest
and the least stretch. -/
theorem diametralDistortion_continuousLinearEquiv [Nontrivial E] (f : E ≃L[ℝ] E)
    (z : E) {r : ℝ} (hr : 0 < r) :
    f.toHomeomorph.diametralDistortion z r =
      ‖(f : E →L[ℝ] E)‖ₑ * ‖(f.symm : E →L[ℝ] E)‖ₑ := by
  have hval : ∀ u, edist (f.toHomeomorph (z + r • u)) (f.toHomeomorph (z - r • u)) =
      ENNReal.ofReal (2 * r) * ‖f u‖ₑ := fun u => by
    change edist (f (z + r • u)) (f (z - r • u)) = _
    rw [edist_eq_enorm_sub, ← map_sub, show z + r • u - (z - r • u) = (2 * r) • u by
      rw [mul_smul, two_smul]; abel, map_smul, enorm_smul, Real.enorm_of_nonneg (by positivity)]
  rw [diametralDistortion_eq_iSup_div_iInf _ z hr]
  simp only [hval, ← ENNReal.mul_iSup, iSup_enorm_sphere, iInf_enorm_sphere,
    ← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (mul_pos two_pos hr)).ne' ENNReal.ofReal_ne_top]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 (mul_pos two_pos hr)).ne'
    ENNReal.ofReal_ne_top, div_eq_mul_inv, inv_inv]

/-- **For linear isomorphisms the two ratios agree**: displacements from the image of the centre
and distances between the images of opposite points. -/
theorem linearDilatation_eq_limsup_diametralDistortion [Nontrivial E] (f : E ≃L[ℝ] E)
    (p : E) : linearDilatation f.toHomeomorph p =
      limsup (fun r => f.toHomeomorph.diametralDistortion p r) (𝓝[>] 0) := by
  rw [linearDilatation_continuousLinearEquiv]
  refine ((Tendsto.congr' ?_ tendsto_const_nhds).limsup_eq).symm
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (diametralDistortion_continuousLinearEquiv f p hr).symm

end RefAgreement.Mostow
