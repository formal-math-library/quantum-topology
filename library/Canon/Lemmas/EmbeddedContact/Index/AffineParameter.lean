/-
Intersection numbers of discs in other coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy
import Canon.Lemmas.Manifold.SignedZeros.Homeomorph

/-!
# Intersection numbers in other coordinates

An affine change of the coordinate of a disc multiplies intersection numbers by the sign of its
determinant.

## Main results

* `EmbeddedContact.HasIntersectionNumber.comp_affine`: the number in other coordinates.
* `EmbeddedContact.HasIntersectionNumber.of_add_mul`: the number over a small disc.
-/

open Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M D : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  [TopologicalSpace D] [ChartedSpace ℂ D] {f : ℂ → ℝ × M} {g : D → ℝ × M} {n : ℤ}

/-- **Intersection numbers in other coordinates.** -/
theorem HasIntersectionNumber.comp_affine {Ω : Set (D × ℂ)} (h : HasIntersectionNumber α Ω g f n)
    (A : ℂ ≃L[ℝ] ℂ) (b : ℂ) :
    HasIntersectionNumber α ((fun r : D × ℂ => (r.1, A r.2 + b)) ⁻¹' Ω) g (fun w => f (A w + b))
      (SignType.sign (A : ℂ →L[ℝ] ℂ).det * n) := by
  intro Δ hΔ
  have h1 := (h Δ hΔ).comp_homeomorph (κ' := pairChart)
    ((Homeomorph.refl D).prodCongr (A.toHomeomorph.trans (Homeomorph.addRight b)))
    ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr A) (0, b)
    (fun r p => Prod.ext (by simp [pairChart]) rfl) fun r => Prod.ext (by simp [pairChart]) rfl
  have h2 : (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr A : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) :
      ℂ × ℂ →L[ℝ] ℂ × ℂ).det = (A : ℂ →L[ℝ] ℂ).det := by
    refine (LinearMap.det_prodMap LinearMap.id (A : ℂ →ₗ[ℝ] ℂ)).trans ?_
    rw [LinearMap.det_id, one_mul]
    rfl
  rw [h2] at h1
  exact h1

/-- The intersection number over a small disc. -/
theorem HasIntersectionNumber.of_add_mul {U : Set D} {b : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : HasIntersectionNumber α (U ×ˢ ball 0 1) g (fun z => f (b + ρ * z)) n) :
    HasIntersectionNumber α (U ×ˢ ball b ρ) g f n := by
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.smulOfNeZero ℝ ℂ ρ⁻¹ (inv_ne_zero hρ.ne')).toContinuousLinearEquiv
  have h1 := h.comp_affine A (-(b / ρ))
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hA (w : ℂ) : A w + -(b / ρ) = (w - b) / ρ := by
    rw [show A w = ρ⁻¹ • w from rfl, Complex.real_smul, Complex.ofReal_inv]
    ring
  have hd : (SignType.sign (A : ℂ →L[ℝ] ℂ).det : ℤ) = 1 := by
    have h2 : (A : ℂ →L[ℝ] ℂ).det = ρ⁻¹ ^ Module.finrank ℝ ℂ := by
      refine (LinearMap.det_smul ρ⁻¹ (LinearMap.id : ℂ →ₗ[ℝ] ℂ)).trans ?_
      rw [LinearMap.det_id, mul_one]
    rw [h2, sign_pos (by positivity), SignType.coe_one]
  have hU : (fun r : D × ℂ => (r.1, A r.2 + -(b / ρ))) ⁻¹' U ×ˢ ball 0 1 = U ×ˢ ball b ρ := by
    ext r
    simp only [hA, mem_preimage, mem_prod, mem_ball, Complex.dist_eq, sub_zero, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
  rw [hd, one_mul, hU] at h1
  simpa only [hA, mul_div_cancel₀ _ hρ', add_sub_cancel] using h1

end EmbeddedContact
