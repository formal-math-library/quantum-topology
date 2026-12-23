/-
Product charts of the slab with prescribed feet, towards Habiro's Theorem 5.12 on pure braid
commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.Picture
import Canon.Lemmas.Manifold.MovePoints

/-!
# Product charts with prescribed feet

The ends of the straight tangle can be carried to any distinct points of the plane by a product
chart, whose heights may be taken increasing or decreasing.

## Main results

* `Clasper.RootedSlab.exists_productChart`
* `Clasper.RootedSlab.exists_productChart_affine`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- A diffeomorphism of the plane which is the identity outside a bounded set has positive
Jacobian. -/
private theorem det_fderiv_pos_of_eq_id (φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {R : ℝ}
    (hφ : ∀ z, R ≤ ‖z‖ → φ z = z) (z : ℂ) : 0 < (fderiv ℝ φ z).det := by
  have hd : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hc : Continuous fun w => (fderiv ℝ φ w).det :=
    ContinuousLinearMap.continuous_det.comp (hd.continuous_fderiv (by simp))
  have hne : ∀ w, (fderiv ℝ φ w).det ≠ 0 := fun w h0 => by
    have h1 := fderiv_comp w (φ.symm.contMDiff.contDiff.differentiable (by simp) (φ w))
      (hd.differentiable (by simp) w)
    rw [show (φ.symm ∘ φ) = id from funext φ.symm_apply_apply, fderiv_id] at h1
    have h2 := congrArg ContinuousLinearMap.det h1
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id, LinearMap.det_comp,
      show LinearMap.det (fderiv ℝ φ w : ℂ →ₗ[ℝ] ℂ) = 0 from h0, mul_zero] at h2
    exact one_ne_zero h2
  set w : ℂ := ((|R| + 1 : ℝ) : ℂ)
  have hw : (fderiv ℝ φ w).det = 1 := by
    have hev : (φ : ℂ → ℂ) =ᶠ[nhds w] id := by
      refine Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (show R < ‖w‖ from ?_)) fun u hu => hφ u (le_of_lt hu)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self R]
    rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.det, ContinuousLinearMap.coe_id,
      LinearMap.det_id]
  by_contra hz
  obtain ⟨u, hu⟩ := intermediate_value_univ z w hc (show (0 : ℝ) ∈ Icc (fderiv ℝ φ z).det
    (fderiv ℝ φ w).det from ⟨not_lt.1 hz, hw ▸ zero_le_one⟩)
  exact hne u hu

/-- **Product charts with prescribed feet.**  For distinct points `p i` and a diffeomorphism of
the heights which covers the column there is a product chart with these heights which carries
the ends of the straight tangle to the points `p i`. -/
theorem exists_productChart (η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
    (hη : ∀ r, |r| ≤ 95 / 100 → ∃ z ∈ Ioo (0 : ℝ) 1, η z = r) {n : ℕ} {p : Fin n → ℂ}
    (hp : Injective p) :
    ∃ Θ : ProductChart, Θ.height = η ∧
      ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i := by
  have hfeet : Injective fun i : Fin n => (⟨(i : ℝ) + 1, 0⟩ : ℂ) := fun i j e => by
    simpa [Fin.val_inj] using congrArg Complex.re e
  have hd : ContDiff ℝ ∞ η := η.contMDiff.contDiff
  have hne : ∀ z, deriv η z ≠ 0 := fun z h0 => by
    have h := (η.symm.contMDiff.contDiff.differentiable (by simp) (η z)).hasDerivAt.comp z
      (hd.differentiable (by simp) z).hasDerivAt
    rw [show (η.symm ∘ η) = id from funext η.symm_apply_apply, h0, mul_zero] at h
    exact one_ne_zero ((hasDerivAt_id z).unique h)
  have hsign : (∀ z, 0 < deriv η z) ∨ ∀ z, deriv η z < 0 := by
    rcases (hne 0).lt_or_gt with h | h
    · refine Or.inr fun z => (hne z).lt_or_gt.resolve_right fun hz => ?_
      obtain ⟨u, hu⟩ := intermediate_value_univ 0 z (hd.continuous_deriv (by simp))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, hz.le⟩)
      exact hne u hu
    · refine Or.inl fun z => (hne z).lt_or_gt.resolve_left fun hz => ?_
      obtain ⟨u, hu⟩ := intermediate_value_univ z 0 (hd.continuous_deriv (by simp))
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hz.le, h.le⟩)
      exact hne u hu
  -- a positive diffeomorphism of the plane carrying the feet to given points
  have hmove : ∀ q : Fin n → ℂ, Injective q → ∃ φ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ i : Fin n, φ ⟨(i : ℝ) + 1, 0⟩ = q i) ∧ ∀ z, 0 < (fderiv ℝ φ z).det := by
    intro q hq
    obtain ⟨R, hR⟩ := ((finite_range fun i : Fin n => (⟨(i : ℝ) + 1, 0⟩ : ℂ)).union
      (finite_range q)).isBounded.subset_ball 0
    obtain ⟨φ, hφ, hout, -, -⟩ :=
      Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓘(ℝ, ℂ))
        (W := Metric.ball (0 : ℂ) R) (by rw [Complex.finrank_real_complex]; norm_num)
        Metric.isOpen_ball (convex_ball _ _).isPreconnected
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hfeet hq
        (fun i => hR (Or.inl (mem_range_self i))) (fun i => hR (Or.inr (mem_range_self i)))
    exact ⟨φ, hφ, det_fderiv_pos_of_eq_id φ fun z hz =>
      hout z fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hz)⟩
  rcases hsign with h | h
  · obtain ⟨φ, hφ, hpos⟩ := hmove p hp
    exact ⟨⟨η, φ, fun ζ z => mul_pos (h z) (hpos ζ), hη⟩, rfl, hφ⟩
  · obtain ⟨φ, hφ, hpos⟩ := hmove (fun i => starRingEnd ℂ (p i))
      ((starRingEnd ℂ).injective.comp hp)
    refine ⟨⟨η, φ.trans Complex.conjCLE.toDiffeomorph, fun ζ z => ?_, hη⟩, rfl, fun i => ?_⟩
    · refine mul_pos_of_neg_of_neg (h z) ?_
      have e : fderiv ℝ (φ.trans Complex.conjCLE.toDiffeomorph) ζ =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ φ ζ) :=
        (Complex.conjCLE.hasFDerivAt.comp ζ
          (φ.contMDiff.contDiff.differentiable (by simp) ζ).hasFDerivAt).fderiv
      rw [e, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
          Complex.det_conjAe]
      simpa using hpos ζ
    · show Complex.conjCLE (φ _) = p i
      rw [hφ i]
      simp

/-- There is a product chart with prescribed feet and the heights `z ↦ s (2 z - 1)`, for either
sign `s`. -/
theorem exists_productChart_affine (rev : Bool) {n : ℕ} {p : Fin n → ℂ} (hp : Injective p) :
    ∃ Θ : ProductChart, (∀ z, Θ.height z = if rev then 1 - 2 * z else 2 * z - 1) ∧
      ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i := by
  set s : ℝ := if rev then -1 else 1 with hs
  have hs2 : s * s = 1 := by cases rev <;> simp [s]
  let η : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun z => s * (2 * z - 1)
      invFun := fun r => (s * r + 1) / 2
      left_inv := fun z => by linear_combination ((2 * z - 1) / 2) * hs2
      right_inv := fun r => by linear_combination r * hs2
      contMDiff_toFun :=
        (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
      contMDiff_invFun :=
        (((contDiff_const.mul contDiff_id).add contDiff_const).div_const 2).contMDiff }
  obtain ⟨Θ, hΘ, hfeet⟩ := exists_productChart η (fun r hr => ⟨(s * r + 1) / 2, by
    have hr' := abs_le.1 hr
    cases rev <;> constructor <;> simp [s] <;> linarith, η.right_inv r⟩) hp
  refine ⟨Θ, fun z => ?_, hfeet⟩
  rw [hΘ]
  show s * (2 * z - 1) = _
  cases rev <;> simp [s]

end Clasper.RootedSlab

end
