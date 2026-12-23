/-
The Pontryagin integrand of an affine combination of two flat connections.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Algebra

/-!
# The Pontryagin integrand between two frames

Two frames `t` and `t'` on an open set of a vector space have the flat connections `t⁻¹ dt` and
`t'⁻¹ dt'`.  For a function `k` the connection `(1 - k) t⁻¹ dt + k t'⁻¹ dt'` has the Pontryagin
integrand `8 (k² - k) dk ∧ tr (a ∧ a ∧ a)`, with `a = g⁻¹ dg` for the change of frame `g = t' t⁻¹`.

## Main results

* `BordismB.pontryaginDensity_two_frames`: the integrand.
* `BordismB.pontryaginDensity_one_frame`: it vanishes for the connection of one frame.
* `BordismB.pontryaginDensity_gauge_unit`: a gauge transformation does not change it.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- The Pontryagin density is unchanged by a gauge transformation. -/
theorem pontryaginDensity_gauge_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {U : Set V} {z : V} {T : R →L[ℝ] ℝ}
    (hT : ∀ x y, T (x * y) = T (y * x)) (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (hz' : z ∈ closure (interior U)) {S : V → R} {A C : V → V →L[ℝ] R}
    (hS : ContDiffWithinAt ℝ 2 S U z) (hSu : IsUnit (S z)) (hA : DifferentiableWithinAt ℝ A U z)
    (hC : DifferentiableWithinAt ℝ C U z)
    (heq : ∀ᶠ y in 𝓝[U] z, ∀ w, fderivWithin ℝ S U y w + A y w * S y = S y * C y w)
    (b : Fin 4 → V) : pontryaginDensity T A U b z = pontryaginDensity T C U b z := by
  obtain ⟨s, hs⟩ := hSu
  have h : ∀ u v, localCurvature A U z u v = s * localCurvature C U z u v * ↑s⁻¹ := fun u v => by
    rw [Units.eq_mul_inv_iff_mul_eq, hs]
    exact localCurvature_gauge hU hz hz' hS hA hC heq u v
  refine congrArg altSum (funext fun σ => ?_)
  have h2 : ∀ x y : R, T (s * x * ↑s⁻¹ * (s * y * ↑s⁻¹)) = T (x * y) := fun x y => by
    have e : s * x * ↑s⁻¹ * (s * y * ↑s⁻¹) = s * (x * y * ↑s⁻¹) := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [e, hT, Units.inv_mul_cancel_right]
  rw [h, h, h2]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The flat one-form `t⁻¹ dt` of a frame. -/
def frameForm (t : V → R) (U : Set V) (y : V) : V →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R (Ring.inverse (t y))).comp (fderivWithin ℝ t U y)

/-- The value of the flat one-form. -/
theorem frameForm_apply (t : V → R) (U : Set V) (y w : V) :
    frameForm t U y w = Ring.inverse (t y) * fderivWithin ℝ t U y w := rfl

variable [CompleteSpace R] {U : Set V} {z : V} {t t' : V → R}

/-- The derivative of the inverse of a frame. -/
theorem fderivWithin_ringInverse (hz : UniqueDiffWithinAt ℝ U z)
    (ht : DifferentiableWithinAt ℝ t U z) (hu : IsUnit (t z)) (w : V) :
    fderivWithin ℝ (fun y => Ring.inverse (t y)) U z w =
      -(Ring.inverse (t z) * fderivWithin ℝ t U z w * Ring.inverse (t z)) := by
  obtain ⟨u, hu⟩ := hu
  have h := (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u :
    HasFDerivAt Ring.inverse _ (t z)).comp_hasFDerivWithinAt z ht.hasFDerivWithinAt
  rw [show (fun y => Ring.inverse (t y)) = Ring.inverse ∘ t from rfl, h.fderivWithin hz, ← hu,
    Ring.inverse_unit]
  simp

/-- The inverse of a frame is smooth. -/
theorem contDiffWithinAt_ringInverse {n : WithTop ℕ∞} (ht : ContDiffWithinAt ℝ n t U z)
    (hu : IsUnit (t z)) : ContDiffWithinAt ℝ n (fun y => Ring.inverse (t y)) U z := by
  obtain ⟨u, hu⟩ := hu
  exact (hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ n Ring.inverse (t z)).comp_contDiffWithinAt
    z ht

/-- The flat one-form of a frame is differentiable. -/
theorem differentiableWithinAt_frameForm (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (ht : ContDiffWithinAt ℝ 2 t U z) (hu : IsUnit (t z)) :
    DifferentiableWithinAt ℝ (frameForm t U) U z := by
  have h1 := (contDiffWithinAt_ringInverse ht hu).differentiableWithinAt (by simp)
  exact ((ContinuousLinearMap.mul ℝ R).differentiableAt.comp_differentiableWithinAt _ h1).clm_comp
    ((ht.fderivWithin_right hU (m := 1) (by norm_num) hz).differentiableWithinAt one_ne_zero)

/-- Near a point where a frame is invertible it is differentiable and invertible. -/
theorem eventually_frame (hz : z ∈ U) (ht : ContDiffWithinAt ℝ 2 t U z) (hu : IsUnit (t z)) :
    ∀ᶠ y in 𝓝[U] z, DifferentiableWithinAt ℝ t U y ∧ IsUnit (t y) := by
  have h := ht.eventually (by simp)
  rw [insert_eq_of_mem hz] at h
  exact (h.mono fun y hy => hy.differentiableWithinAt (by simp)).and
    (ht.continuousWithinAt.eventually (Units.isOpen.mem_nhds hu))

/-- The gauge transformation to a frame kills its flat connection. -/
theorem fderivWithin_inverse_add (hz : UniqueDiffWithinAt ℝ U z)
    (ht : DifferentiableWithinAt ℝ t U z) (hu : IsUnit (t z)) (w : V) :
    fderivWithin ℝ (fun y => Ring.inverse (t y)) U z w +
      frameForm t U z w * Ring.inverse (t z) = 0 := by
  rw [fderivWithin_ringInverse hz ht hu, frameForm_apply, neg_add_cancel]

/-- The flat one-form of the change of frame. -/
theorem inverse_mul_frameForm_change (hz : UniqueDiffWithinAt ℝ U z)
    (ht : DifferentiableWithinAt ℝ t U z) (hu : IsUnit (t z))
    (ht' : DifferentiableWithinAt ℝ t' U z) (hu' : IsUnit (t' z)) (w : V) :
    Ring.inverse (t z) * frameForm (fun y => t' y * Ring.inverse (t y)) U z w =
      (frameForm t' U z w - frameForm t U z w) * Ring.inverse (t z) := by
  have hS : DifferentiableWithinAt ℝ (fun y => Ring.inverse (t y)) U z := by
    obtain ⟨u, hu⟩ := hu
    exact (hu ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt :
      DifferentiableAt ℝ Ring.inverse (t z)).comp_differentiableWithinAt z ht
  have h := DFunLike.congr_fun (fderivWithin_mul' hz ht' hS) w
  simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op] at h
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hu'
  rw [frameForm_apply, frameForm_apply, frameForm_apply]
  refine (congrArg (fun x => Ring.inverse (t z) * (Ring.inverse (t' z * Ring.inverse (t z)) * x))
    h).trans ?_
  rw [fderivWithin_ringInverse hz ht ⟨a, ha⟩, ← ha, ← hb, Ring.inverse_unit, Ring.inverse_unit,
    ← Units.val_mul, Ring.inverse_unit, mul_inv_rev, inv_inv, Units.val_mul]
  simp only [mul_add, sub_mul, mul_neg, mul_assoc, Units.inv_mul_cancel_left]
  abel

/-- **The Pontryagin integrand vanishes for the connection of one frame.** -/
theorem pontryaginDensity_one_frame (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (hz' : z ∈ closure (interior U)) (ht : ContDiffWithinAt ℝ 2 t U z) (hu : IsUnit (t z))
    {A : V → V →L[ℝ] R} (hA : DifferentiableWithinAt ℝ A U z)
    (heq : ∀ᶠ y in 𝓝[U] z, ∀ w, A y w = frameForm t U y w) {T : R →L[ℝ] ℝ}
    (hT : ∀ x y, T (x * y) = T (y * x)) (b : Fin 4 → V) : pontryaginDensity T A U b z = 0 := by
  have hzero : pontryaginDensity T (fun _ => (0 : V →L[ℝ] R)) U b z = 0 := by
    simp [pontryaginDensity, localCurvature, altSum]
  refine (pontryaginDensity_gauge_unit hT hU hz hz' (contDiffWithinAt_ringInverse ht hu)
    hu.ringInverse hA (differentiableWithinAt_const (0 : V →L[ℝ] R)) ?_ b).trans hzero
  filter_upwards [heq, eventually_frame hz ht hu, self_mem_nhdsWithin] with y hy hty hyU w
  rw [hy w, fderivWithin_inverse_add (hU y hyU) hty.1 hty.2, zero_apply, mul_zero]

/-- **The Pontryagin integrand between two frames.** -/
theorem pontryaginDensity_two_frames (hU : UniqueDiffOn ℝ U) (hz : z ∈ U)
    (hz' : z ∈ closure (interior U)) (ht : ContDiffWithinAt ℝ 2 t U z) (hu : IsUnit (t z))
    (ht' : ContDiffWithinAt ℝ 2 t' U z) (hu' : IsUnit (t' z)) {k : V → ℝ}
    (hk : DifferentiableWithinAt ℝ k U z) {A : V → V →L[ℝ] R} (hA : DifferentiableWithinAt ℝ A U z)
    (heq : ∀ᶠ y in 𝓝[U] z, ∀ w,
      A y w = (1 - k y) • frameForm t U y w + k y • frameForm t' U y w) {T : R →L[ℝ] ℝ}
    (hT : ∀ x y, T (x * y) = T (y * x)) (b : Fin 4 → V) :
    pontryaginDensity T A U b z =
      8 * (k z ^ 2 - k z) * altSum fun σ => fderivWithin ℝ k U z (b (σ 0)) *
        T (frameForm (fun y => t' y * Ring.inverse (t y)) U z (b (σ 1)) *
          frameForm (fun y => t' y * Ring.inverse (t y)) U z (b (σ 2)) *
          frameForm (fun y => t' y * Ring.inverse (t y)) U z (b (σ 3))) := by
  set g : V → R := fun y => t' y * Ring.inverse (t y) with hg
  have hgs : ContDiffWithinAt ℝ 2 g U z := ht'.mul (contDiffWithinAt_ringInverse ht hu)
  have hgu : IsUnit (g z) := hu'.mul hu.ringInverse
  have ha := differentiableWithinAt_frameForm hU hz hgs hgu
  have hflat := localCurvature_maurerCartan hU hz hz' hgs hgu ha
    ((eventually_frame hz hgs hgu).mono fun y hy w => Ring.mul_inverse_cancel_left _ _ hy.2)
  refine (pontryaginDensity_gauge_unit hT hU hz hz' (contDiffWithinAt_ringInverse ht hu)
    hu.ringInverse hA (hk.fun_smul ha) ?_ b).trans
      (pontryaginDensity_smul_flat (hU z hz) hk ha hflat T hT b)
  filter_upwards [heq, eventually_frame hz ht hu, eventually_frame hz ht' hu',
    self_mem_nhdsWithin] with y hy hty hty' hyU w
  have h1 := fderivWithin_inverse_add (hU y hyU) hty.1 hty.2 w
  have h2 := inverse_mul_frameForm_change (hU y hyU) hty.1 hty.2 hty'.1 hty'.2 w
  rw [hy w, smul_apply, mul_smul_comm, h2, eq_neg_of_add_eq_zero_left h1]
  simp only [sub_smul, one_smul, add_mul, sub_mul, smul_mul_assoc, smul_sub]
  abel

end BordismB

end
