/-
Smooth isometries between open sets of Euclidean space are affine.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Rigidity of Euclidean isometries

* `fderiv_fderiv_eq_zero_of_inner_eq`: a smooth map of a finite-dimensional inner product space
  whose derivative preserves the inner product has second derivative zero.
* `AffineIsometryEquiv.eq_of_eventuallyEq`, `AffineIsometryEquiv.hasFDerivAt`: affine isometries
  are determined by a germ, and their derivative is the linear part.
* `exists_affineIsometryEquiv_eqOn`: on a connected open set such a map is the restriction of an
  affine isometry.
-/

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two affine isometries that agree near a point are equal. -/
theorem AffineIsometryEquiv.eq_of_eventuallyEq {A B : E ≃ᵃⁱ[ℝ] E} {z : E}
    (h : (A : E → E) =ᶠ[𝓝 z] B) : A = B := by
  refine AffineIsometryEquiv.ext fun x => ?_
  have hc : Tendsto (fun t : ℝ => AffineMap.lineMap z x t) (𝓝 0) (𝓝 z) :=
    AffineMap.lineMap_continuous.tendsto' 0 z (AffineMap.lineMap_apply_zero z x)
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually h).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0}ᶜ : Set ℝ)) |>.exists
  have hl : ∀ C : E ≃ᵃⁱ[ℝ] E, C (AffineMap.lineMap z x t) = AffineMap.lineMap (C z) (C x) t :=
    fun C => C.toAffineEquiv.toAffineMap.apply_lineMap z x t
  rw [hl, hl, h.self_of_nhds, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    add_left_cancel_iff] at ht
  exact smul_right_injective E (by simpa using ht0) ht

/-- An affine isometry is a linear isometry followed by a translation. -/
theorem AffineIsometryEquiv.coe_eq_linear_add (A : E ≃ᵃⁱ[ℝ] E) :
    (A : E → E) = fun x => A.linearIsometryEquiv x + A 0 := by
  funext x
  simpa using A.map_vadd (0 : E) x

/-- An affine isometry is smooth. -/
theorem AffineIsometryEquiv.contDiff (A : E ≃ᵃⁱ[ℝ] E) {k : WithTop ℕ∞} : ContDiff ℝ k (A : E → E) := by
  rw [A.coe_eq_linear_add]
  exact A.linearIsometryEquiv.contDiff.add contDiff_const

/-- The derivative of an affine isometry is its linear part. -/
theorem AffineIsometryEquiv.hasFDerivAt (A : E ≃ᵃⁱ[ℝ] E) (x : E) :
    HasFDerivAt (A : E → E) A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap x := by
  rw [A.coe_eq_linear_add]
  exact A.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.add_const _

variable [FiniteDimensional ℝ E] {h : E → E} {U : Set E}

/-- A smooth map whose derivative preserves the inner product on an open set has second
derivative zero there. -/
theorem fderiv_fderiv_eq_zero_of_inner_eq (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ h U)
    (hi : ∀ y ∈ U, ∀ u v, ⟪fderiv ℝ h y u, fderiv ℝ h y v⟫ = ⟪u, v⟫) {y : E} (hy : y ∈ U) :
    fderiv ℝ (fderiv ℝ h) y = 0 := by
  have hy' : ContDiffAt ℝ ∞ h y := hs.contDiffAt (hU.mem_nhds hy)
  have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) y) y :=
    ((hy'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ (fderiv ℝ h) y
  have hsym : ∀ u v, D u v = D v u :=
    (hy'.of_le (WithTop.coe_le_coe.2 le_top) : ContDiffAt ℝ 2 h y).isSymmSndFDerivAt (by simp)
  have hk : ∀ u v w, ⟪D u v, fderiv ℝ h y w⟫ + ⟪fderiv ℝ h y v, D u w⟫ = 0 := fun u v w => by
    have e := (((hd.clm_apply (hasFDerivAt_const v y)).inner ℝ
      (hd.clm_apply (hasFDerivAt_const w y))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hy) fun p hp => (hi p hp v w).symm)).unique
      (hasFDerivAt_const ⟪v, w⟫ y)
    have := congrArg (fun L : E →L[ℝ] ℝ => L u) e
    simpa [fderivInnerCLM_apply, add_comm] using this
  have hK : ∀ u v w, ⟪fderiv ℝ h y w, D u v⟫ = 0 := fun u v w => by
    have e1 := hk u v w
    have e2 := hk v w u
    have e3 := hk w u v
    rw [real_inner_comm (fderiv ℝ h y w) (D u v)] at e1
    rw [real_inner_comm (fderiv ℝ h y u) (D v w), hsym v w, hsym v u] at e2
    rw [real_inner_comm (fderiv ℝ h y v) (D w u), hsym w u] at e3
    linarith
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  let L : E →ₗᵢ[ℝ] E := (fderiv ℝ h y : E →ₗ[ℝ] E).isometryOfInner (hi y hy)
  obtain ⟨w, hw⟩ := (L.toLinearIsometryEquiv rfl).surjective (D u v)
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  calc ⟪D u v, D u v⟫ = ⟪fderiv ℝ h y w, D u v⟫ := congrArg (fun x => ⟪x, D u v⟫) hw.symm
    _ = 0 := hK u v w

/-- **Rigidity.** On a connected open set a smooth map whose derivative preserves the inner
product is an affine isometry. -/
theorem exists_affineIsometryEquiv_eqOn (hU : IsOpen U) (hUc : IsPreconnected U) {z : E}
    (hz : z ∈ U) (hs : ContDiffOn ℝ ∞ h U)
    (hi : ∀ y ∈ U, ∀ u v, ⟪fderiv ℝ h y u, fderiv ℝ h y v⟫ = ⟪u, v⟫) :
    ∃ A : E ≃ᵃⁱ[ℝ] E, EqOn h A U := by
  have hL : ∀ y ∈ U, fderiv ℝ h y = fderiv ℝ h z := fun y hy =>
    hU.is_const_of_fderiv_eq_zero hUc
      (((hs.fderiv_of_isOpen hU (m := ∞) (by simp)).differentiableOn (by simp)))
      (fun p hp => fderiv_fderiv_eq_zero_of_inner_eq hU hs hi hp) hy hz
  let L : E →ₗᵢ[ℝ] E := (fderiv ℝ h z : E →ₗ[ℝ] E).isometryOfInner (hi z hz)
  let O : E ≃ₗᵢ[ℝ] E := L.toLinearIsometryEquiv rfl
  refine ⟨AffineIsometryEquiv.mk' (fun x => O (x - z) + h z) O z fun p => by simp,
    fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := hU.exists_eq_add_of_fderiv_eq hUc (hs.differentiableOn (by simp))
    (fderiv ℝ h z).differentiableOn fun p hp => by rw [hL p hp, (fderiv ℝ h z).fderiv]
  have e : O (y - z) = fderiv ℝ h z y - fderiv ℝ h z z := map_sub (fderiv ℝ h z) y z
  rw [AffineIsometryEquiv.coe_mk', ha hy, ha hz]
  simp only [e]
  abel
