import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkProduct.Widening.Pants
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The half turn of the pants

The half turn `z ↦ -z` is an orientation-preserving diffeomorphism of the planar pants, the disc
without two smaller discs.  It exchanges the two inner circles and keeps the outer one.

## Main results

* `OpenClosedPants.preserves_halfTurn`: the half turn preserves the orientation.
* `OpenClosedPants.isEquivalent_pants_swap`: as a surface with two incoming circles and one
  outgoing circle, the pants stay the same when the incoming circles change places.
-/

open Set Topology Function Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedPants

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

attribute [local instance] pantsChartedSpace

/-- The pants are symmetric about the origin. -/
theorem neg_mem_pants {z : ℂ} (hz : z ∈ Pants) : -z ∈ Pants := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨by rwa [norm_neg], ?_, ?_⟩
  · rw [show -z - 1 / 2 = -(z + 1 / 2) by ring, norm_neg]
    exact h3
  · rw [show -z + 1 / 2 = -(z - 1 / 2) by ring, norm_neg]
    exact h2

/-- The half turn `z ↦ -z` of the pants. -/
def halfTurn (x : PantsU.{0}) : PantsU.{0} := ULift.up ⟨-(x.down : ℂ), neg_mem_pants x.down.2⟩

/-- The half turn is an involution. -/
theorem halfTurn_halfTurn (x : PantsU.{0}) : halfTurn (halfTurn x) = x :=
  ULift.ext _ _ (Subtype.ext (neg_neg _))

/-- In the charts the half turn is a composite of holomorphic maps. -/
theorem halfTurn_eventuallyEq (x : PantsU.{0}) :
    (extChartAt (𝓡∂ 2) (halfTurn x) ∘ halfTurn ∘ (extChartAt (𝓡∂ 2) x).symm)
      =ᶠ[𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x x)]
      fun q => toE ((chartAtP (-(x.down : ℂ))).f (-(chartAtP x.down).g (ofE q))) := by
  set A := chartAtP (x.down : ℂ)
  have hpV : ofE (extChartAt (𝓡∂ 2) x x) ∈ A.V := by
    rw [extChartAt_pants_apply, ofE_toE]
    exact A.mem_V _ x.down.2 (mem_chartAtP x.down.2)
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | ofE q ∈ A.V} :=
    A.isOpen_V.preimage contDiff_ofE.continuous
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hpV)] with q hq hqV
  have hqI : ((𝓡∂ 2).symm q).1 = q := (𝓡∂ 2).right_inv hq
  have h0 : 0 ≤ (ofE q).im := by rw [← hqI, ofE_im]; exact ((𝓡∂ 2).symm q).2
  rw [comp_apply, comp_apply, extChartAt_pants_apply, extChartAt_coe_symm]
  change toE ((chartAtP (-(x.down : ℂ))).f (-((A.inv ((𝓡∂ 2).symm q).1).down : ℂ))) = _
  rw [hqI, A.inv_down (A.mem_pants _ hqV h0)]

/-- The half turn is smooth, and its differential in the charts is the multiplication by a
complex number. -/
theorem contMDiffAt_halfTurn (x : PantsU.{0}) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ halfTurn x ∧
      ∃ d : ℂ, ∀ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) halfTurn x v : EuclideanSpace ℝ (Fin 2)) = toE (ofE v * d) := by
  set A := chartAtP (x.down : ℂ)
  set B := chartAtP (-(x.down : ℂ))
  set p := extChartAt (𝓡∂ 2) x x with hpdef
  have hxU : (x.down : ℂ) ∈ A.U := mem_chartAtP x.down.2
  have hofp : ofE p = A.f x.down := by rw [hpdef, extChartAt_pants_apply, ofE_toE]
  have hpV : ofE p ∈ A.V := by rw [hofp]; exact A.mem_V _ x.down.2 hxU
  have hg : A.g (ofE p) = x.down := by rw [hofp]; exact A.left _ x.down.2 hxU
  have hgB : -A.g (ofE p) ∈ B.U := by rw [hg]; exact mem_chartAtP (neg_mem_pants x.down.2)
  have hev := halfTurn_eventuallyEq x
  have hp : p ∈ range (𝓡∂ 2) := ⟨_, rfl⟩
  have hsmooth : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ halfTurn x := by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_uliftUp.comp
      (continuous_down.neg.subtype_mk fun x => neg_mem_pants x.down.2)).continuousAt, ?_⟩
    have key : ContDiffAt ℝ ∞ (fun q => toE (B.f (-A.g (ofE q)))) p :=
      contDiff_toE.contDiffAt.comp _
        ((B.contDiffAt_f hgB).comp p (f := fun q => -A.g (ofE q))
          (((A.contDiffAt_g hpV).comp p contDiff_ofE.contDiffAt).neg))
    exact key.contDiffWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)
  refine ⟨hsmooth, deriv B.f (-A.g (ofE p)) * -deriv A.g (ofE p), fun v => ?_⟩
  have hh : HasDerivAt (fun w => B.f (-A.g w))
      (deriv B.f (-A.g (ofE p)) * -deriv A.g (ofE p)) (ofE p) :=
    (B.diff_f _ hgB).hasDerivAt.comp (ofE p) (A.diff_g _ hpV).hasDerivAt.neg
  set d := deriv B.f (-A.g (ofE p)) * -deriv A.g (ofE p)
  have hF : HasFDerivAt (fun q => toE (B.f (-A.g (ofE q))))
      (toEL.comp ((((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).comp ofEL)) p := by
    have hf := hh.hasFDerivAt.restrictScalars ℝ
    exact toEL.hasFDerivAt.comp p (hf.comp p ofEL.hasFDerivAt)
  have hU : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) p := (𝓡∂ 2).uniqueDiffOn p hp
  rw [(hsmooth.mdifferentiableAt (by simp)).mfderiv]
  change fderivWithin ℝ (extChartAt (𝓡∂ 2) (halfTurn x) ∘ halfTurn ∘ (extChartAt (𝓡∂ 2) x).symm)
    (range (𝓡∂ 2)) p v = _
  rw [(hF.hasFDerivWithinAt.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp)).fderivWithin hU]
  rfl

/-- The half turn as a diffeomorphism of the pants. -/
def halfTurnDiffeomorph : PantsU.{0} ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ PantsU.{0} where
  toFun := halfTurn
  invFun := halfTurn
  left_inv := halfTurn_halfTurn
  right_inv := halfTurn_halfTurn
  contMDiff_toFun x := (contMDiffAt_halfTurn x).1
  contMDiff_invFun x := (contMDiffAt_halfTurn x).1

/-- The half turn preserves the orientation of the pants. -/
theorem preserves_halfTurn : pantsOrientation.Preserves pantsOrientation halfTurn := by
  intro x
  obtain ⟨d, hd⟩ := (contMDiffAt_halfTurn x).2
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (halfTurnDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  have hA : ∀ v, A v = toE (ofE v * d) := hd
  refine ⟨A, fun v => rfl, ?_⟩
  have hdet : LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = Complex.normSq d := by
    have e : (fun i => toE (ofE (EuclideanSpace.basisFun (Fin 2) ℝ i) * d)) =
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ∘ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      funext i
      exact (hA _).symm
    have h := det_mulC d
    rwa [e, Basis.det_comp, Basis.det_self, mul_one] at h
  have hpos : 0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) := by
    refine lt_of_le_of_ne (hdet ▸ Complex.normSq_nonneg d) fun h0 => ?_
    have h1 := LinearEquiv.det_symm_mul_det A
    rw [← h0, mul_zero] at h1
    exact zero_ne_one h1
  change Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr A.finrank_eq)
    (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
      (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation) =
        (finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  rw [show finCongr A.finrank_eq = Equiv.refl _ from rfl, Orientation.reindex_refl, Equiv.refl_apply]
  exact (Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 hpos

/-- The half turn carries the circle about `1 / 2` to the one about `-1 / 2` and back, and the
outer circle to itself. -/
theorem image_halfTurn_circle (k : Fin 3) :
    halfTurn '' circle k = circle (Equiv.swap (0 : Fin 3) 1 k) := by
  have key : ∀ k : Fin 3, halfTurn '' circle k ⊆ circle (Equiv.swap (0 : Fin 3) 1 k) := by
    rintro k _ ⟨x, hx, rfl⟩
    fin_cases k
    · change ‖-(x.down : ℂ) + 1 / 2‖ = 1 / 4
      rw [show -(x.down : ℂ) + 1 / 2 = -(x.down - 1 / 2) by ring, norm_neg]
      exact hx
    · change ‖-(x.down : ℂ) - 1 / 2‖ = 1 / 4
      rw [show -(x.down : ℂ) - 1 / 2 = -(x.down + 1 / 2) by ring, norm_neg]
      exact hx
    · change ‖-(x.down : ℂ)‖ = 1
      rw [norm_neg]
      exact hx
  refine Subset.antisymm (key k) fun x hx => ?_
  have h := key _ (mem_image_of_mem halfTurn hx)
  rw [Equiv.swap_apply_self] at h
  exact ⟨halfTurn x, h, halfTurn_halfTurn x⟩

/-- The incoming circles of the pants in the other order. -/
theorem isEnumeration_pants_swap {L : Type} :
    IsEnumeration (pants L ![true, true, false]) (fun _ : Fin 2 => none) (fun _ : Fin 1 => none)
      (fun i => (![0, 1] : Fin 2 → Fin 3) (Equiv.swap 0 1 i)) (![2] : Fin 1 → Fin 3) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isEnumeration_pants (L := L)
  refine ⟨h1.comp (Equiv.injective _), h2, fun i => h3 _, h4, fun k s hk => ?_, h6⟩
  obtain ⟨i, hi⟩ := h5 k s hk
  exact ⟨Equiv.swap 0 1 i, by simpa using hi⟩

/-- The half turn shows that the pants stay the same when the two incoming circles change
places. -/
theorem isEquivalent_pants_swap {L : Type} :
    IsEquivalent (pants L ![true, true, false]) (pants L ![true, true, false])
      (![0, 1] : Fin 2 → Fin 3) (![2] : Fin 1 → Fin 3)
      (fun i => (![0, 1] : Fin 2 → Fin 3) (Equiv.swap 0 1 i)) (![2] : Fin 1 → Fin 3) := by
  refine ⟨halfTurnDiffeomorph, preserves_halfTurn, (Equiv.swap 0 1 : Equiv.Perm (Fin 3)),
    fun k => ⟨Prod.ext (image_halfTurn_circle k) ?_, rfl⟩, fun i => ?_, fun j => ?_⟩
  · fin_cases k <;> rfl
  · fin_cases i <;> rfl
  · fin_cases j
    rfl

end OpenClosedPants

end
