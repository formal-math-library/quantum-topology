/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CirclePermutation
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.FurtherTheory.Goldman.BoundaryLoops
import Canon.Lemmas.Surface.StandardGenerators.BoundaryCircles

/-!
# The circles of a two-dimensional bordism

The boundary orientation of a two-dimensional bordism, outward normal first, runs round the outgoing
circles anticlockwise and round the incoming ones clockwise.

## Main results

* `BordismB.isPositiveBoundaryCircle_outEnd`: the outgoing circles.
* `BordismB.isPositiveBoundaryCircle_inEnd`: the incoming circles.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The inclusions of the circles of `n` circles are smooth. -/
theorem contMDiff_circleIncl : ∀ (n : ℕ) (i : Fin n), ContMDiff (𝓡 1) (𝓡 1) ∞ (circleIncl n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      exact ContMDiff.inl (M := circle.carrier) (M' := (BraidRep.tensorPow circle n).carrier)
    | succ j =>
      exact (ContMDiff.inr (M := circle.carrier)
        (M' := (BraidRep.tensorPow circle n).carrier)).comp (contMDiff_circleIncl n j)

/-- The inclusions of the circles of `n` circles preserve orientation. -/
theorem preserves_circleIncl : ∀ (n : ℕ) (i : Fin n),
    circle.orientation.Preserves (BraidRep.tensorPow circle n).orientation (circleIncl n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact Manifold.Orientation.preserves_inl _ _
    | succ j =>
      exact (Manifold.Orientation.preserves_inr_comp_iff _ _ _ _).2 (preserves_circleIncl n j)

/-- The inclusions of the circles of `n` circles are injective. -/
theorem injective_circleIncl : ∀ (n : ℕ) (i : Fin n), Injective (circleIncl n i)
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero => exact Sum.inl_injective
    | succ j => exact Sum.inr_injective.comp (injective_circleIncl n j)

variable {M N : ClosedOrientedManifold 1}

/-- The velocity of the circle run through once in unit time. -/
theorem mfderiv_circleExp_two_pi (t : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 1) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t (1 : ℝ) =
      (2 * Real.pi) • Surface.circleTangent (Circle.exp (2 * Real.pi * t)) := by
  have hlin' : HasFDerivAt (fun s : ℝ => 2 * Real.pi * s)
      (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)) t := by
    refine HasDerivAt.hasFDerivAt ?_
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  rw [show (fun t : ℝ => Circle.exp (2 * Real.pi * t)) =
      Circle.exp ∘ fun s : ℝ => 2 * Real.pi * s from rfl,
    ((Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp t hlin'.hasMFDerivAt).mfderiv]
  refine Eq.trans ?_ ((Manifold.mfderiv_circleExp_apply _ (2 * Real.pi)).trans
    (congrArg ((2 * Real.pi) • ·) ((Surface.circleTangent_exp _).trans (one_smul _ _)).symm))
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp _
    (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi) (1 : ℝ)) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]

/-- **The outgoing circles.**  An outgoing circle of a bordism, run through anticlockwise, is a
positive boundary circle. -/
theorem isPositiveBoundaryCircle_outEnd (W : BordismB M N) {f : Circle → N.carrier}
    (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (hi : Injective f) (hc : IsClopen (range f))
    (ho : Surface.circleOrientation.Preserves N.orientation f) :
    Surface.IsPositiveBoundaryCircle W.orientation
      fun t : ℝ => W.outEnd (f (Circle.exp (2 * Real.pi * t))) := by
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hE := W.isClosedEmbedding_sumElim_ends
  have hb : ∀ y, W.outEnd y ∈ (𝓡∂ 2).boundary W.carrier := fun y => W.isBoundaryPoint_outEnd y
  have hγ : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t : ℝ => W.outEnd (f (Circle.exp (2 * Real.pi * t))) :=
    W.contMDiff_outEnd.comp (hf.comp hexp)
  refine ⟨hγ, fun t => ?_, fun s hs t ht h => ?_, hb _, ?_, fun t => ?_⟩
  · dsimp only
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · have h1 : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
      hi (Sum.inr_injective (hE.injective (h : Sum.elim W.inEnd W.outEnd (.inr _) =
        Sum.elim W.inEnd W.outEnd (.inr _))))
    rcases FundamentalGroup.eq_or_of_exp_eq (t := ⟨s, hs.1, hs.2.le⟩)
      (t' := ⟨t, ht.1, ht.2.le⟩) h1 with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact congrArg Subtype.val h
    · exact absurd (congrArg Subtype.val h) ht.2.ne
    · exact absurd (congrArg Subtype.val h) hs.2.ne
  · refine Subset.antisymm ((isPreconnected_range hγ.continuous).subset_connectedComponentIn
      (mem_range_self 0) (range_subset_iff.2 fun t => hb _)) fun z hz => ?_
    set y₀ := f (Circle.exp (2 * Real.pi * 0))
    set K := Sum.elim W.inEnd W.outEnd ⁻¹'
      connectedComponentIn ((𝓡∂ 2).boundary W.carrier) (W.outEnd y₀) with hK
    have hC : Sum.elim W.inEnd W.outEnd '' K = connectedComponentIn _ _ :=
      image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans W.range_sumElim_ends.ge)
    have hKp : IsPreconnected K := hE.isInducing.isPreconnected_image.1
      (hC ▸ isPreconnected_connectedComponentIn)
    have h1 : K ⊆ Sum.inr '' range f := hKp.subset_isClopen
      ⟨Topology.IsClosedEmbedding.inr.isClosedMap _ hc.1, isOpenMap_inr _ hc.2⟩
      ⟨Sum.inr y₀, mem_connectedComponentIn (hb _), mem_image_of_mem _ (mem_range_self _)⟩
    obtain ⟨w, hw, rfl⟩ := hC.ge hz
    obtain ⟨-, ⟨x, rfl⟩, rfl⟩ := h1 hw
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    exact ⟨s / (2 * Real.pi), by dsimp only; rw [mul_div_cancel₀ _ (by positivity)]; rfl⟩
  · set z := Circle.exp (2 * Real.pi * t) with hz
    obtain ⟨A, hA, hAo⟩ := ho z
    let A' : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) := A
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((Surface.circleFrame z).map A').reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    have hbo : b.orientation = N.orientation.toFun (f z) := by
      refine Eq.trans ?_ hAo
      simp [Surface.circleOrientation]
      rfl
    let b' := b.unitsSMul fun _ => Units.mk0 (2 * Real.pi) (by positivity)
    have hbo' : b'.orientation = b.orientation := by
      rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_unitsSMul_self]
      simp [Real.pi_pos]
    obtain ⟨C, hC, hC0, hCi⟩ := W.exists_outward_basis (f z) (by simp) b' (hbo'.trans hbo)
    refine ⟨C, hC0, (hCi ⟨0, by simp⟩).trans ?_, hC⟩
    have h1 := mfderiv_comp t (W.contMDiff_outEnd.mdifferentiableAt (by simp))
      ((hf.comp hexp).mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
        (f ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) t)
    have h2 := mfderiv_comp t (hf.mdifferentiableAt (x := z) (by simp))
      (hexp.mdifferentiableAt (by simp) : MDifferentiableAt 𝓘(ℝ) (𝓡 1)
        (fun t : ℝ => Circle.exp (2 * Real.pi * t)) t)
    have h3 : b' ⟨0, by simp⟩ = mfderiv 𝓘(ℝ) (𝓡 1)
        (f ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) t (1 : ℝ) := by
      rw [h2]
      refine Eq.trans ?_ ((hA _).trans (congrArg (mfderiv (𝓡 1) (𝓡 1) f z)
        (mfderiv_circleExp_two_pi t).symm))
      refine Eq.trans ?_ (map_smul A' (2 * Real.pi) (Surface.circleTangent z)).symm
      simp only [b', b, Basis.unitsSMul_apply, Basis.reindex_apply,
        Units.smul_mk0]
      exact congrArg (fun v => (2 * Real.pi) • A' v) (Surface.circleFrame_apply z _)
    exact (congrArg (mfderiv (𝓡 1) (𝓡∂ 2) W.outEnd (f z)) h3).trans
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ)) h1).symm

/-- **The incoming circles.**  An incoming circle of a bordism, run through clockwise, is a positive
boundary circle. -/
theorem isPositiveBoundaryCircle_inEnd (W : BordismB N M) {f : Circle → N.carrier}
    (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (hi : Injective f) (hc : IsClopen (range f))
    (ho : Surface.circleOrientation.Preserves N.orientation f) :
    Surface.IsPositiveBoundaryCircle W.orientation
      fun t : ℝ => W.inEnd (f (Circle.exp (2 * Real.pi * -t))) :=
  Manifold.Orientation.neg_neg W.orientation ▸ FurtherTheory.isPositiveBoundaryCircle_reverse
    (W.reverse.isPositiveBoundaryCircle_outEnd hf hi hc ho)

end BordismB
