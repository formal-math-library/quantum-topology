/-
The coordinates of an open collar in a tube, with their orientations.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.GluedManifold
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Open collars in the tube

For a collar `c : [0, ∞) × N → A` and a function `φ` of the time, `Manifold.collarCoord c φ`
reads the open collar in the tube `ℝ × N`.  It preserves or reverses orientation as `φ` increases
or decreases.

## Main results

* `BordismPresentation.Signature.exists_lineOrientation`: the orientation of the line.
* `BordismPresentation.Signature.preservesAt_collarCoord_of_halfLine`.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

/-- An orientation of the line is the constant one of its value at `0`. -/
theorem orientation_real_eq_ofModel (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) :
    o = Orientation.ofModel 𝓘(ℝ, ℝ) (o.toFun 0) := by
  refine Orientation.ext fun x => ?_
  let f : ℝ → _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := o.toFun
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    filter_upwards [o.locally_const x₀] with x hx
    obtain ⟨A, hA, h⟩ := hx
    have hA' : A = LinearEquiv.refl ℝ ℝ := LinearEquiv.ext fun v =>
      (hA v).trans (tangentCoordChange_modelSpace 𝓘(ℝ, ℝ) x x₀ v)
    rw [hA'] at h
    exact (DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := ℝ) (Fin (finrank ℝ ℝ))) (f x)).symm.trans h
  exact hlc.apply_eq_of_preconnectedSpace x 0

/-- The line has an orientation for which the parametrisation `t ↦ t` of the open half line
preserves orientation, increasing functions preserve it and decreasing ones reverse it; the
coordinate of the open half line preserves it. -/
theorem exists_lineOrientation :
    ∃ oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ,
      (∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → 0 < u →
        halfLine.PreservesAt oR (φ ∘ halfLineCoord) (halfLineMk t)) ∧
      ∀ (φ : ℝ → ℝ) (u t : ℝ), 0 < t → HasDerivAt φ u t → u < 0 →
        halfLine.PreservesAt (-oR) (φ ∘ halfLineCoord) (halfLineMk t) := by
  obtain ⟨oR, hpos, -⟩ := BordismB.exists_orientation_real
  have hcoord : ∀ t : ℝ, 0 < t → halfLine.PreservesAt oR halfLineCoord (halfLineMk t) := by
    intro t ht
    refine Orientation.PreservesAt.of_comp_right (hpos t ht) ?_
      (contMDiff_halfLineCoord (n := 1) |>.mdifferentiable one_ne_zero _)
      (hasMFDerivAt_halfLineMk ht).mdifferentiableAt
    refine (Orientation.preservesAt_id oR t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [max_eq_left hs.le]
  have hcd : ∀ t : ℝ, MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk t) := fun t =>
    contMDiff_halfLineCoord (n := 1) |>.mdifferentiable one_ne_zero _
  have ht' : ∀ t : ℝ, 0 < t → halfLineCoord (halfLineMk t) = t := fun t ht =>
    halfLineCoord_mk_of_nonneg ht.le
  refine ⟨oR, fun φ u t ht hφ hu => ?_, fun φ u t ht hφ hu => ?_⟩
  · have h : oR.PreservesAt oR φ (halfLineCoord (halfLineMk t)) := by
      rw [ht' t ht, orientation_real_eq_ofModel oR]
      exact Orientation.preservesAt_ofModel_of_hasDerivAt_pos hφ hu _
    refine h.comp (hcoord t ht) ?_ (hcd t)
    rw [ht' t ht]
    exact hφ.differentiableAt.mdifferentiableAt
  · have h : oR.PreservesAt (-oR) φ (halfLineCoord (halfLineMk t)) := by
      rw [ht' t ht, orientation_real_eq_ofModel oR]
      exact Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hφ hu _
    refine h.comp (hcoord t ht) ?_ (hcd t)
    rw [ht' t ht]
    exact hφ.differentiableAt.mdifferentiableAt

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {oN : Manifold.Orientation J N} {oA : Manifold.Orientation I A}
  {c : EuclideanHalfSpace 1 × N → A}

/-- If a product map of the open collar preserves `o` and `c` preserves the orientations, the
coordinate of the collar preserves orientation. -/
theorem preservesAt_collarCoord_of_halfLine [Nonempty N] {oR' : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hψφ : ∀ t, ψ (φ t) = t)
    (hφψ : ∀ s, φ (ψ s) = s) {p : EuclideanHalfSpace 1 × N} (hp : 0 < halfLineCoord p.1)
    (hR : halfLine.PreservesAt oR' (φ ∘ halfLineCoord) p.1)
    (hco : (halfLine.prod oN).PreservesAt oA c p) :
    oA.PreservesAt (oR'.prod oN) (collarCoord c φ) (c p) := by
  have hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (φ ∘ halfLineCoord) p.1 :=
    ((hφ.contMDiff (n := ∞)).comp contMDiff_halfLineCoord).mdifferentiable (by simp) _
  have hκ := isLocalDiffeomorphAt_collarCoord hc hi hφ hψ hψφ hφψ hp
  refine Orientation.PreservesAt.of_comp_right hco ?_
    (hκ.contMDiffAt.mdifferentiableAt (by simp)) ((hc p).contMDiffAt.mdifferentiableAt (by simp))
  refine (Orientation.PreservesAt.prodMap (g := id) hR (Orientation.preservesAt_id oN p.2) hd
    mdifferentiableAt_id).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  rw [comp_apply, collarCoord_apply hi]
  rfl

end BordismPresentation.Signature

end
