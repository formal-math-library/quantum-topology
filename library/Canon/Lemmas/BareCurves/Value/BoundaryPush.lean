/-
Boundary links of curves in a part of a manifold with a threefold.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink

/-!
# Boundary links in a part of a manifold

A threefold in a manifold contains a threefold in another manifold that is mapped to it.  The
boundary link of a curve is carried along.

## Main definitions

* `BareCurves.extendMap ψ`: a map of thickened surfaces, extended to three-space.

## Main results

* `BareCurves.isEmbeddingFamily_extendMap`: smooth oriented embeddings of thickened surfaces.
* `BareCurves.isBoundaryLink_push`, `BareCurves.points_eq_of_isBoundaryLink`: the boundary link of
  the image of a curve.
-/

open Manifold Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F F' : Set ℂ} {ψ : thickening F → thickening F'}

/-- A map of thickened surfaces, extended to three-space. -/
def extendMap (ψ : thickening F → thickening F') : R3 → R3 :=
  Function.extend Subtype.val (Subtype.val ∘ ψ) id

theorem extendMap_apply (m : thickening F) : extendMap ψ m = ψ m :=
  Subtype.val_injective.extend_apply ..

theorem contDiffAt_extendMap {n : WithTop ℕ∞} (hψ : ContMDiff (𝓡 3) (𝓡 3) n ψ)
    (m : thickening F) : ContDiffAt ℝ n (extendMap ψ) m := by
  rw [← contMDiffAt_iff_contDiffAt, ← contMDiffAt_subtype_iff]
  simpa only [extendMap_apply] using contMDiff_opens_iff.1 hψ m

theorem fderiv_extendMap {n : WithTop ℕ∞} (hψ : ContMDiff (𝓡 3) (𝓡 3) n ψ) (m : thickening F)
    (v : R3) (hn : n ≠ 0 := by simp) :
    fderiv ℝ (extendMap ψ) m v = (show R3 from mfderiv (𝓡 3) (𝓡 3) ψ m v) := by
  have hv (G : Set ℂ) (x : thickening G) : MDifferentiableAt (𝓡 3) (𝓡 3) Subtype.val x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp m (g := extendMap ψ)
    ((contDiffAt_extendMap hψ m).differentiableAt hn).mdifferentiableAt (hv F m)
  have h2 := mfderiv_comp m (hv F' (ψ m)) (hψ.mdifferentiableAt hn)
  rw [show extendMap ψ ∘ Subtype.val = Subtype.val ∘ ψ from funext extendMap_apply, h2,
    mfderiv_opens_subtype_val, mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- The extended map preserves the orientation of three-space. -/
theorem preservesAt_extendMap {n : WithTop ℕ∞} (hψ : ContMDiff (𝓡 3) (𝓡 3) n ψ)
    (ho : (thickeningOrientation F).Preserves (thickeningOrientation F') ψ) (m : thickening F)
    (hn : n ≠ 0 := by simp) :
    (Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3) (extendMap ψ) m := by
  have hv (G : Set ℂ) (x : thickening G) : MDifferentiableAt (𝓡 3) (𝓡 3) Subtype.val x :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine Orientation.PreservesAt.of_comp_right (w := m)
    ((Orientation.euclidean 3).restrictOpens_preserves _ _) ?_
    ((contDiffAt_extendMap hψ m).differentiableAt hn).mdifferentiableAt (hv F _)
  rw [show extendMap ψ ∘ Subtype.val = Subtype.val ∘ ψ from funext extendMap_apply]
  exact ((Orientation.euclidean 3).restrictOpens_preserves _ _).comp (ho _) (hv F' _)
    (hψ.mdifferentiableAt hn)

/-- Smooth oriented embeddings of thickened surfaces. -/
theorem isEmbeddingFamily_extendMap (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hi : Function.Injective ψ)
    (ho : (thickeningOrientation F).Preserves (thickeningOrientation F') ψ) :
    IsEmbeddingFamily (fun _ : Fin 1 => F) F' fun _ => extendMap ψ where
  contDiffOn _ p hp := (contDiffAt_extendMap hψ ⟨p, hp⟩).contDiffWithinAt
  preservesAt _ p hp := preservesAt_extendMap hψ ho ⟨p, hp⟩
  eq_imp i j p hp q hq h := by
    have h1 : ψ ⟨p, hp⟩ = ψ ⟨q, hq⟩ :=
      Subtype.ext ((extendMap_apply ⟨p, hp⟩).symm.trans (h.trans (extendMap_apply ⟨q, hq⟩)))
    exact ⟨Subsingleton.elim _ _, congrArg Subtype.val (hi h1)⟩
  mapsTo _ p hp := (extendMap_apply (ψ := ψ) ⟨p, hp⟩).symm ▸ (ψ ⟨p, hp⟩).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {X' : Type} {i : thickening F' → X} {i' : thickening F → X'} {φ : X' → X}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {u : S → X'}

omit [TopologicalSpace X] in
/-- The image of a boundary link is a boundary link of the image of the curve. -/
theorem isBoundaryLink_push (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hψi : Function.Injective ψ)
    (ho : (thickeningOrientation F).Preserves (thickeningOrientation F') ψ)
    (hφ : ∀ m, φ (i' m) = i (ψ m)) {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    {w : ∀ m : thickening F', TangentSpace (𝓡 3) m}
    (hw : ∀ m, w (ψ m) = mfderiv (𝓡 3) (𝓡 3) ψ m (v m)) {D : ClosedLink F}
    (hD : IsBoundaryLink i' v u D) :
    IsBoundaryLink i w (φ ∘ u) ((isEmbeddingFamily_extendMap hψ hψi ho).push fun _ => D) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hD
  refine ⟨fun j => γ (finSigmaFinEquiv.symm j).2, fun j => h1 _, fun j => h2 _, fun p hp => ?_,
    fun j t => ?_⟩
  · obtain ⟨⟨j, t⟩, h5, h6⟩ := h3 p hp
    refine ⟨(finSigmaFinEquiv ⟨0, j⟩, t), by simpa using h5, fun q hq => ?_⟩
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 (h6 ((finSigmaFinEquiv.symm q.1).2, q.2) hq)
    exact Prod.ext (finSigmaFinEquiv.symm_apply_eq.1 (Sigma.ext (Subsingleton.elim _ _)
      (heq_of_eq h7))) h8
  · obtain ⟨m, h5, h6, h7⟩ := h4 (finSigmaFinEquiv.symm j).2 t
    refine ⟨ψ m, (hφ m).symm.trans (congrArg φ h5), ?_, ?_⟩
    · exact (congrArg (extendMap ψ) h6).trans (extendMap_apply m)
    · rw [hw, ← h7]
      exact (congrArg (fun x => fderiv ℝ (extendMap ψ) x _) h6).trans (fderiv_extendMap hψ m _)

/-- **The boundary link of the image of a curve** is the image of the boundary link. -/
theorem points_eq_of_isBoundaryLink (hi : MDifferentiable (𝓡 3) 𝓘(ℝ, E) i)
    (hi1 : Function.Injective i) (hi2 : ∀ m, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) i m))
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (hψi : Function.Injective ψ)
    (ho : (thickeningOrientation F).Preserves (thickeningOrientation F') ψ)
    (hφ : ∀ m, φ (i' m) = i (ψ m)) {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    {w : ∀ m : thickening F', TangentSpace (𝓡 3) m}
    (hw : ∀ m, w (ψ m) = mfderiv (𝓡 3) (𝓡 3) ψ m (v m))
    (hu : MDifferentiable (𝓡∂ 2) 𝓘(ℝ, E) (φ ∘ u)) {D : ClosedLink F} (hD : IsBoundaryLink i' v u D)
    {L : ClosedLink F'} (hL : IsBoundaryLink i w (φ ∘ u) L) :
    L.1.points = pushPoints (extendMap ψ) '' D.1.points :=
  (hL.points_eq hi hi1 hi2 hu).trans
    (((isBoundaryLink_push hψ hψi ho hφ hw hD).points_eq hi hi1 hi2 hu).symm.trans
      (((isEmbeddingFamily_extendMap hψ hψi ho).points_pushUnion fun _ => D.2).trans
        (iUnion_const _)))

end BareCurves
