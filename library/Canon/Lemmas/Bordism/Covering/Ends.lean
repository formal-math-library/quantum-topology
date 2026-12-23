/-
The part of a covering space over an embedded closed manifold is a closed manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Topology.Covering.Basic

/-!
# The ends of a covering of a bordism

Let `b : L → X` embed a closed oriented manifold `L` into a Hausdorff space `X` (an end of a
bordism, by its collar at height zero), and let `p : E → X` be a covering map with compact
Hausdorff total space.  The part of `E` over the image of `b` is a closed oriented manifold
`L'`, with a local diffeomorphism `π : L' → L` that preserves orientation and lifts `p`.

## Main result

* `BordismB.exists_end_of_isCoveringMap`: the closed manifold over an embedded closed manifold.
-/

open Set Function

open scoped Manifold ContDiff

namespace BordismB

open ClosedOrientedManifold

/-- **The end of a covering.**  Let `b` be a continuous injection of a closed oriented manifold
`L` into a Hausdorff space `X`, and `p : E → X` a covering map with compact Hausdorff total
space.  The preimage of `b L` in `E` is a closed oriented manifold `L'`: there are a local
diffeomorphism `π : L' → L` that preserves orientation and a continuous injection `ι : L' → E`
onto that preimage with `p ∘ ι = b ∘ π`. -/
theorem exists_end_of_isCoveringMap {m : ℕ} (L : ClosedOrientedManifold m) {X : Type*}
    [TopologicalSpace X] [T2Space X] {b : L.carrier → X} (hb : Continuous b) (hbi : Injective b)
    {E : Type} [TopologicalSpace E] [T2Space E] [CompactSpace E] {p : E → X}
    (hp : IsCoveringMap p) :
    ∃ (L' : ClosedOrientedManifold m) (π : L'.carrier → L.carrier) (ι : L'.carrier → E),
      IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ π ∧ L'.orientation.Preserves L.orientation π ∧
      Continuous ι ∧ Injective ι ∧ (∀ y, p (ι y) = b (π y)) ∧ range ι = p ⁻¹' range b := by
  have hbe : Topology.IsClosedEmbedding b := hb.isClosedEmbedding hbi
  let h : L.carrier ≃ₜ range b := hbe.isEmbedding.toHomeomorph
  let π : ↥(p ⁻¹' range b) → L.carrier := h.symm ∘ (range b).restrictPreimage p
  have hπcov : IsCoveringMap π := (hp.restrictPreimage (range b)).homeomorph_comp h.symm
  have hπ : IsLocalHomeomorph π := hπcov.isLocalHomeomorph
  have hcompact : CompactSpace ↥(p ⁻¹' range b) :=
    isCompact_iff_compactSpace.1 ((hbe.isClosed_range.preimage hp.continuous).isCompact)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ↥(p ⁻¹' range b) := hπ.pullbackChartedSpace
  have hman : IsManifold (𝓡 m) ∞ ↥(p ⁻¹' range b) := hπ.isManifold_pullbackChartedSpace (𝓡 m) ∞
  have hπd : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ π :=
    hπ.isLocalDiffeomorph_pullbackChartedSpace (𝓡 m) ∞
  have hπ1 : ContMDiff (𝓡 m) (𝓡 m) 1 π := hπd.contMDiff.of_le (by simp)
  have hbij : ∀ x, Bijective (mfderiv (𝓡 m) (𝓡 m) π x) := fun x => by
    rw [← hπd.mfderivToContinuousLinearEquiv_coe (by simp) x]
    exact (hπd.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨⟨↥(p ⁻¹' range b), L.orientation.comap π hπ1 hbij⟩, π, Subtype.val, hπd,
    Manifold.Orientation.preserves_comap L.orientation π hπ1 hbij, continuous_subtype_val,
    Subtype.val_injective, fun y => ?_, Subtype.range_coe⟩
  have h1 : (h (π y) : X) = p y.1 := by
    show (h (h.symm ((range b).restrictPreimage p y)) : X) = p y.1
    rw [h.apply_symm_apply]
    rfl
  rw [← h1]
  rfl

end BordismB
