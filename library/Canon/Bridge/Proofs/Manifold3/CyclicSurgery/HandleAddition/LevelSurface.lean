/-
The smooth surface of a regular level on an open set of a three-manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Side
import Canon.Lemmas.Hyperbolic.VirtualProperties.Haken.SliceSurface
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.InteriorFlatChart

/-!
# Regular levels on open sets

The zero set in an open set of a function which is regular there is a smooth surface, smoothly
immersed: the charts that have the function as last coordinate flatten it.

## Main results

* `CyclicSurgery.exists_levelStructure`
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace CyclicSurgery

/-- **The smooth surface of a regular level.** -/
theorem exists_levelStructure {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {V : Set N} (hV : IsOpen V)
    {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H V)
    (hreg : ∀ y ∈ V, H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y // y ∈ V ∧ H y = 0})
      (_ : IsManifold (𝓡 2) ∞ {y // y ∈ V ∧ H y = 0}),
      ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : {y // y ∈ V ∧ H y = 0} → N) ∧
      ∀ x : {y // y ∈ V ∧ H y = 0}, Injective (mfderiv (𝓡 2) (𝓡 3) Subtype.val x) := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hint : ∀ y : N, (𝓡∂ 3).IsInteriorPoint y := fun y => by
    have h : y ∉ (𝓡∂ 3).boundary N := by
      simp [boundary_halfSpaceChartedSpace (𝓡 3)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]
    rwa [← ModelWithCorners.compl_interior, notMem_compl_iff] at h
  obtain ⟨cs, hm, hemb⟩ := Manifold.exists_isSmoothEmbedding_subtype_val_of_slice
    (S := {y | y ∈ V ∧ H y = 0}) fun x hx => by
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hreg x hx.1 hx.2 (ContinuousLinearMap.ext hall)
    obtain ⟨e, he, hxe, heV, heH⟩ := exists_levelChart hV (contMDiffOn_spaceHalfCharts hH) hx.1
      ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
        fun h => hv ((mfderiv_spaceHalfCharts_apply hV hH hx.1 v).trans h)⟩
    refine ⟨e, he, hxe, (Manifold.isInteriorPoint_iff_pos e hxe).1 (hint x), fun y hy => ?_⟩
    rw [heH y hy]
    exact and_iff_right (heV hy)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {y // y ∈ V ∧ H y = 0} := cs
  have : IsManifold (𝓡 2) ∞ {y // y ∈ V ∧ H y = 0} := hm
  replace hemb : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞
      (Subtype.val : {y // y ∈ V ∧ H y = 0} → N) := hemb
  refine ⟨cs, hm, (contMDiff_id_of_halfSpace (𝓡 3) _).comp hemb.contMDiff, fun x => ?_⟩
  have hloc := isLocalDiffeomorph_id_spaceHalfCharts N
  have hd : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : {y // y ∈ V ∧ H y = 0} → N) x :=
    ((contMDiff_id_of_halfSpace (𝓡 3) _).comp hemb.contMDiff x).mdifferentiableAt (by simp)
  have h : mfderiv (𝓡 2) (𝓡∂ 3) (id ∘ (Subtype.val : {y // y ∈ V ∧ H y = 0} → N)) x =
      (mfderiv (𝓡 3) (𝓡∂ 3) (id : N → N) x).comp (mfderiv (𝓡 2) (𝓡 3) Subtype.val x) :=
    mfderiv_comp x ((hloc x).mdifferentiableAt (by simp)) hd
  intro a b hab
  refine (hemb.isImmersion.isImmersionAt x).mfderiv_injective (k := ∞) (by simp) ?_
  rw [id_comp] at h
  rw [h]
  exact congrArg (mfderiv (𝓡 3) (𝓡∂ 3) (id : N → N) x) hab

end CyclicSurgery

end
