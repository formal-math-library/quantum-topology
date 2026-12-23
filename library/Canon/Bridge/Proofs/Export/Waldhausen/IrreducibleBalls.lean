/-
Smooth spheres in irreducible open sets bound smooth balls.
-/
import Canon.Lemmas.Export.Waldhausen.SmoothSphere
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Export.Waldhausen.SurfaceInOpen
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Smooth spheres in irreducible open sets

A smooth sphere in an irreducible open set has an open collar, so it bounds a topological ball
there and lies in an open subset homeomorphic to space. That subset is irreducible and second
countable whatever the manifold, so there the sphere bounds a smooth ball.

## Main results

* `Export.exists_smoothBall_of_isIrreducible`
-/

noncomputable section

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Export

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- A smooth sphere in an irreducible open set lies in a copy of space in that set. -/
theorem exists_space_around_sphere {O : Opens N} (hirr : Manifold3.IsIrreducible O) {S : Set N}
    (hSO : S ⊆ O) (hS : Manifold3.IsSmoothSurface S) (e : S ≃ₜ sphere (0 : E3) 1) :
    ∃ g : E3 → N, IsOpenEmbedding g ∧ range g ⊆ O ∧ S ⊆ range g := by
  set Z : Set O := Subtype.val ⁻¹' S
  have himg : Subtype.val '' Z = S := by
    rw [image_preimage_eq_iff]
    exact fun y hy => ⟨⟨y, hSO hy⟩, rfl⟩
  let eZ : Z ≃ₜ sphere (0 : E3) 1 :=
    ((IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr himg)).trans e
  obtain ⟨c, hc, hc0⟩ :=
    exists_openCollar_of_isSmoothSurface (isSmoothSurface_preimage_val O hS) eZ
  have hZc : range (fun v => c (v, 0)) = Z := by
    refine Subset.antisymm (range_subset_iff.2 fun v => hc0 v ▸ (eZ.symm v).2) fun z hz => ?_
    exact ⟨eZ ⟨z, hz⟩, by simp [hc0]⟩
  have h2 : Canon.IsTwoSided Z := by
    refine ⟨fun p => c (eZ p.1, p.2), hc.comp
      (eZ.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal), fun x => ?_⟩
    show c (eZ x, 0) = x
    rw [hc0, eZ.symm_apply_apply]
  obtain ⟨f, hf, -, hfS⟩ := hirr c hc
  obtain ⟨g, hg, hgZ⟩ := Canon.exists_isOpenEmbedding_of_boundsBall
    (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)
    ⟨eZ⟩ h2 ⟨f, hf, hfS.trans hZc⟩
  refine ⟨fun x => (g x : N), O.isOpen.isOpenEmbedding_subtypeVal.comp hg,
    range_subset_iff.2 fun x => (g x).2, fun y hy => ?_⟩
  obtain ⟨x, hx⟩ := hgZ (show (⟨y, hSO hy⟩ : O) ∈ Z from hy)
  exact ⟨x, congrArg Subtype.val hx⟩

/-- In an oriented smooth 3-manifold a smooth sphere contained in an irreducible open set bounds
a smooth ball contained in it. -/
theorem exists_smoothBall_of_isIrreducible (o : Manifold.Orientation (𝓡 3) N) {O : Opens N}
    (hirr : Manifold3.IsIrreducible O) {S : Set N} (hSO : S ⊆ O)
    (hS : Manifold3.IsSmoothSurface S) (he : Nonempty (S ≃ₜ sphere (0 : E3) 1)) :
    ∃ B : Set N, Manifold3.IsSmoothHandlebody 0 B ∧ B ⊆ O ∧ frontier B = S := by
  obtain ⟨g, hg, hgO, hgS⟩ := exists_space_around_sphere hirr hSO hS he.some
  let W : Opens N := ⟨range g, hg.isOpen_range⟩
  have hW : Canon.IsIrreducible W :=
    Canon.IsIrreducible.of_homeomorph Canon.isIrreducible_euclideanSpace
      hg.isEmbedding.toHomeomorph
  obtain ⟨U, f, hU, hf, hreg, rfl⟩ := exists_regularFunction_of_isSmoothSurface hS he.some
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ :=
    Canon.Chartwise.spheresBoundBalls_of_isIrreducible o.toOther W hW U f hU hf hreg hgS he
  obtain ⟨hball, hfr⟩ := isSmoothHandlebody_closedBall_of_chart Φ h1 h2 h3
  exact ⟨_, hball, h5.trans hgO, hfr.trans h4.symm⟩

end Export
