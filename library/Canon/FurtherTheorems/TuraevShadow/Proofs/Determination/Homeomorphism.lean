/-
A PL homeomorphism of oriented 4-manifolds as a homeomorphism of their smoothed boundaries.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Descent.Image
import Canon.FurtherTheorems.TuraevShadow.Proofs.Determination.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# The smoothed boundary of a 4-manifold depends on its PL type

Compact oriented 4-manifolds, in normed spaces of any dimension, with an orientation-preserving PL
homeomorphism have smoothed boundaries that are homeomorphic with their orientations.

## Main results

* `FurtherTheorems.ShadowExistence.exists_homeomorphPreserves_of_isPreservedBy`.
-/

open Set Function Geometry Geometry.SimplicialComplex HandleCalculus
open scoped Manifold

noncomputable section

namespace FurtherTheorems.ShadowExistence

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {W : SimplicialComplex ℝ E} {W' : SimplicialComplex ℝ F} {oW : W.Orientation 4}
  {oW' : W'.Orientation 4}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {h : (W.boundary 4).space ≃ₜ M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {h' : (W'.boundary 4).space ≃ₜ M'}

/-- **The smoothed boundary depends on the oriented PL type.**  An orientation-preserving PL
homeomorphism of compact 4-manifolds gives an orientation-preserving homeomorphism of any
smoothings of their boundaries. -/
theorem exists_homeomorphPreserves_of_isPreservedBy
    (hW : W.IsCombinatorialManifoldWithBoundary 4) (hW' : W'.IsCombinatorialManifoldWithBoundary 4)
    (hs : oW.IsBoundarySmoothing h o) (hs' : oW'.IsBoundarySmoothing h' o')
    (Φ : PLEquiv W W') (hΦ : oW.IsPreservedBy oW' Φ) :
    ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f := by
  obtain ⟨V, _, _, π, W₀, ω₀, hfaces, hJ, hπ, hW₀, hω⟩ := exists_finiteDimensional_model W oW hW
  obtain ⟨V', _, _, π', W₀', ω₀', hfaces', hJ', hπ', hW₀', hω'⟩ :=
    exists_finiteDimensional_model W' oW' hW'
  obtain ⟨hfin, hback, hJi⟩ := transport_symm hW.1 hfaces hJ
  obtain ⟨hfin', hback', hJi'⟩ := transport_symm hW'.1 hfaces' hJ'
  obtain ⟨k, hk⟩ := Canon.ShadowRow.exists_isBoundarySmoothing_pullback hπ hback hfin
    (fun u hu ↦ toFun_image_symm hW.1 hfaces hJ hω hu) hs
  obtain ⟨k', hk'⟩ := Canon.ShadowRow.exists_isBoundarySmoothing_pullback hπ' hback' hfin'
    (fun u hu ↦ toFun_image_symm hW'.1 hfaces' hJ' hω' hu) hs'
  -- the homeomorphism read in the spans of the vertices
  have hb : BijOn π.toLinearMap W.space W₀.space := space_image hfaces ▸ hJ.injOn.bijOn_image
  have hb' : BijOn π'.toLinearMap W'.space W₀'.space :=
    space_image hfaces' ▸ hJ'.injOn.bijOn_image
  let a := PLEquiv.ofLinearBijOn hW.1 hfin π.toLinearMap hb
  obtain ⟨g, hg, hge⟩ := exists_bijOn_apply
    (a.symm.trans (Φ.trans (PLEquiv.ofLinearBijOn hW'.1 hfin' π'.toLinearMap hb')))
  have hgπ : ∀ x : W.space, g (π x) = π' (Φ.toEquiv x) := fun x ↦ by
    refine (hge (a.toEquiv x)).trans ?_
    show π' ((Φ.toEquiv (a.toEquiv.symm (a.toEquiv x)) : W'.space) : F) = _
    rw [Equiv.symm_apply_apply]
  have hι : ∀ y ∈ W₀.space, V.subtypeL y ∈ W.space := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    exact (hJ hx).symm ▸ hx
  have hΦg : ∀ x : W.space, (Φ.toEquiv x : F) = V'.subtypeL (g (π x)) := fun x ↦ by
    rw [hgπ]
    exact (hJ' (Φ.toEquiv x).2).symm
  have hsign : HasSign ω₀ ω₀' g W₀.space 1 := fun p c c' hp haff hc hc' ↦ by
    let q : Fin 5 → W.space := fun i ↦ ⟨V.subtypeL (p i), by
      obtain ⟨x, hx, hxp⟩ := hb.surjOn (hp (subset_convexHull ℝ _ (mem_range_self i)))
      rw [← hxp]
      exact (hJ hx).symm ▸ hx⟩
    have hq : ∀ i, π (q i) = p i := fun i ↦ hπ (p i)
    rw [one_mul]
    refine hΦ.2 q c c' (fun w hw x hx ↦ ?_) ?_ ?_
    · rw [hΦg, hx, map_sum]
      simp only [map_smul, hq]
      rw [haff w hw, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hΦg, hq]
    · exact hasSignedVolume_image hback hJi (fun u hu ↦ toFun_image_symm hW.1 hfaces hJ hω hu) hc
    · refine (hasSignedVolume_image_iff hW'.1 hfaces' hJ' hω' fun i ↦ (Φ.toEquiv (q i)).2).1 ?_
      rwa [show (π' ∘ fun i ↦ (Φ.toEquiv (q i) : F)) = g ∘ p from funext fun i ↦ by
        rw [comp_apply, ← hgπ, hq, comp_apply]]
  obtain ⟨e, he⟩ := exists_boundaryHomeomorph hW₀ hW₀' hg
  exact ⟨_, homeomorphPreserves_of_hasSign hW₀ hW₀' hk hk' hg hsign e he⟩

end FurtherTheorems.ShadowExistence
