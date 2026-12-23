/-
Stated tangles carried along a diffeomorphism of surfaces.
-/
import Canon.Lemmas.Skein.MullerInclusion
import Canon.Skein.MullerBasis

/-!
# Stated tangles along a diffeomorphism of surfaces

An orientation-preserving diffeomorphism of surfaces carries stated tangles to stated tangles,
isotopic ones to isotopic ones and positively ordered ones to positively ordered ones.

## Main results

* `Export.exists_tangleImage_diffeomorph`: the image of a stated tangle.
* `Export.isotopicB_of_tangleImage_diffeomorph`: isotopic tangles have isotopic images.
* `Export.boundaryPrecedes_of_diffeomorph`: the order of boundary points is pulled back.
* `Export.isPositivelyOrdered_of_tangleImage`: positive order is kept.
-/

open scoped Manifold ContDiff
open Set

namespace Export

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S')

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- A diffeomorphism matches the boundaries. -/
theorem mem_boundary_diffeomorph_iff (x : S) :
    Φ x ∈ (𝓡∂ 2).boundary S' ↔ x ∈ (𝓡∂ 2).boundary S :=
  ((Φ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S'] in
/-- A diffeomorphism does not join two boundary edges. -/
theorem connectedComponentIn_eq_of_diffeomorph {x y : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    (hy : y ∈ (𝓡∂ 2).boundary S)
    (h : connectedComponentIn ((𝓡∂ 2).boundary S') (Φ x) =
      connectedComponentIn ((𝓡∂ 2).boundary S') (Φ y)) :
    connectedComponentIn ((𝓡∂ 2).boundary S) x = connectedComponentIn ((𝓡∂ 2).boundary S) y := by
  have himg : Φ.toHomeomorph '' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary S' := Set.ext fun z => by
    refine ⟨?_, fun hz => ⟨Φ.symm z, ?_, Φ.apply_symm_apply z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      exact (mem_boundary_diffeomorph_iff Φ w).2 hw
    · rwa [← mem_boundary_diffeomorph_iff Φ, Φ.apply_symm_apply]
  have key := fun z (hz : z ∈ (𝓡∂ 2).boundary S) =>
    Φ.toHomeomorph.image_connectedComponentIn hz
  rw [himg] at key
  exact Φ.toHomeomorph.injective.image_injective ((key x hx).trans (h.trans (key y hy).symm))

/-- A stated tangle has an image under an orientation-preserving diffeomorphism. -/
theorem exists_tangleImage_diffeomorph (ho : o.Preserves o' Φ)
    (T : Skein.StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ U : Skein.StatedSurfaceTangle (𝓡∂ 2) S', U.1 = Skein.tangleImage Φ T.1 :=
  ⟨⟨_, T.2.tangleImage Φ.contMDiff Φ.injective ho
    (fun x hx => (mem_boundary_diffeomorph_iff Φ x).2 hx)
    (fun x hx _ => (mem_boundary_diffeomorph_iff Φ x).2 hx)
    fun _ hx _ hy h => connectedComponentIn_eq_of_diffeomorph Φ hx hy h⟩, rfl⟩

/-- Isotopic stated tangles have isotopic images. -/
theorem isotopicB_of_tangleImage_diffeomorph (ho : o.Preserves o' Φ)
    {T T' : Skein.StatedSurfaceTangle (𝓡∂ 2) S} (h : T.IsotopicB T')
    {U U' : Skein.StatedSurfaceTangle (𝓡∂ 2) S'} (hU : U.1 = Skein.tangleImage Φ T.1)
    (hU' : U'.1 = Skein.tangleImage Φ T'.1) : U.IsotopicB U' :=
  h.of_tangleImage Φ.contMDiff Φ.injective ho
    (fun x hx => (mem_boundary_diffeomorph_iff Φ x).2 hx)
    (fun x hx _ => (mem_boundary_diffeomorph_iff Φ x).2 hx)
    (fun _ hx _ hy h => connectedComponentIn_eq_of_diffeomorph Φ hx hy h) hU hU'

/-- The order of boundary points is pulled back by an orientation-preserving diffeomorphism. -/
theorem boundaryPrecedes_of_diffeomorph (ho : o'.Preserves o Φ.symm) {x y : S}
    (h : Skein.BoundaryPrecedes o' (Φ x) (Φ y)) : Skein.BoundaryPrecedes o x y := by
  obtain ⟨ψ, hψ, a, ha, b, hb, ha0, hb0, hlt, hxa, hyb⟩ := h
  refine ⟨Φ.symm ∘ ψ, ⟨Φ.symm.contMDiff.comp hψ.1, Manifold.Orientation.Preserves.comp ho hψ.2.1
    (Φ.symm.mdifferentiable (by simp)) (hψ.1.mdifferentiable (by simp)),
    Φ.symm.injective.comp_injOn hψ.2.2.1,
    fun z => (mem_boundary_diffeomorph_iff Φ.symm (ψ z)).trans (hψ.2.2.2 z)⟩,
    a, ha, b, hb, ha0, hb0, hlt, ?_, ?_⟩
  · rw [Function.comp_apply, hxa, Φ.symm_apply_apply]
  · rw [Function.comp_apply, hyb, Φ.symm_apply_apply]

/-- The image of a positively ordered tangle is positively ordered. -/
theorem isPositivelyOrdered_of_tangleImage (ho : o'.Preserves o Φ.symm)
    {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S} (hT : Skein.StatedTangle.IsPositivelyOrdered o T)
    {U : Skein.StatedSurfaceTangle (𝓡∂ 2) S'} (hU : U.1 = Skein.tangleImage Φ T.1) :
    Skein.StatedTangle.IsPositivelyOrdered o' U := by
  intro p hp q hq hpq
  rw [hU] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  exact hT p hp q hq (boundaryPrecedes_of_diffeomorph Φ ho hpq)

end Export
