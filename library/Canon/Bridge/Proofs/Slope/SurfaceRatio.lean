import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.Slope.SphereComponent
import Canon.Knot.Framing
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Other.Proofs.Knot.SurfaceRatio
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Essential
import Canon.Other.Proofs.Lemmas.Knot.Tube.BoundarySlopeTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Surface.BoundaryComponents

/-!
# Ratios of surfaces carried to the exterior of a smooth tube

An essential surface of the exterior of a tame tube in the 3-sphere, carried by a homeomorphism of
exteriors, keeps its Euler characteristic and its number of boundary circles, and none of its
components is a sphere, the exterior being irreducible.

## Main results

* `Canon.IsEssentialSurface.isEmpty_component_homeomorph_sphere`.
* `Canon.eulerCharacteristic_image_homeomorph`.
* `Canon.IsEssentialSurface.numBoundaryComponents_image`.
-/

open Set Topology Metric

noncomputable section

namespace Canon

/-- A subset carried by a homeomorphism has the same Euler characteristic in the two parts of the library. -/
theorem eulerCharacteristic_image_homeomorph {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    (S : Set M) (e : M ≃ₜ X) :
    AlgebraicTopology.eulerCharacteristic ↥(e '' S) = eulerCharacteristic S := by
  rw [← AlgebraicTopology.eulerCharacteristic_eq_other]
  exact AlgebraicTopology.eulerCharacteristic_congr (e.image S).symm

end Canon

namespace Canon.IsEssentialSurface

variable {τ : SolidTorus → SphereThree} {S : Set (knotExterior τ)} {X : Type*} [TopologicalSpace X]

/-- No component of an essential surface of a knot exterior, carried to a homeomorphic space where
it is essential too, is a sphere. -/
theorem isEmpty_component_homeomorph_sphere (h : IsEssentialSurface S) (hτ : IsTube τ)
    (e : knotExterior τ ≃ₜ X) (hX : Manifold3.IsEssentialSurface (e '' S)) (y : ↥(e '' S)) :
    IsEmpty (↥(_root_.connectedComponent y) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hτ.compactSpace_knotExterior
  have : CompactSpace X := e.compactSpace
  have : T2Space X := e.t2Space
  refine ⟨fun g => ?_⟩
  obtain ⟨_, x, hx, rfl⟩ := y
  have hy : e x ∈ e '' S := mem_image_of_mem e hx
  let g' : connectedComponentIn (e '' S) (e x) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ((IsEmbedding.subtypeVal.homeomorphImage (_root_.connectedComponent ⟨e x, hy⟩)).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hy).symm)).symm.trans g
  have h2 := (hX.isTwoSided_connectedComponentIn_of_sphere hy g').image e.symm
  have hc : e.symm '' connectedComponentIn (e '' S) (e x) = connectedComponentIn S x := by
    rw [← e.image_connectedComponentIn hx, ← image_comp, e.symm_comp_self, image_id]
  rw [hc] at h2
  let g₀ : connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (e.image _).trans ((Homeomorph.setCongr (e.image_connectedComponentIn hx)).trans g')
  exact h.sphere_not_boundsBall x hx ⟨g₀⟩ ((hτ.isIrreducible_knotExterior
    (hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree)).2 _ ⟨g₀⟩ h2)

/-- The boundary components of the carried surface are the circles in which the surface meets the
boundary torus. -/
theorem numBoundaryComponents_image (h : IsEssentialSurface S) (hτ : IsTube τ)
    (e : knotExterior τ ≃ₜ X) (hX : Manifold3.IsEssentialSurface (e '' S)) :
    Surface.numBoundaryComponents ↥(e '' S) = numBoundaryCircles hτ S := by
  have := hτ.compactSpace_knotExterior
  have : CompactSpace X := e.compactSpace
  have : T2Space X := e.t2Space
  have hM := TopManifold.IsTopologicalManifold.ofOther
    (hτ.isTopologicalManifoldWithBoundary_knotExterior manifoldInterior_sphereThree)
  have hrange : TopManifold.boundary 3 (knotExterior τ) =
      range (hτ.isTubeFamily.boundaryTorus ()) := by
    rw [hM.boundary_eq_other, hτ.manifoldBoundary_knotExterior manifoldInterior_sphereThree]
  set b := hτ.isTubeFamily.boundaryTorus ()
  have hb : IsEmbedding b := StateSurface.isEmbedding_boundaryTorus hτ
  have hmem : ∀ t : ↥(b ⁻¹' S),
      (⟨e (b t), mem_image_of_mem e t.2⟩ : ↥(e '' S)) ∈ TopManifold.boundary 2 ↥(e '' S) :=
    fun t => (TopManifold.IsProperSubmanifold.mem_boundary_subtype_iff hX.1 _).2
      ((TopManifold.mem_boundary_iff_of_isLocalHomeomorph e.isLocalHomeomorph _).2
        (hrange ▸ mem_range_self t.1))
  let f : ↥(b ⁻¹' S) → TopManifold.boundary 2 ↥(e '' S) := fun t => ⟨_, hmem t⟩
  have hf : Continuous f := ((e.continuous.comp
    (hb.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  have hinj : Function.Injective f := fun s t hst => Subtype.ext (hb.injective
    (e.injective (congrArg (fun z => (z.1 : X)) hst)))
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨_, x, hx, rfl⟩, hxb⟩
    have hxM := (TopManifold.mem_boundary_iff_of_isLocalHomeomorph e.isLocalHomeomorph x).1
      ((TopManifold.IsProperSubmanifold.mem_boundary_subtype_iff hX.1 _).1 hxb)
    rw [hrange] at hxM
    obtain ⟨t, rfl⟩ := hxM
    exact ⟨⟨t, hx⟩, rfl⟩
  have : CompactSpace ↥(b ⁻¹' S) := isCompact_iff_compactSpace.1
    ((h.properlyEmbedded.isClosed.preimage hb.continuous).isCompact)
  let φ : ↥(b ⁻¹' S) ≃ₜ TopManifold.boundary 2 ↥(e '' S) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := φ.continuous.connectedComponentsMap
      invFun := φ.symm.continuous.connectedComponentsMap
      left_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (φ.symm_apply_apply t)
      right_inv := fun c => by
        obtain ⟨t, rfl⟩ := ConnectedComponents.surjective_coe c
        exact congrArg _ (φ.apply_symm_apply t) }

end Canon.IsEssentialSurface

end
