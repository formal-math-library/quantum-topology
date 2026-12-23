import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Components of a closed surface

A component of a closed orientable surface is open and closed, is a connected closed orientable
surface in the sense of the other part of the library, and has the fundamental group of the surface at each
of its points, also off a puncture.

## Main results

* `Export.component_isClosedTopologicalManifold`: the component as a closed orientable surface.
* `Export.bijective_map_of_isClopen_range`: clopen embeddings are bijective on loop classes.
* `Export.componentPunctured`: the punctured component in the punctured surface.
-/

noncomputable section

open Set Function Topology

namespace Export

/-- An embedding with open and closed range is bijective on fundamental groups. -/
theorem bijective_map_of_isClopen_range {U M : Type*} [TopologicalSpace U] [TopologicalSpace M]
    (j : C(U, M)) (hj : IsEmbedding j) (hr : IsClopen (range j)) (x : U) :
    Bijective (FundamentalGroup.map j x) :=
  Canon.bijective_quotient_map_of_isClopen_range hj hr x x

variable {S : Type} [TopologicalSpace S]

/-- A component of a closed surface is open and closed. -/
theorem isClopen_connectedComponent_of_surface (hS : TopManifold.IsClosedManifold 2 S) (x : S) :
    IsClopen (connectedComponent x) := by
  have hY := Canon.hasPlaneCharts_of_manifoldInterior_eq_univ hS.toOther.interior_eq_univ
  have := hY.locallyPathConnectedSpace
  exact isClopen_connectedComponent

/-- A component of a closed orientable surface is a closed orientable surface in the sense of
the other part of the library. -/
theorem component_isClosedTopologicalManifold (hS : TopManifold.IsClosedManifold 2 S)
    (ho : Nonempty (TopManifold.Orientation 2 S)) (x : S) :
    Canon.IsClosedTopologicalManifold 2 (connectedComponent x) ∧
      Canon.IsOrientableManifold 2 (connectedComponent x) ∧
      ConnectedSpace (connectedComponent x) := by
  have hC := isClopen_connectedComponent_of_surface hS x
  have hS' := hS.toOther
  have := hS'.compactSpace
  have := hS'.t2Space
  have := hS'.secondCountable
  have hne : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  refine ⟨⟨isCompact_iff_compactSpace.1 hC.1.isCompact, inferInstance, inferInstance, ?_⟩,
    (isOrientableManifold_two_of_orientation hS ho).of_isOpenEmbedding
      hC.2.isOpenEmbedding_subtypeVal,
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent⟩
  refine eq_univ_of_forall fun z => ?_
  obtain ⟨e, he⟩ : (z : S) ∈ Canon.manifoldInterior 2 S := hS'.interior_eq_univ ▸ mem_univ _
  exact ⟨(hC.2.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, by simp [he]⟩

variable {C : Set S}

/-- A clopen piece less one of its points, inside the space less that point. -/
def componentPunctured (y : C) : C(({y}ᶜ : Set C), ({(y : S)}ᶜ : Set S)) :=
  ⟨fun z => ⟨(z : C), fun e => z.2 (Subtype.ext e)⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

/-- The point of the space of a point of the punctured piece. -/
@[simp] theorem coe_componentPunctured (y : C) (z : ({y}ᶜ : Set C)) :
    (componentPunctured y z : S) = ((z : C) : S) :=
  rfl

/-- The punctured piece has the fundamental group of the punctured space. -/
theorem bijective_map_componentPunctured (hC : IsClopen C) (y : C) (z : ({y}ᶜ : Set C)) :
    Bijective (FundamentalGroup.map (componentPunctured y) z) := by
  refine bijective_map_of_isClopen_range _ ?_ ?_ z
  · refine IsEmbedding.of_comp (componentPunctured y).continuous continuous_subtype_val ?_
    show IsEmbedding ((Subtype.val : C → S) ∘ (Subtype.val : ({y}ᶜ : Set C) → C))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · have : range (componentPunctured y) = Subtype.val ⁻¹' C := by
      ext w
      refine ⟨?_, fun hw => ⟨⟨⟨w, hw⟩, fun e => w.2 (congrArg Subtype.val e)⟩, Subtype.ext rfl⟩⟩
      rintro ⟨v, rfl⟩
      exact v.1.2
    rw [this]
    exact hC.preimage continuous_subtype_val

end Export

end
