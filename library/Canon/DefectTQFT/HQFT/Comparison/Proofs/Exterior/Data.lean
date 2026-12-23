/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.Exterior.GraphBody
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Exteriors of the graphs of fillings

An exterior of the graph of a filling is an X-cobordism onto the surface of the filling with a
homeomorphism onto the manifold less the interior of the thickened graph.  The homeomorphism need
not be smooth, as the thickened graph has edges; it preserves orientation at a smooth point of
every component, and away from the graph the map of the cobordism is homotopic to that of the
filling relative to the surface.

## Main definitions

* `FurtherProofs.HQFTComparison.ExteriorData`: exteriors.
* `FurtherProofs.HQFTComparison.ExteriorData.endHomeomorph`: the incoming end is the frontier of
  the thickened graph.
-/

open Set Topology CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT HQFTExterior
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The points of a space that a map sends off the graph of a filling. -/
def supportFree {Y : Type} (P : Filling S φ) (f : Y → P.bare.W) : Set Y :=
  f ⁻¹' P.graph.supportᶜ

/-- The map of a filling after a map into its manifold, where that misses the graph. -/
def pulledMap {Y : Type} [TopologicalSpace Y] (P : Filling S φ) (f : C(Y, P.bare.W)) :
    C(supportFree P f, X) :=
  P.map.comp ⟨fun y => ⟨f y.1, y.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- An exterior of the graph of a filling. -/
structure ExteriorData (P : Filling S φ) where
  /-- The cobordism from the boundary of the thickened graph to the surface. -/
  cob : XCobordism.{0} X x 2
  /-- The outgoing end is the surface of the filling. -/
  toSurface : cob.xBase₁.XHomeomorph P.surface
  /-- The map onto the complement of the interior of the thickened graph. -/
  place : C(cob.W, P.bare.W)
  isClosedEmbedding : IsClosedEmbedding place
  range_eq : range place = (interior (graphBody P.graph))ᶜ
  apply_incl₁ : ∀ m, place (cob.incl₁ m) = P.bare.incl₁ (toSurface.toDiffeomorph m)
  image_incl₀ : place '' range cob.incl₀ = frontier (graphBody P.graph)
  orientation_eq : ∀ w, ∃ w' ∈ connectedComponent w, (𝓡∂ (2 + 1)).IsInteriorPoint w' ∧
    (∀ᶠ y in 𝓝 w', ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ place y) ∧
    cob.orientation.toOrientation.PreservesAt P.bare.orientation.toOrientation place w'
  charMap_homotopic : (cob.charMap.restrict (supportFree P place)).HomotopicRel
    (pulledMap P place) (Subtype.val ⁻¹' range cob.incl₁)

namespace ExteriorData

variable {P : Filling S φ} (D : ExteriorData P)

/-- The incoming end maps into the frontier of the thickened graph. -/
theorem place_incl₀_mem (m : D.cob.base₀.M) :
    D.place (D.cob.incl₀ m) ∈ frontier (graphBody P.graph) :=
  D.image_incl₀ ▸ mem_image_of_mem _ (mem_range_self m)

/-- The incoming end is the frontier of the thickened graph. -/
def endHomeomorph : D.cob.base₀.M ≃ₜ frontier (graphBody P.graph) :=
  (show Continuous (Equiv.ofBijective (fun m => (⟨D.place (D.cob.incl₀ m), D.place_incl₀_mem m⟩ :
      frontier (graphBody P.graph)))
      ⟨fun a b h => D.cob.isClosedEmbedding₀.injective
          (D.isClosedEmbedding.injective (congrArg Subtype.val h)),
        fun ⟨q, hq⟩ => by
          obtain ⟨_, ⟨m, rfl⟩, hm⟩ := D.image_incl₀.symm ▸ hq
          exact ⟨m, Subtype.ext hm⟩⟩) from
    (D.place.continuous.comp D.cob.isClosedEmbedding₀.continuous).subtype_mk _
    ).homeoOfEquivCompactToT2

end ExteriorData

end FurtherProofs.HQFTComparison

end
