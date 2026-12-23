/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.UnitRow
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedFilling

/-!
# Graphs containing the graph of a filling

A refinement of a filling is a larger coloured graph in the same manifold, with a map on its
complement that extends to that of the filling, whose further part is coloured by the unit object
and by identities.  It does not change the surgery formula.

## Main definitions

* `ShortProofs.SurgeryHQFT.Refinement`: refinements.
* `ShortProofs.SurgeryHQFT.Refinement.toExtended`: the refined extended filling.
* `ShortProofs.SurgeryHQFT.Refinement.surfaceIso`: its surface is that of the filling.
* `ShortProofs.SurgeryHQFT.Refinement.refl`: every filling refines itself.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open AlgebraicTopology
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A **refinement** of a filling: a coloured graph in its manifold into which the graph of the
filling maps by the identity, with colours `𝟙` of degree `1` and identities outside the image. -/
structure Refinement (P : Filling S φ) where
  /-- The larger graph. -/
  graph : RibbonGraph P.bare.toCobordism
  /-- The map on its complement. -/
  map : C(↥graph.supportᶜ, X)
  map_basepoint : ∀ p ∈ P.bare.base₁.basepoints,
    ∀ h : P.bare.incl₁ p ∈ graph.supportᶜ, map ⟨P.bare.incl₁ p, h⟩ = x
  /-- Its colouring. -/
  colouring : Colouring S φ graph map
  /-- The graph of the filling is a part of it. -/
  image : P.GraphImage ⟨P.bare, P.isEmpty₀, graph, map, map_basepoint, colouring⟩ id
  degree_eq_one : ∀ a : graph.Arc, a.1 ∉ range image.index → colouring.degree a = 1
  hom_eq_unit : ∀ c ∉ range image.index,
    ∃ (h : ∀ a ∈ colouring.inputs c, colouring.colour a.2 = 𝟙_ C)
      (h' : ∀ a ∈ colouring.outputs c, colouring.colour a.2 = 𝟙_ C),
      colouring.hom c =
        (rowUnitIso S colouring.colour _ h).hom ≫ (rowUnitIso S colouring.colour _ h').inv

namespace Refinement

section

variable {P : Filling S φ} (ρ : Refinement P)

/-- The refined filling. -/
abbrev toFilling : Filling S φ :=
  ⟨P.bare, P.isEmpty₀, ρ.graph, ρ.map, ρ.map_basepoint, ρ.colouring⟩

/-- The colours outside the image of the graph of the filling are units. -/
theorem colour_eq_unit (a : ρ.graph.Arc) (ha : a.1 ∉ range ρ.image.index) :
    ρ.colouring.colour a = 𝟙_ C := by
  obtain ⟨h, -⟩ := ρ.hom_eq_unit a.1 ha
  exact h (ρ.colouring.inElem a.1 a.2, a)
    (List.mem_ofFn.2 ⟨a.2, rfl⟩)

/-- The refined map restricts to the map of the filling on the boundary. -/
theorem map_incl₁ (m : P.bare.base₁.M) :
    ρ.map ⟨P.bare.incl₁ m, ρ.toFilling.incl₁_mem m⟩ = P.map ⟨P.bare.incl₁ m, P.incl₁_mem m⟩ :=
  ρ.image.map_eq _ _ _

/-- The surface of the refined filling is that of the filling. -/
def xHomeomorph : ρ.toFilling.surface.XHomeomorph P.surface where
  toDiffeomorph := (XManifold.XHomeomorph.refl P.surface).toDiffeomorph
  isPreserving := (XManifold.XHomeomorph.refl P.surface).isPreserving
  image_basepoints := (XManifold.XHomeomorph.refl P.surface).image_basepoints
  charMap_comp m := (ρ.map_incl₁ m).symm

/-- Every filling refines itself. -/
def refl (P : Filling S φ) : Refinement P where
  graph := P.graph
  map := P.map
  map_basepoint := P.map_basepoint
  colouring := P.colouring
  image :=
    { index := id
      index_injective := Function.injective_id
      size_eq := fun _ => rfl
      perm_eq := fun _ => rfl
      coupon_eq := fun _ _ _ => rfl
      arc_eq := fun _ _ _ => rfl
      map_eq := fun _ _ _ => rfl
      arcTrack_eq := fun _ _ => rfl
      couponTrack_eq := fun _ _ => rfl
      colour_eq := fun _ => rfl
      hom_eq := fun _ => ⟨rfl, rfl, by simp⟩ }
  degree_eq_one a ha := absurd ⟨a.1, rfl⟩ ha
  hom_eq_unit c hc := absurd ⟨c, rfl⟩ hc

end

variable {P : ExtendedFilling S φ} (ρ : Refinement P.toFilling)

/-- The refined extended filling, with the Lagrangian subspace and the weight of the filling. -/
abbrev toExtended : ExtendedFilling S φ :=
  ⟨ρ.toFilling, P.lagrangian, P.isLagrangian, P.weight⟩

/-- Its surface is that of the filling. -/
def surfaceIso : ρ.toExtended.surface.Iso P.surface where
  toXHomeomorph := ρ.xHomeomorph
  map_lagrangian := (isoRefl P.surface).map_lagrangian

end Refinement

end ShortProofs.SurgeryHQFT

end
