/-
The fragments of the ribbon graph of a decomposed world sheet.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The fragments of the ribbon graph of a world sheet

For a Frobenius object `A` the ribbon graph of Fuchs, Runkel and Schweigert is assembled from few
coupons: on every inner edge of the decomposition two incoming `A`-ribbons meet, at every trivalent
inner vertex three of them start, at every trivalent vertex on the boundary one starts from the
ribbon of the boundary module, and an `A`-ribbon entering a bulk field is supplied by a pair of
outgoing ones.  This file defines the morphisms which colour these coupons.

## Main definitions

* `DefectTQFT.FRS.edgeMorphism A`: the coupon in the middle of an inner edge.
* `DefectTQFT.FRS.pairMorphism A`: two outgoing ribbons.
* `DefectTQFT.FRS.vertexMorphism A`: the coupon at an inner trivalent vertex.
* `DefectTQFT.FRS.boundaryVertexMorphism A M`: the coupon at a trivalent boundary vertex.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The morphism `ε ∘ m : A ⊗ A ⟶ 𝟙` which joins two incoming `A`-ribbons in the middle of an
inner edge of a decomposed world sheet.  It is the map `A ⟶ A^∨` of the source with its outgoing
end bent down.

See more: frs-tft-construction-rcft p.75 ; frs-tft-construction-rcft p.76
Convention: written without duals: both ribbons point into the coupon and are read from left to right; for a symmetric algebra either map `A ⟶ A^∨` gives this pairing. -/
def edgeMorphism : A ⊗ A ⟶ 𝟙_ C :=
  μ[A] ≫ ε[A]

/-- The morphism `Δ ∘ η : 𝟙 ⟶ A ⊗ A`, a pair of outgoing `A`-ribbons, as drawn beside a bulk
field insertion.

See more: ffrs-tft-construction-rcft p.55 -/
def pairMorphism : 𝟙_ C ⟶ A ⊗ A :=
  η[A] ≫ Δ[A]

/-- The morphism `(id ⊗ Δ) ∘ Δ ∘ η : 𝟙 ⟶ A ⊗ (A ⊗ A)` which joins the three outgoing
`A`-ribbons at an inner trivalent vertex.  It is the map `Δ ∘ Φ⁻¹ : A^∨ ⟶ A ⊗ A` of the source
with its incoming end bent up.

See more: frs-tft-construction-rcft p.76 ; ffrs-tft-construction-rcft p.54
Convention: written without duals, the three ribbons read from left to right and bracketed to the right. -/
def vertexMorphism : 𝟙_ C ⟶ A ⊗ A ⊗ A :=
  pairMorphism A ≫ A ◁ Δ[A]

/-- The morphism `(id ⊗ ρ) ∘ ((Δ ∘ η) ⊗ id) : M ⟶ A ⊗ M` at a trivalent vertex on a boundary
segment labelled by the left module `(M, ρ)`.

See more: frs-tft-construction-rcft p.76 -/
def boundaryVertexMorphism (M : C) [ModObj A M] : M ⟶ A ⊗ M :=
  (λ_ M).inv ≫ pairMorphism A ▷ M ≫ (α_ A A M).hom ≫ A ◁ (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M)

end DefectTQFT.FRS
