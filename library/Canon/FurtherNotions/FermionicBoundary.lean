import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder

/-!
# Fermionic strongly fusion 2-categories

A topological order with emergent fermions has boundaries at which the unit and one fermion are the
only point particles.  The operators of such a boundary form a fermionic strongly fusion 2-category.

## Main definitions

* `FurtherNotions.FermionicFusionTwoCategory`: fermionic strongly fusion 2-categories.
-/

open CategoryTheory Bicategory HigherFusion

namespace FurtherNotions

/-- A **fermionic strongly fusion 2-category**: a fusion 2-category `C` over `ℂ` whose category `ΩC`
of endomorphisms of the unit object is the braided category of super vector spaces.

See more: dhjnppry-classification-fusion-2 p.59
Convention: super vector spaces are the representations of the supergroup `(ℤ/2, 1)`, with the signed flip; objects and 1-morphisms in `Type 1`, 2-morphisms in `Type` (no class is lost). -/
structure FermionicFusionTwoCategory where
  /-- The objects. -/
  carrier : Type 1
  /-- The 2-category. -/
  [bicategory : Bicategory.{0, 1} carrier]
  /-- The 2-morphisms add up. -/
  [preadditive : ∀ a b : carrier, Preadditive (a ⟶ b)]
  /-- The 2-morphisms form complex vector spaces. -/
  [linear : ∀ a b : carrier, Linear ℂ (a ⟶ b)]
  /-- The tensor product. -/
  monoidal : MonoidalBicategory carrier
  /-- It is a fusion 2-category. -/
  isFusionTwoCategory : IsFusionTwoCategory ℂ monoidal
  /-- The endomorphisms of the unit object are the super vector spaces. -/
  hasPointParticles : HasPointParticles ℂ monoidal FiniteSupergroup.fermionParity

namespace FermionicFusionTwoCategory

instance (C : FermionicFusionTwoCategory) : Bicategory.{0, 1} C.carrier := C.bicategory

instance (C : FermionicFusionTwoCategory) (a b : C.carrier) : Preadditive (a ⟶ b) :=
  C.preadditive a b

instance (C : FermionicFusionTwoCategory) (a b : C.carrier) : Linear ℂ (a ⟶ b) := C.linear a b

end FermionicFusionTwoCategory

end FurtherNotions
