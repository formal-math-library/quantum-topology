import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Idempotents.Basic

namespace SimplicialReplacementWidening

open CategoryTheory

/-- The instance: over `C = Type` (semisimplicial sets) the simplicial replacement is defined
and is left adjoint to restriction along `Δ_s ↪ Δ`. -/
theorem simplicialReplacement_type_adjunction :
    Nonempty (SemiSimplicialObject.simplicialReplacement (Type) ⊣
      SemiSimplicialObject.restriction (Type)) :=
  ⟨Functor.lanAdjunction _ _⟩

/-- The dropped hypothesis fails at that instance: `Type` admits no preadditive structure (a
zero map `PUnit → PEmpty` would be a point of `PEmpty`), so it is not an additive category. -/
theorem isEmpty_preadditive_type : IsEmpty (Preadditive (Type)) :=
  ⟨fun P => by
    let := P
    exact PEmpty.elim ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit)⟩

/-- The printed case back: over the additive, idempotent complete category of abelian groups
the simplicial replacement is defined as well and is left adjoint to restriction. -/
theorem simplicialReplacement_addCommGrp_adjunction :
    Nonempty (Preadditive AddCommGrpCat.{0}) ∧ Limits.HasFiniteBiproducts AddCommGrpCat.{0} ∧
    IsIdempotentComplete AddCommGrpCat.{0} ∧
    Nonempty (SemiSimplicialObject.simplicialReplacement AddCommGrpCat.{0} ⊣
      SemiSimplicialObject.restriction AddCommGrpCat.{0}) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, ⟨Functor.lanAdjunction _ _⟩⟩

end SimplicialReplacementWidening
