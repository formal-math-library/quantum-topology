import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.EssentialImage
import Canon.Lemmas.ComplementaryLemmas.Spectral.TypePresentation

/-!
# The commutative algebras of the category of types with functions and subsets

The commutative algebras of the category of types with functions and subsets are the finite
families of types. So they present the opposite of the category of types, with its coproduct.

## Main definitions

* `ComplementaryLemmas.SubsetGrid.familyEquiv`
* `ComplementaryLemmas.SubsetGrid.typePresentation`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits

namespace ComplementaryLemmas

namespace SubsetGrid

/-- The family of types of an algebra. -/
def family (S : ColumnAlgebra proj) : TypeFamily :=
  (exists_iso_constantAlgebra S).choose

/-- Every algebra is its family of types. -/
def familyIso (S : ColumnAlgebra proj) : constantAlgebra.obj (family S) ≅ S :=
  (exists_iso_constantAlgebra S).choose_spec.choose

/-- The isomorphism lies over an identity. -/
theorem isHomLift_familyIso (S : ColumnAlgebra proj) :
    (ColumnAlgebra.proj proj).IsHomLift (𝟙 ((ColumnAlgebra.proj proj).obj S)) (familyIso S).hom :=
  (exists_iso_constantAlgebra S).choose_spec.choose_spec

/-- The family of types of an algebra, as a functor. -/
abbrev families : ColumnAlgebra proj ⥤ TypeFamily where
  obj := family
  map f := constantAlgebra.preimage ((familyIso _).hom ≫ f ≫ (familyIso _).inv)
  map_id S := constantAlgebra.map_injective (by simp)
  map_comp f g := constantAlgebra.map_injective (by simp)

/-- The family of a map of algebras, as a map of algebras. -/
theorem constantAlgebra_map_families {S T : ColumnAlgebra proj} (f : S ⟶ T) :
    constantAlgebra.map (families.map f) = (familyIso S).hom ≫ f ≫ (familyIso T).inv :=
  constantAlgebra.map_preimage _

/-- The family of a map of algebras lies over its map of columns. -/
theorem isHomLift_map_families {S T : ColumnAlgebra proj} (f : S ⟶ T) :
    (ColumnAlgebra.proj proj).IsHomLift ((ColumnAlgebra.proj proj).map f)
      (constantAlgebra.map (families.map f)) := by
  have := isHomLift_familyIso S
  have := isHomLift_familyIso T
  rw [constantAlgebra_map_families]
  infer_instance

/-- The family of an algebra lies over its column. -/
theorem families_proj : families ⋙ TypeFamily.proj = ColumnAlgebra.proj proj :=
  ColumnAlgebra.comp_eq_of_isHomLift _ _ fun f =>
    have := isHomLift_map_families f
    IsHomLift.of_fac (constantAlgebra ⋙ ColumnAlgebra.proj proj) _ (families.map f)
      (IsHomLift.domain_eq (ColumnAlgebra.proj proj) ((ColumnAlgebra.proj proj).map f)
        (constantAlgebra.map (families.map f)))
      (IsHomLift.codomain_eq (ColumnAlgebra.proj proj) ((ColumnAlgebra.proj proj).map f)
        (constantAlgebra.map (families.map f)))
      (IsHomLift.fac (ColumnAlgebra.proj proj) ((ColumnAlgebra.proj proj).map f)
        (constantAlgebra.map (families.map f)))

/-- The commutative algebras are the finite families of types. -/
def familyEquiv : TypeFamily ≌ ColumnAlgebra proj :=
  .mk constantAlgebra families
    (NatIso.ofComponents (fun A => constantAlgebra.preimageIso (familyIso _).symm) fun f =>
      constantAlgebra.map_injective (by simp))
    (NatIso.ofComponents familyIso fun f => by
      rw [Functor.comp_map, constantAlgebra_map_families, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl)

/-- The commutative algebras of types with functions and subsets present the opposite of the
category of types, with its coproduct. -/
def typePresentation : TypePresentation (commAlgebraFamilyProj presentation) where
  tuples := AsSmall.{1} (ColumnAlgebra proj)
  length := AsSmall.down ⋙ ColumnAlgebra.proj proj ⋙ AsSmall.up.op
  equiv := AsSmall.equiv.symm.trans (familyEquiv.trans AsSmall.equiv)
  functor_length := rfl
  inverse_overFin := congrArg (fun P : ColumnAlgebra proj ⥤ FinBasedSet.Skelᵒᵖ =>
    AsSmall.down ⋙ P ⋙ AsSmall.up.op) families_proj
  iso := asIso (ColumnAlgebra.toFamily proj)
  iso_hom := ColumnAlgebra.toFamily_proj proj

end SubsetGrid

end ComplementaryLemmas

end
