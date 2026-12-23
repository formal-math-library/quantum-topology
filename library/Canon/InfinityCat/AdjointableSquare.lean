import Canon.InfinityCat.Adjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjointable squares of infinity-categories

A square of functors of quasicategories that commutes up to an invertible natural transformation
is left adjointable when its two horizontal functors have left adjoints and the mate of the
transformation is invertible; it is right adjointable when they have right adjoints and the mate
of the inverse transformation is invertible.  The natural transformations and the adjunctions are
those of the homotopy 2-category of quasicategories.

## Main definitions

* `InfinityCat.IsLeftAdjointable α`: the square of `α` is left adjointable.
* `InfinityCat.IsRightAdjointable α`: the square of `α` is right adjointable.
-/

universe u

open CategoryTheory

namespace InfinityCat

variable {C D C' D' : SSet.QCat.{u}} {G : C ⟶ D} {U : C ⟶ C'} {V : D ⟶ D'} {G' : C' ⟶ D'}

attribute [local instance] CategoryTheory.Bicategory.homCategory

/-- A square of quasicategories with horizontal functors `G : C ⟶ D` and `G' : C' ⟶ D'` and
vertical functors `U : C ⟶ C'` and `V : D ⟶ D'`, commuting up to the invertible transformation
`α : G ≫ V ≅ U ≫ G'`, is *left adjointable* if `G` and `G'` have left adjoints `F` and `F'` and
the mate `V ≫ F' ⟶ F ≫ U` of `α` is invertible.  The mate is the unit of `F ⊣ G`, then `α`,
then the counit of `F' ⊣ G'`, each whiskered.

See more: lurie-ha p.697 ; lurie-ha p.698
Convention: functors are composed in the order of application, transformations and adjunctions are taken in the homotopy 2-category of quasicategories, and invertibility there is that of a natural equivalence. -/
def IsLeftAdjointable (α : G ≫ V ≅ U ≫ G') : Prop :=
  ∃ (F : D ⟶ C) (F' : D' ⟶ C') (adj : Bicategory.Adjunction F G)
    (adj' : Bicategory.Adjunction F' G'),
    IsIso ((Bicategory.mateEquiv adj adj').symm α.hom)

/-- A square of quasicategories with horizontal functors `G : C ⟶ D` and `G' : C' ⟶ D'` and
vertical functors `U : C ⟶ C'` and `V : D ⟶ D'`, commuting up to the invertible transformation
`α : G ≫ V ≅ U ≫ G'`, is *right adjointable* if `G` and `G'` have right adjoints `H` and `H'` and
the mate `H ≫ U ⟶ V ≫ H'` of the inverse of `α` is invertible.

See more: lurie-ha p.697 ; lurie-ha p.698
Convention: functors are composed in the order of application, transformations and adjunctions are taken in the homotopy 2-category of quasicategories, and invertibility there is that of a natural equivalence. -/
def IsRightAdjointable (α : G ≫ V ≅ U ≫ G') : Prop :=
  ∃ (H : D ⟶ C) (H' : D' ⟶ C') (adj : Bicategory.Adjunction G H)
    (adj' : Bicategory.Adjunction G' H'),
    IsIso (Bicategory.mateEquiv adj adj' α.inv)

end InfinityCat
