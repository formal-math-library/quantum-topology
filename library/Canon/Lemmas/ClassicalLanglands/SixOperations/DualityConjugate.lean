import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Equivalence

/-!
# Adjunctions conjugated by a duality

A duality of a category is a contravariant endofunctor whose square is the identity. Conjugating
an adjunction `F ⊣ G` by dualities exchanges the sides: `D G D ⊣ D F D`. With `F` a direct image
and `G` an extraordinary inverse image this turns one of the two adjunctions of the six
operations into the other, and identifies a left adjoint that commutes with the dualities.

## Main results

* `CategoryTheory.Adjunction.conjugateByDuality`: `D G D ⊣ D F D`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- A contravariant endofunctor with square isomorphic to the identity gives an equivalence of a
category with its opposite. -/
noncomputable def Functor.dualityEquivalence (D : Aᵒᵖ ⥤ A) (e : 𝟭 A ≅ D.rightOp ⋙ D) :
    A ≌ Aᵒᵖ :=
  CategoryTheory.Equivalence.mk D.rightOp D e
    (NatIso.ofComponents (fun X => (e.app X.unop).op) fun f => Quiver.Hom.unop_inj <| by
      simpa using (e.hom.naturality f.unop).symm)

/-- Conjugating an adjunction by dualities exchanges left and right: if `F ⊣ G` then
`D G D ⊣ D F D`. -/
noncomputable def Adjunction.conjugateByDuality {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (DA : Aᵒᵖ ⥤ A) (DB : Bᵒᵖ ⥤ B) (eA : 𝟭 A ≅ DA.rightOp ⋙ DA) (eB : 𝟭 B ≅ DB.rightOp ⋙ DB) :
    DB.rightOp ⋙ G.op ⋙ DA ⊣ DA.rightOp ⋙ F.op ⋙ DB :=
  ((DB.dualityEquivalence eB).toAdjunction.comp
      (adj.op.comp (DA.dualityEquivalence eA).symm.toAdjunction)).ofNatIsoRight
    (Functor.associator _ _ _)

end CategoryTheory
