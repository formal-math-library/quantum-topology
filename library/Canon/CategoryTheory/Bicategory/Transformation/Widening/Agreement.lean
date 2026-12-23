import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.Fin.Basic

universe w₂ w₃ w₄ v₂ v₃ v₄ u₂ u₃ u₄

namespace CategoryTheory.Pseudofunctor.StrongTrans

open CategoryTheory Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {C : Type u₃} [Bicategory.{w₃, v₃} C]
  {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- The inverse of the structure 2-isomorphism of the post-whiskering `Hσ` at `f : a ⟶ b` is the
printed `(φ^H)⁻¹ ∘ H(σ_f) ∘ φ^H`: first the printed `φ^H` (the inverse of `H.mapComp`) at
`σ_a` and `G' f`, then `H` applied to the printed `σ_f` (the inverse of `σ.naturality f`), then
the inverse of the printed `φ^H` (the forward `H.mapComp`) at `G f` and `σ_b`. -/
theorem postWhisker_naturality_inv {G G' : B ⥤ᵖ C} (σ : G ⟶ G') (H : C ⥤ᵖ D) {a b : B}
    (f : a ⟶ b) :
    ((postWhisker σ H).naturality f).inv =
      (H.mapComp (σ.app a) (G'.map f)).inv ≫ H.map₂ (σ.naturality f).inv ≫
        (H.mapComp (G.map f) (σ.app b)).hom := by
  change ((H.mapComp (σ.app a) (G'.map f)).inv ≫ H.map₂ (σ.naturality f).inv) ≫
    (H.mapComp (G.map f) (σ.app b)).hom = _
  exact Category.assoc _ _ _

end CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.Sanity

open CategoryTheory Bicategory

/-- Characterisation (`bicat`): a morphism of `Bicat` from the locally discrete bicategory on one
object to the locally discrete bicategory of the group of order two carries each identity
1-cell to a 1-cell isomorphic to the identity of the image object, by its unit constraint. A
bare map on objects, 1-cells and 2-cells may send that identity to the non-trivial element.
Catalogue: qt-con-category-of-bicategories-and-homomorphisms. -/
theorem bicat_hom_map_id_iso :
    ∀ F : Bicat.of (LocallyDiscrete (Discrete PUnit.{1})) ⟶
        Bicat.of (LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))),
      ∀ a, Nonempty (F.map (𝟙 a) ≅ 𝟙 (F.obj a)) :=
  fun F a => ⟨F.mapId a⟩

section SameUniverse

universe w v u

variable {A' B' C' D' : Type u} [Bicategory.{w, v} A'] [Bicategory.{w, v} B']
  [Bicategory.{w, v} C'] [Bicategory.{w, v} D']

/-- Characterisation (`bicat`): in the category `Bicat`, the composite of `F` and `G` is the
homomorphism `F.comp G` (the source's `G ∘ F`) and the identity of a bicategory is its identity
homomorphism.
Catalogue: qt-con-category-of-bicategories-and-homomorphisms. -/
theorem bicat_comp_id (F : A' ⥤ᵖ B') (G : B' ⥤ᵖ C') :
    (@CategoryStruct.comp Bicat.{w, v, u} _ (Bicat.of A') (Bicat.of B') (Bicat.of C') F G =
      F.comp G) ∧
    (@CategoryStruct.id Bicat.{w, v, u} _ (Bicat.of A') = Pseudofunctor.id A') :=
  ⟨rfl, rfl⟩

end SameUniverse

end CategoryTheory.Pseudofunctor.Sanity
