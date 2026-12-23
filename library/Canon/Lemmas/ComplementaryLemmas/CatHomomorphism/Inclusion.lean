/-
Braided functors to the category of categories as symmetric monoidal homomorphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.CatHomomorphism.Strict
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon

/-!
# From braided functors to symmetric monoidal homomorphisms

The category `Cat` of categories and functors is symmetric monoidal for the product of categories,
and so is the bicategory `Cat`.  The inclusion of the first in the second is a symmetric monoidal
homomorphism, so a braided functor `Z : D ⥤ Cat` from a symmetric monoidal category is a symmetric
monoidal homomorphism from `D` to the bicategory of categories.

* `ComplementaryLemmas.CatHomomorphism.inclusionHom`: the inclusion.
* `ComplementaryLemmas.CatHomomorphism.ofBraided Z`: the homomorphism of a braided functor `Z`.
-/

universe v₁ u₁ v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.CatHomomorphism

open CatCartesian TensorComparison

/-- The inclusion of the category of categories in the bicategory of categories. -/
def inclusion : LocallyDiscrete Cat.{v, u} ⥤ᵖ Cat.{v, u} where
  obj := LocallyDiscrete.as
  map := Discrete.as
  map₂ η := eqToHom (congrArg Discrete.as (LocallyDiscrete.eq_of_hom η))
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_comp _ _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_whisker_left _ _ _ _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_whisker_right _ _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_associator _ _ _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_left_unitor _ := Cat.Hom₂.eq_of_isEqToHom _ _
  map₂_right_unitor _ := Cat.Hom₂.eq_of_isEqToHom _ _

/-- The inclusion is strict. -/
instance : IsStrict inclusion.{v, u} where
  map₂ η := .of_eq (congrArg Discrete.as (LocallyDiscrete.eq_of_hom η))
  mapId _ := .refl_hom _
  mapComp _ _ := .refl_hom _

/-- The product of categories after the inclusion, the source of `χ`. -/
abbrev chiSource : LocallyDiscrete Cat.{v, u} × LocallyDiscrete Cat.{v, u} ⥤ᵖ Cat.{v, u} :=
  (inclusion.prod inclusion).comp tensorAssociator.tensor

/-- The inclusion after the product of categories, the target of `χ`. -/
abbrev chiTarget : LocallyDiscrete Cat.{v, u} × LocallyDiscrete Cat.{v, u} ⥤ᵖ Cat.{v, u} :=
  (LocallyDiscrete.tensorAssociator Cat.{v, u}).tensor.comp inclusion

/-- The source of `χ` is a strict homomorphism. -/
instance : IsStrict chiSource.{v, u} where
  map₂ η := .prod (inclusion.map₂ η.1) (inclusion.map₂ η.2)
  mapId _ := ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩
  mapComp _ _ := ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The target of `χ` is a strict homomorphism. -/
instance : IsStrict chiTarget.{v, u} where
  map₂ η := inferInstanceAs
    (inclusion.map₂ ((LocallyDiscrete.tensorAssociator Cat.{v, u}).tensor.map₂ η)).IsEqToHom
  mapId _ := ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩
  mapComp _ _ := ⟨fun _ => ⟨rfl, Category.id_comp _⟩⟩

/-- The comparison `χ` of the inclusion: the tensor products of the category `Cat` and of the
bicategory `Cat` are the same product of categories. -/
def chiHom : chiSource.{v, u} ⟶ chiTarget.{v, u} where
  app X := 𝟙 (prodObj X.1.as X.2.as)
  naturality _ := Iso.refl _
  naturality_naturality _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_id _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Cat.Hom₂.eq_of_isEqToHom _ _

/-- The comparison `χ` of the inclusion, backwards. -/
def chiInv : chiTarget.{v, u} ⟶ chiSource.{v, u} where
  app X := 𝟙 (prodObj X.1.as X.2.as)
  naturality _ := Iso.refl _
  naturality_naturality _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_id _ := Cat.Hom₂.eq_of_isEqToHom _ _
  naturality_comp _ _ := Cat.Hom₂.eq_of_isEqToHom _ _

/-- The comparison `χ` of the inclusion is natural on the nose. -/
instance {X Y : LocallyDiscrete Cat.{v, u} × LocallyDiscrete Cat.{v, u}} (f : X ⟶ Y) :
    (chiHom.naturality f).hom.IsEqToHom :=
  .refl_hom _

/-- The comparison `χ` of the inclusion is natural on the nose, backwards too. -/
instance {X Y : LocallyDiscrete Cat.{v, u} × LocallyDiscrete Cat.{v, u}} (f : X ⟶ Y) :
    (chiInv.naturality f).hom.IsEqToHom :=
  .refl_hom _

/-- The comparison `χ` of the inclusion as an adjoint equivalence. -/
@[simps! hom]
def chi : Bicategory.Equivalence chiSource.{v, u} chiTarget.{v, u} :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := chiHom) (g := chiInv)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => Cat.Hom₂.eq_of_isEqToHom _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => Cat.Hom₂.eq_of_isEqToHom _ _)

/-- The inclusion of the category of categories in the bicategory of categories, as a symmetric
monoidal homomorphism for the product of categories: all its cells are identities. -/
def inclusionHom : SymmetricMonoidalHomomorphism (LocallyDiscrete.symMonBicat Cat.{v, u})
    symMonBicat.{v, u} :=
  have : IsStrict (M := (LocallyDiscrete.symMonBicat Cat.{v, u}).carrier) inclusion :=
    inferInstanceAs (IsStrict inclusion.{v, u})
  have {X Y : (LocallyDiscrete.symMonBicat Cat.{v, u}).carrier ×
      (LocallyDiscrete.symMonBicat Cat.{v, u}).carrier} (f : X ⟶ Y) :
      Cat.Hom₂.IsEqToHom (chi.hom.naturality f).hom := .refl_hom _
  ofCells (M := LocallyDiscrete.symMonBicat Cat.{v, u}) inclusion chi
    (Bicategory.Equivalence.id Cat.chosenTerminal.{v, u}) (fun _ _ _ => Iso.refl _)
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)

/-- The inclusion is a strict symmetric monoidal homomorphism. -/
instance : IsStrictHom inclusionHom.{v, u} where
  toIsStrict := inferInstanceAs (IsStrict inclusion.{v, u})
  χ _ := Cat.Hom₂.IsEqToHom.refl_hom _
  ω _ _ _ := Cat.Hom₂.IsEqToHom.refl_hom _
  γ _ := Cat.Hom₂.IsEqToHom.refl_hom _
  δ _ := Cat.Hom₂.IsEqToHom.refl_hom _
  u _ _ := Cat.Hom₂.IsEqToHom.refl_hom _

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [SymmetricCategory D]

/-- The symmetric monoidal homomorphism to the bicategory of categories of a braided functor `Z`
from a symmetric monoidal category to the category of categories: it has the categories `Z X` as
values, the functors `Z f`, and the comparisons `Z X × Z Y ⥤ Z (X ⊗ Y)` of `Z`. -/
def ofBraided (Z : D ⥤ Cat.{v, u}) [Z.Braided] :
    SymmetricMonoidalHomomorphism (LocallyDiscrete.symMonBicat D) symMonBicat.{v, u} :=
  (LocallyDiscrete.symmetricMonoidalHomomorphism Z).comp inclusionHom

/-- The symmetric monoidal homomorphism of a braided functor to categories is strict. -/
instance (Z : D ⥤ Cat.{v, u}) [Z.Braided] : IsStrictHom (ofBraided Z) :=
  inferInstanceAs (IsStrictHom ((LocallyDiscrete.symmetricMonoidalHomomorphism Z).comp _))

end ComplementaryLemmas.CatHomomorphism
