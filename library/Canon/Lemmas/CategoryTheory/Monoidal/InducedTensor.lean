import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Tensor products of induced categories

A family `o : B → A` of objects of a monoidal category that is closed under tensor products, up to
chosen isomorphisms, has the monoidal structure of `A` on its induced category.  If `A` is braided
or symmetric, so is the induced category.
-/

open CategoryTheory MonoidalCategory

universe v u w

namespace CategoryTheory.InducedCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {B : Type w}

/-- A product and a unit on the index type of a family `o` of objects of a monoidal category, which
are the tensor product and the unit of the objects up to chosen isomorphisms. -/
structure TensorData (o : B → A) where
  /-- The product of two indices. -/
  tensor : B → B → B
  /-- The index of the unit. -/
  unit : B
  /-- The object of a product is the tensor product of the objects. -/
  tensorIso (b c : B) : o b ⊗ o c ≅ o (tensor b c)
  /-- The object of the unit is the unit. -/
  unitIso : 𝟙_ A ≅ o unit

namespace TensorData

variable {o : B → A} (d : TensorData o)

/-- The tensor product of the induced category. -/
@[instance_reducible, simps]
def toStruct : MonoidalCategoryStruct (InducedCategory A o) where
  tensorObj := d.tensor
  tensorUnit := d.unit
  tensorHom f g := homMk ((d.tensorIso _ _).inv ≫ (f.hom ⊗ₘ g.hom) ≫ (d.tensorIso _ _).hom)
  whiskerLeft b _ _ f := homMk ((d.tensorIso _ _).inv ≫ (o b ◁ f.hom) ≫ (d.tensorIso _ _).hom)
  whiskerRight f b := homMk ((d.tensorIso _ _).inv ≫ (f.hom ▷ o b) ≫ (d.tensorIso _ _).hom)
  associator b c e := isoMk (((d.tensorIso _ _).symm ≪≫ ((d.tensorIso _ _).symm ⊗ᵢ .refl _)) ≪≫
    α_ (o b) (o c) (o e) ≪≫ ((.refl _ ⊗ᵢ d.tensorIso _ _) ≪≫ d.tensorIso _ _))
  leftUnitor b := isoMk (((d.tensorIso _ _).symm ≪≫ (d.unitIso.symm ⊗ᵢ .refl _)) ≪≫ λ_ (o b))
  rightUnitor b := isoMk (((d.tensorIso _ _).symm ≪≫ (.refl _ ⊗ᵢ d.unitIso.symm)) ≪≫ ρ_ (o b))

/-- The inclusion keeps the tensor product. -/
def inducing : letI := d.toStruct; Monoidal.InducingFunctorData (inducedFunctor o) :=
  letI := d.toStruct
  { μIso := d.tensorIso
    εIso := d.unitIso
    whiskerLeft_eq := fun _ _ _ _ => rfl
    whiskerRight_eq := fun _ _ => rfl
    tensorHom_eq := fun _ _ => rfl
    associator_eq := fun _ _ _ => rfl
    leftUnitor_eq := fun _ => rfl
    rightUnitor_eq := fun _ => rfl }

/-- The monoidal structure of the induced category. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory (InducedCategory A o) :=
  letI := d.toStruct
  Monoidal.induced (inducedFunctor o) d.inducing

/-- The inclusion is monoidal. -/
@[instance_reducible]
def monoidalInducedFunctor : letI := d.monoidalCategory; (inducedFunctor o).Monoidal :=
  letI := d.toStruct
  Monoidal.fromInducedMonoidal (inducedFunctor o) d.inducing

/-- The braiding of the induced category. -/
@[instance_reducible]
def braidedCategory [BraidedCategory A] :
    letI := d.monoidalCategory
    BraidedCategory (InducedCategory A o) :=
  letI := d.monoidalCategory
  letI := d.monoidalInducedFunctor
  .ofFaithful (inducedFunctor o)
    (fun b c => isoMk ((d.tensorIso _ _).symm ≪≫ β_ (o b) (o c) ≪≫ d.tensorIso _ _))
    fun b c => (d.tensorIso b c).hom_inv_id_assoc _

/-- The induced category of a symmetric monoidal category is symmetric. -/
@[instance_reducible]
def symmetricCategory [SymmetricCategory A] :
    letI := d.monoidalCategory
    SymmetricCategory (InducedCategory A o) :=
  letI := d.monoidalCategory
  letI := d.monoidalInducedFunctor
  letI := d.braidedCategory
  letI : (inducedFunctor o).Braided :=
    { braided := fun b c => (d.tensorIso b c).hom_inv_id_assoc _ }
  .ofFaithful (inducedFunctor o)

end TensorData

end CategoryTheory.InducedCategory
