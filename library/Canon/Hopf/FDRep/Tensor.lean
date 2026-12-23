/-
The monoidal category of finite-dimensional representations of a bialgebra over a field.
-/
import Canon.Hopf.FDRep
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tensor product of finite-dimensional representations of a bialgebra

For a bialgebra `A` over a field `k` the category `Hopf.FDRep k A` is monoidal: the tensor
product of `M` and `N` is the tensor product of the underlying vector spaces, on which `a` acts
through the coproduct (`Hopf.tensorRep`), and the unit is the ground field with the action
through the counit (`Hopf.trivialRep`). The associativity and unit isomorphisms are those of
vector spaces. The tensor product is bilinear on morphisms.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor product of two finite-dimensional representations of a bialgebra: the tensor
product of the underlying spaces with the action through the coproduct. -/
noncomputable abbrev tensor (M N : FDRep k A) : FDRep k A where
  V := M.V ⊗[k] N.V
  ρ := tensorRep M.ρ N.ρ

variable (k A) in
/-- The trivial representation of a bialgebra as an object of the category: the ground field,
with the action through the counit. -/
noncomputable abbrev trivial : FDRep k A where
  V := k
  ρ := trivialRep k A

/-- The tensor product of the linear maps under two morphisms of representations is a
homomorphism of the tensor product representations. -/
theorem tensorHom_mem {M N M' N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') :
    TensorProduct.map f.1 g.1 ∈ intertwiners (tensor M N) (tensor M' N') :=
  IsRepHom.tensor f.2 g.2

/-- The associativity isomorphism of vector spaces is a homomorphism of the threefold tensor
products of representations. -/
theorem associator_isRepHom (M N P : FDRep k A) :
    IsRepHom (tensor (tensor M N) P).ρ (tensor M (tensor N P)).ρ
      (TensorProduct.assoc k M.V N.V P.V).toLinearMap :=
  isRepHom_assoc M.ρ N.ρ P.ρ

/-- The left unit isomorphism of vector spaces is a homomorphism of representations. -/
theorem lid_isRepHom (M : FDRep k A) :
    IsRepHom (tensor (trivial k A) M).ρ M.ρ (TensorProduct.lid k M.V).toLinearMap :=
  isRepHom_lid M.ρ

/-- The right unit isomorphism of vector spaces is a homomorphism of representations. -/
theorem rid_isRepHom (M : FDRep k A) :
    IsRepHom (tensor M (trivial k A)).ρ M.ρ (TensorProduct.rid k M.V).toLinearMap :=
  isRepHom_rid M.ρ

/-- The tensor product of two morphisms of representations. -/
noncomputable def tensorHom {M N M' N' : FDRep k A} (f : M ⟶ M') (g : N ⟶ N') :
    tensor M N ⟶ tensor M' N' :=
  ⟨TensorProduct.map f.1 g.1, tensorHom_mem f g⟩

/-- The associativity isomorphism of the tensor product of representations. -/
noncomputable def associator (M N P : FDRep k A) :
    tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  isoOfLinearEquiv (TensorProduct.assoc k M.V N.V P.V) (associator_isRepHom M N P)

/-- The trivial representation is a left unit for the tensor product. -/
noncomputable def lidIso (M : FDRep k A) : tensor (trivial k A) M ≅ M :=
  isoOfLinearEquiv (TensorProduct.lid k M.V) (lid_isRepHom M)

/-- The trivial representation is a right unit for the tensor product. -/
noncomputable def ridIso (M : FDRep k A) : tensor M (trivial k A) ≅ M :=
  isoOfLinearEquiv (TensorProduct.rid k M.V) (rid_isRepHom M)

/-- The data of the monoidal structure, in the order of the fields of Mathlib's structure: the
tensor product of objects, the two whiskerings, the tensor product of morphisms, the unit
object, the associator and the two unitors. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FDRep k A) :=
  ⟨tensor, fun M _ _ f => tensorHom (𝟙 M) f, fun f N => tensorHom f (𝟙 N), tensorHom,
    trivial k A, associator, lidIso, ridIso⟩

/-- The monoidal category of finite-dimensional representations of a bialgebra `A` over `k`.
The tensor product of `M` and `N` is the tensor product of vector spaces, on which `a` acts as
the image of its coproduct, `∑ a₁ ⊗ a₂`; the unit object is `k`, on which `a` acts as the scalar
`ε a`; the tensor product of morphisms, the associativity isomorphism and the two unit
isomorphisms are those of vector spaces.

See more: egno-tensor-categories p.109
See more: habiro-bottom-tangles p.48
See more: muger-subfactors-categories-i p.54 -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory (FDRep k A) :=
  MonoidalCategory.ofTensorHom
    -- the tensor product of identities is the identity
    (fun M N => hom_ext (TensorProduct.ext rfl))
    -- the whiskerings are tensor products with identities
    (fun _ {_ _} _ => rfl) (fun _ _ => rfl)
    -- the tensor product of morphisms is compatible with composition
    (fun f₁ f₂ g₁ g₂ => hom_ext (TensorProduct.ext rfl))
    -- naturality of the associator and of the two unitors
    (fun f₁ f₂ f₃ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (fun f => hom_ext (TensorProduct.ext' fun c m => (f.1.map_smul c m).symm))
    (fun f => hom_ext (TensorProduct.ext' fun m c => (f.1.map_smul c m).symm))
    -- the pentagon and triangle identities
    (fun M N P Q => hom_ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (fun M N => hom_ext (TensorProduct.ext_threefold fun _ _ _ => by
      exact TensorProduct.tmul_smul _ _ _))

noncomputable instance instMonoidalCategory : MonoidalCategory (FDRep k A) := monoidalCategory

instance instMonoidalPreadditive : MonoidalPreadditive (FDRep k A) where
  whiskerLeft_zero := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_zero _ _)
  zero_whiskerRight := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.zero_tmul _ _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_add _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.add_tmul _ _ _)

instance instMonoidalLinear : MonoidalLinear k (FDRep k A) where
  whiskerLeft_smul _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.smul_tmul' _ _ _)

end FDRep

end Hopf
