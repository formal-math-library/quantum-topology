/-
The monoidal category of locally finite representations of a bialgebra over a field.
-/
import Canon.Lemmas.Hopf.Representation
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Locally finite representations of a bialgebra

A representation of a `k`-algebra `A` is locally finite when each of its vectors lies in a
finite-dimensional subspace which the action of `A` preserves.  The locally finite
representations, `Hopf.LocFinRep.Obj k A`, and the linear maps which commute with the action
form a `k`-linear category.  For a bialgebra `A` this category is monoidal: an element acts on
a tensor product through its coproduct and on the unit object `k` through its counit.

## Main definitions

* `Hopf.IsLocallyFiniteRep ρ`: the representation `ρ` is locally finite.
* `Hopf.LocFinRep.Obj k A`: a locally finite representation of `A`, an object of the category.
* `Hopf.LocFinRep.monoidalCategory`: the monoidal structure that a bialgebra structure on `A`
  gives to the category, with a bilinear tensor product of morphisms.
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct

section LocallyFinite

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Algebra k A] {V : Type*} [AddCommGroup V]
  [Module k V] {W : Type*} [AddCommGroup W] [Module k W]

/-- The representation `ρ` of the `k`-algebra `A` on the vector space `V` is *locally finite*:
every vector of `V` lies in a finite-dimensional subspace of `V` which every element of `A`
maps into itself, that is, in a submodule of the `A`-module `V` of finite dimension over `k`. -/
def IsLocallyFiniteRep (ρ : A →ₐ[k] Module.End k V) : Prop :=
  ∀ v : V, ∃ U : Submodule k V, v ∈ U ∧ Module.Finite k U ∧ ∀ (a : A), ∀ u ∈ U, ρ a u ∈ U

/-- A representation on a finite-dimensional space is locally finite: the whole space is a
finite-dimensional subspace which the action preserves. -/
theorem IsLocallyFiniteRep.of_finite [Module.Finite k V] (ρ : A →ₐ[k] Module.End k V) :
    IsLocallyFiniteRep ρ := fun _ =>
  ⟨⊤, Submodule.mem_top, Module.Finite.equiv (LinearEquiv.ofTop ⊤ rfl).symm,
    fun _ _ _ => Submodule.mem_top⟩

/-- The image of a locally finite representation under a surjective homomorphism of
representations is locally finite: the image of a finite-dimensional invariant subspace is one.
In particular a representation isomorphic to a locally finite one is locally finite. -/
theorem IsLocallyFiniteRep.of_surjective {ρ : A →ₐ[k] Module.End k V}
    {σ : A →ₐ[k] Module.End k W} (hρ : IsLocallyFiniteRep ρ) {f : V →ₗ[k] W}
    (hf : IsRepHom ρ σ f) (hs : Function.Surjective f) : IsLocallyFiniteRep σ := by
  intro w
  obtain ⟨v, rfl⟩ := hs w
  obtain ⟨U, hv, hU, hUs⟩ := hρ v
  refine ⟨U.map f, Submodule.mem_map_of_mem hv, Module.Finite.map U f, fun a u hu => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hu
  rw [← hf.apply a x]
  exact Submodule.mem_map_of_mem (hUs a x hx)

end LocallyFinite

section Tensor

variable {k : Type*} {A : Type*} [Field k] [Ring A] [Bialgebra k A] {V : Type*} [AddCommGroup V]
  [Module k V] {W : Type*} [AddCommGroup W] [Module k W]

/-- The tensor product of two locally finite representations of a bialgebra is locally finite:
a pure tensor `v ⊗ w` lies in the image of `V₀ ⊗ W₀` for finite-dimensional invariant subspaces
`V₀` and `W₀` which contain `v` and `w`, an image which the action through the coproduct
preserves, and a sum of two vectors lies in the sum of two such subspaces. -/
theorem IsLocallyFiniteRep.tensor {ρ : A →ₐ[k] Module.End k V} {σ : A →ₐ[k] Module.End k W}
    (hρ : IsLocallyFiniteRep ρ) (hσ : IsLocallyFiniteRep σ) :
    IsLocallyFiniteRep (tensorRep ρ σ) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero =>
    exact ⟨⊥, Submodule.zero_mem _, inferInstance, fun a u hu => by
      rw [(Submodule.mem_bot k).1 hu, map_zero]
      exact Submodule.zero_mem _⟩
  | tmul v w =>
    obtain ⟨V₀, hv, hV₀, hVs⟩ := hρ v
    obtain ⟨W₀, hw, hW₀, hWs⟩ := hσ w
    refine ⟨LinearMap.range (TensorProduct.map V₀.subtype W₀.subtype),
      ⟨(⟨v, hv⟩ : V₀) ⊗ₜ[k] (⟨w, hw⟩ : W₀), rfl⟩, Module.Finite.range _, fun a u hu => ?_⟩
    rw [tensorRep_eq_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨y, rfl⟩ := hu
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.zero_mem]
    | tmul x y =>
      exact ⟨(⟨ρ _ x, hVs _ x x.2⟩ : V₀) ⊗ₜ[k] (⟨σ _ y, hWs _ y y.2⟩ : W₀), rfl⟩
    | add y z hy hz =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hy hz
  | add s t hs ht =>
    obtain ⟨S, hsS, hS, hSs⟩ := hs
    obtain ⟨T, htT, hT, hTs⟩ := ht
    refine ⟨S ⊔ T, Submodule.add_mem_sup hsS htT, inferInstance, fun a u hu => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hSs a x hx) (hTs a y hy)

end Tensor

namespace LocFinRep

/-- A locally finite representation of a `k`-algebra `A`, an object of the category `Rep A`: a
`k`-vector space `V` with a homomorphism of `k`-algebras `ρ` from `A` to the `k`-linear
endomorphisms of `V`, such that every vector of `V` lies in a finite-dimensional subspace which
the action preserves.  This is the same as a left `A`-module each of whose elements lies in a
submodule of finite dimension over `k`, with `a • v = ρ a v`; the space `V` itself may have any
dimension.  The space lies in the universe of the field, so that the field itself and tensor
products over it are objects. -/
structure Obj (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying vector space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  /-- The action of the algebra, as a homomorphism of algebras into the endomorphisms. -/
  ρ : AlgHom k A (Module.End k V)
  /-- Every vector lies in a finite-dimensional subspace which the action preserves. -/
  locallyFinite : IsLocallyFiniteRep ρ

section Category

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

instance instAddCommGroup (M : Obj k A) : AddCommGroup M.V := M.addCommGroup

instance instModule (M : Obj k A) : Module k M.V := M.module

/-- The homomorphisms of representations from `M` to `N`: the `k`-linear maps `f` between the
underlying vector spaces with `f ∘ ρ a = σ a ∘ f` for every `a`, a subspace of the space of all
linear maps. -/
def intertwiners (M N : Obj k A) : Submodule k (M.V →ₗ[k] N.V) where
  carrier := {f | IsRepHom M.ρ N.ρ f}
  add_mem' := fun {f g} hf hg a => by
    rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' := fun a => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := fun c f hf a => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

/-- The category of locally finite representations of `A`: a morphism from `M` to `N` is a
`k`-linear map between the underlying spaces which commutes with the action of every element
of `A`, and morphisms are composed as maps. -/
@[instance_reducible]
def category : Category.{u} (Obj k A) where
  Hom M N := intertwiners M N
  id M := ⟨LinearMap.id, IsRepHom.id M.ρ⟩
  comp f g := ⟨g.1 ∘ₗ f.1, IsRepHom.comp g.2 f.2⟩

instance instCategory : Category.{u} (Obj k A) := category

instance instPreadditive : Preadditive (Obj k A) where
  homGroup M N := inferInstanceAs (AddCommGroup (intertwiners M N))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

instance instLinear : Linear k (Obj k A) where
  homModule M N := inferInstanceAs (Module k (intertwiners M N))
  smul_comp _ _ _ r f g := Subtype.ext (LinearMap.comp_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (LinearMap.smul_comp r g.1 f.1)

/-- Two morphisms with the same underlying linear map are equal. -/
theorem hom_ext {M N : Obj k A} {f g : M ⟶ N} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- A linear equivalence which commutes with the two actions is an isomorphism of the
category. -/
def isoOfLinearEquiv {M N : Obj k A} (e : M.V ≃ₗ[k] N.V)
    (h : IsRepHom M.ρ N.ρ e.toLinearMap) : M ≅ N where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, h.symm⟩
  hom_inv_id := hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := hom_ext (LinearMap.ext fun x => e.apply_symm_apply x)

end Category

section Monoidal

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Bialgebra k A]

/-- The tensor product of two locally finite representations of a bialgebra: the tensor
product of the underlying spaces, on which an element acts through its coproduct. -/
noncomputable abbrev tensor (M N : Obj k A) : Obj k A where
  V := M.V ⊗[k] N.V
  ρ := tensorRep M.ρ N.ρ
  locallyFinite := M.locallyFinite.tensor N.locallyFinite

variable (k A) in
/-- The trivial representation of a bialgebra as an object of the category: the ground field,
on which an element acts as the multiplication by its counit. -/
noncomputable abbrev trivial : Obj k A where
  V := k
  ρ := trivialRep k A
  locallyFinite := IsLocallyFiniteRep.of_finite _

/-- The tensor product of the linear maps of two morphisms commutes with the actions on the
tensor products. -/
theorem tensorHom_mem {M N M' N' : Obj k A} (f : M ⟶ M') (g : N ⟶ N') :
    TensorProduct.map f.1 g.1 ∈ intertwiners (tensor M N) (tensor M' N') :=
  IsRepHom.tensor f.2 g.2

/-- The associativity isomorphism of vector spaces commutes with the actions on the two
threefold tensor products. -/
theorem associator_isRepHom (M N P : Obj k A) :
    IsRepHom (tensor (tensor M N) P).ρ (tensor M (tensor N P)).ρ
      (TensorProduct.assoc k M.V N.V P.V).toLinearMap :=
  isRepHom_assoc M.ρ N.ρ P.ρ

/-- The left unit isomorphism of vector spaces commutes with the actions. -/
theorem lid_isRepHom (M : Obj k A) :
    IsRepHom (tensor (trivial k A) M).ρ M.ρ (TensorProduct.lid k M.V).toLinearMap :=
  isRepHom_lid M.ρ

/-- The right unit isomorphism of vector spaces commutes with the actions. -/
theorem rid_isRepHom (M : Obj k A) :
    IsRepHom (tensor M (trivial k A)).ρ M.ρ (TensorProduct.rid k M.V).toLinearMap :=
  isRepHom_rid M.ρ

/-- The tensor product of morphisms, as a `k`-bilinear map between the `k`-vector spaces of
morphisms of the `k`-linear category: it sends `f` and `g` to the morphism whose linear map is
the tensor product of the linear maps of `f` and `g`. -/
noncomputable def tensorHomBilinear (M N M' N' : Obj k A) :
    (M ⟶ M') →ₗ[k] (N ⟶ N') →ₗ[k] (tensor M N ⟶ tensor M' N') :=
  LinearMap.mk₂ k (fun f g => ⟨TensorProduct.map f.1 g.1, tensorHom_mem f g⟩)
    (fun f f' g => hom_ext (TensorProduct.map_add_left f.1 f'.1 g.1))
    (fun c f g => hom_ext (TensorProduct.map_smul_left c f.1 g.1))
    (fun f g g' => hom_ext (TensorProduct.map_add_right f.1 g.1 g'.1))
    (fun c f g => hom_ext (TensorProduct.map_smul_right c f.1 g.1))

/-- The tensor product of two morphisms: the value of the bilinear map `tensorHomBilinear`,
the tensor product of their linear maps. -/
noncomputable def tensorHom {M N M' N' : Obj k A} (f : M ⟶ M') (g : N ⟶ N') :
    tensor M N ⟶ tensor M' N' :=
  tensorHomBilinear M N M' N' f g

/-- The associativity isomorphism of the tensor product of representations, that of vector
spaces. -/
noncomputable def associator (M N P : Obj k A) :
    tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  isoOfLinearEquiv (TensorProduct.assoc k M.V N.V P.V) (associator_isRepHom M N P)

/-- The trivial representation is a left unit for the tensor product. -/
noncomputable def lidIso (M : Obj k A) : tensor (trivial k A) M ≅ M :=
  isoOfLinearEquiv (TensorProduct.lid k M.V) (lid_isRepHom M)

/-- The trivial representation is a right unit for the tensor product. -/
noncomputable def ridIso (M : Obj k A) : tensor M (trivial k A) ≅ M :=
  isoOfLinearEquiv (TensorProduct.rid k M.V) (rid_isRepHom M)

/-- The data of the monoidal structure: the tensor product of objects, the two whiskerings,
the tensor product of morphisms, the unit object, the associator and the two unitors. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (Obj k A) :=
  ⟨tensor, fun M _ _ f => tensorHom (𝟙 M) f, fun f N => tensorHom f (𝟙 N), tensorHom,
    trivial k A, associator, lidIso, ridIso⟩

/-- The `k`-linear monoidal category `Rep A` of locally finite representations of a bialgebra
`A` over `k`.  Its objects are the locally finite representations (`Hopf.LocFinRep.Obj`) and its
morphisms are all the linear maps which commute with the action; the morphisms between two
objects form a `k`-vector space and composition is bilinear.  The tensor product of `M` and
`N` is the tensor product of vector spaces, on which `a` acts as the image of its coproduct,
`∑ a₁ ⊗ a₂`, the first leg on `M`; it is again locally finite.  The unit object is `k`, on
which `a` acts as the scalar `ε a`.  The tensor product of morphisms is the bilinear map
`tensorHomBilinear`, and the associativity isomorphism and the two unit isomorphisms are
those of vector spaces.

See more: bzbj-integrating-quantum-groups p.42
See more: bzbj-integrating-quantum-groups p.41
See more: bzbj-integrating-quantum-groups p.42
Convention: `A` is any bialgebra over the field; the source's is a Hopf algebra. The `k`-linear structure is the instance on which the bilinear tensor product of morphisms is built. The source's chosen braiding, a quasi-triangular structure, is a `BraidedCategory` instance on this category, not part of it. -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory (Obj k A) :=
  MonoidalCategory.ofTensorHom
    (fun M N => hom_ext (TensorProduct.ext rfl))
    (fun _ {_ _} _ => rfl) (fun _ _ => rfl)
    (fun f₁ f₂ g₁ g₂ => hom_ext (TensorProduct.ext rfl))
    (fun f₁ f₂ f₃ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (fun f => hom_ext (TensorProduct.ext' fun c m => (f.1.map_smul c m).symm))
    (fun f => hom_ext (TensorProduct.ext' fun m c => (f.1.map_smul c m).symm))
    (fun M N P Q => hom_ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (fun M N => hom_ext (TensorProduct.ext_threefold fun _ _ _ => by
      exact TensorProduct.tmul_smul _ _ _))

noncomputable instance instMonoidalCategory : MonoidalCategory (Obj k A) :=
  monoidalCategory

instance instMonoidalPreadditive : MonoidalPreadditive (Obj k A) where
  whiskerLeft_zero := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_zero _ _)
  zero_whiskerRight := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.zero_tmul _ _)
  whiskerLeft_add _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_add _ _ _)
  add_whiskerRight _ _ := hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.add_tmul _ _ _)

instance instMonoidalLinear : MonoidalLinear k (Obj k A) where
  whiskerLeft_smul _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.tmul_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ :=
    hom_ext (TensorProduct.ext' fun _ _ => TensorProduct.smul_tmul' _ _ _)

end Monoidal

end LocFinRep

end Hopf
