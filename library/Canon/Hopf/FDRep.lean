/-
The category of finite-dimensional representations of an algebra over a field.
-/
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Finite-dimensional representations of an algebra over a field

`Hopf.FDRep k A` is the type of finite-dimensional representations `ρ : A →ₐ[k] End_k V` of a
`k`-algebra `A`; such a representation is the same thing as a left `A`-module that is
finite-dimensional over `k`. With the `k`-linear maps that commute with the action as morphisms
(`Hopf.IsRepHom`) they form a `k`-linear category, `Hopf.FDRep.category`.

The tensor product, the unit and the duals that a bialgebra or Hopf algebra structure on `A`
provides are in `Canon.Hopf.FDRep.Tensor` and `Canon.Hopf.FDRep.Dual`.
-/

namespace Hopf

universe u v

open CategoryTheory

/-- A finite-dimensional representation of a `k`-algebra `A`: a finite-dimensional `k`-vector
space `V` with a homomorphism of `k`-algebras `ρ` from `A` to the `k`-linear endomorphisms of `V`.
This is the same as a left `A`-module that is finite-dimensional over `k`, with `a • v = ρ a v`.
The homomorphisms of representations are the morphisms of the category `Hopf.FDRep.category`.

Original citation: Milne (2020), Class Field Theory, p.128.
See more: Etingof et al., Introduction to representation theory, arXiv:0901.0827, Definition 1.9;
Frohman, Kania-Bartoszynska, Lê, Unicity for representations of the Kauffman bracket skein algebra,
arXiv:1707.09234, §2.2
Convention: `A` is any algebra over the field, where the sources take a finite-dimensional algebra or a Hopf algebra, and the space is finite-dimensional over the field. The space lies in the universe of the field, as every finite-dimensional space does up to isomorphism. -/
structure FDRep (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] where
  /-- The underlying vector space. -/
  V : Type u
  [addCommGroup : AddCommGroup V]
  [module : Module k V]
  [finite : Module.Finite k V]
  /-- The action of the algebra, as a homomorphism of algebras into the endomorphisms. -/
  ρ : AlgHom k A (Module.End k V)

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

instance instAddCommGroup (M : FDRep k A) : AddCommGroup M.V := M.addCommGroup

instance instModule (M : FDRep k A) : Module k M.V := M.module

instance instFinite (M : FDRep k A) : Module.Finite k M.V := M.finite

/-- The homomorphisms of representations from `M` to `N`, as a subspace of the space of all
`k`-linear maps between the underlying vector spaces. -/
def intertwiners (M N : FDRep k A) : Submodule k (M.V →ₗ[k] N.V) where
  carrier := {f | IsRepHom M.ρ N.ρ f}
  add_mem' := fun {f g} hf hg a => by
    rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' := fun a => by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' := fun c f hf a => by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

/-- A linear map that commutes with the two actions is a homomorphism of representations. -/
theorem mem_intertwiners {M N : FDRep k A} {f : M.V →ₗ[k] N.V} (h : IsRepHom M.ρ N.ρ f) :
    f ∈ intertwiners M N :=
  h

/-- The identity map is a homomorphism of representations. -/
theorem id_mem_intertwiners (M : FDRep k A) : LinearMap.id ∈ intertwiners M M :=
  IsRepHom.id M.ρ

/-- The composite of two homomorphisms of representations is one. -/
theorem comp_mem_intertwiners {M N P : FDRep k A} {f : M.V →ₗ[k] N.V} {g : N.V →ₗ[k] P.V}
    (hf : f ∈ intertwiners M N) (hg : g ∈ intertwiners N P) : g ∘ₗ f ∈ intertwiners M P :=
  IsRepHom.comp hg hf

/-- The category of finite-dimensional representations of `A`, that is, of left `A`-modules of
finite dimension over `k`: a morphism from `M` to `N` is a `k`-linear map between the underlying
spaces that commutes with the action of every element of `A`; composition is composition of
maps.

See more: egno-tensor-categories p.109
See more: muger-subfactors-categories-i p.54 -/
@[instance_reducible]
def category : Category.{u} (FDRep k A) where
  Hom M N := intertwiners M N
  id M := ⟨LinearMap.id, id_mem_intertwiners M⟩
  comp f g := ⟨g.1 ∘ₗ f.1, comp_mem_intertwiners f.2 g.2⟩

instance instCategory : Category.{u} (FDRep k A) := category

instance instPreadditive : Preadditive (FDRep k A) where
  homGroup M N := inferInstanceAs (AddCommGroup (intertwiners M N))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

instance instLinear : Linear k (FDRep k A) where
  homModule M N := inferInstanceAs (Module k (intertwiners M N))
  smul_comp _ _ _ r f g := Subtype.ext (LinearMap.comp_smul g.1 r f.1)
  comp_smul _ _ _ f r g := Subtype.ext (LinearMap.smul_comp r g.1 f.1)

instance instFiniteHom (M N : FDRep k A) : Module.Finite k (M ⟶ N) :=
  inferInstanceAs (Module.Finite k (intertwiners M N))

/-- A morphism of representations is a map of the underlying vector spaces. -/
instance instFunLike (M N : FDRep k A) : FunLike (M ⟶ N) M.V N.V where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- A morphism of representations is a linear map of the underlying vector spaces. -/
instance instLinearMapClass (M N : FDRep k A) : LinearMapClass (M ⟶ N) k M.V N.V where
  map_add f := f.1.map_add
  map_smulₛₗ f := f.1.map_smulₛₗ

/-- Two morphisms with the same underlying linear map are equal. -/
theorem hom_ext {M N : FDRep k A} {f g : M ⟶ N} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- A morphism applied to a vector is its linear map applied to the vector. -/
theorem coe_apply {M N : FDRep k A} (f : M ⟶ N) (x : M.V) : f x = f.1 x := rfl

/-- The linear map that a morphism coerces to is its underlying linear map. -/
theorem coe_linearMap {M N : FDRep k A} (f : M ⟶ N) : (f : M.V →ₗ[k] N.V) = f.1 := rfl

/-- The linear map under a composite is the composite of the linear maps. -/
theorem comp_val {M N P : FDRep k A} (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).1 = g.1 ∘ₗ f.1 := rfl

/-- The linear map under the identity morphism is the identity. -/
theorem id_val (M : FDRep k A) : (𝟙 M : M ⟶ M).1 = LinearMap.id := rfl

/-- The linear map under a sum of morphisms is the sum of the linear maps. -/
theorem add_val {M N : FDRep k A} (f g : M ⟶ N) : (f + g).1 = f.1 + g.1 := rfl

/-- The linear map under a scalar multiple of a morphism. -/
theorem smul_val {M N : FDRep k A} (c : k) (f : M ⟶ N) : (c • f).1 = c • f.1 := rfl

/-- The linear map under the zero morphism is zero. -/
theorem zero_val (M N : FDRep k A) : (0 : M ⟶ N).1 = 0 := rfl

/-- A linear equivalence that is a homomorphism of representations is an isomorphism in the
category of representations. -/
def isoOfLinearEquiv {M N : FDRep k A} (e : M.V ≃ₗ[k] N.V)
    (h : IsRepHom M.ρ N.ρ e.toLinearMap) : M ≅ N where
  hom := ⟨e.toLinearMap, mem_intertwiners h⟩
  inv := ⟨e.symm.toLinearMap, mem_intertwiners h.symm⟩
  hom_inv_id := hom_ext (by simp [comp_val, id_val])
  inv_hom_id := hom_ext (by simp [comp_val, id_val])

end FDRep

end Hopf
