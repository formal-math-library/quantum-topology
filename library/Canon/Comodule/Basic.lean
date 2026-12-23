/-
Comodules over a coalgebra over a field, and the linear category of the finite-dimensional
ones.
-/
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Comodules

For a coalgebra `A` over a field `k`, a right comodule is a vector space `V` with a linear
coaction `V → V ⊗ A` that is coassociative and counital. This file defines the type
`Comod k A` of right comodules, of any dimension, and the type `FDComod k A` of the
finite-dimensional ones, and makes the latter a `k`-linear category whose morphisms are the
linear maps that commute with the coactions.

## Main definitions

* `Comod k A`: right `A`-comodules.
* `FDComod k A`: finite-dimensional right `A`-comodules.
* `FDComod.homSubmodule M N`: the space of comodule maps, inside the linear maps.
* `Category`, `Preadditive` and `Linear k` instances on `FDComod k A`.
-/

open scoped TensorProduct

open CategoryTheory

universe u v w

/-- A right comodule over the coalgebra `A` over the field `k`: a `k`-vector space `carrier`
with a `k`-linear coaction `coact : carrier → carrier ⊗ A` such that coacting twice agrees
with coacting once and then comultiplying the `A`-factor, and such that applying the counit
to the `A`-factor gives back the vector. Nothing is assumed on dimensions, and the vector
space may live in any universe.

See more: egno-tensor-categories p.29 -/
structure Comod (k : Type u) (A : Type v) [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] where
  /-- The underlying vector space. -/
  carrier : Type w
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module k carrier]
  /-- The coaction `V → V ⊗ A`. -/
  coact : carrier →ₗ[k] carrier ⊗[k] A
  /-- Coassociativity: `(coact ⊗ id) ∘ coact = (id ⊗ comul) ∘ coact`, read in
  `V ⊗ (A ⊗ A)`. -/
  coassoc : (TensorProduct.assoc k carrier A A).toLinearMap ∘ₗ coact.rTensor A ∘ₗ coact =
    (Coalgebra.comul (R := k) (A := A)).lTensor carrier ∘ₗ coact
  /-- Counitality: `(id ⊗ counit) (coact v) = v ⊗ 1`. -/
  counit : (Coalgebra.counit (R := k) (A := A)).lTensor carrier ∘ₗ coact =
    (TensorProduct.mk k carrier k).flip 1

namespace Comod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

instance instCoeSort : CoeSort (Comod.{u, v, w} k A) (Type w) := ⟨Comod.carrier⟩

instance instAddCommGroup (M : Comod.{u, v, w} k A) : AddCommGroup M.carrier :=
  M.isAddCommGroup

instance instModule (M : Comod.{u, v, w} k A) : Module k M.carrier := M.isModule

theorem coassoc_apply (M : Comod.{u, v, w} k A) (v : M) :
    TensorProduct.assoc k M A A (M.coact.rTensor A (M.coact v)) =
      (Coalgebra.comul (R := k) (A := A)).lTensor M (M.coact v) :=
  LinearMap.congr_fun M.coassoc v

theorem counit_apply (M : Comod.{u, v, w} k A) (v : M) :
    (Coalgebra.counit (R := k) (A := A)).lTensor M (M.coact v) = v ⊗ₜ[k] (1 : k) :=
  LinearMap.congr_fun M.counit v

end Comod

/-- A finite-dimensional right comodule over the coalgebra `A` over the field `k`: a right
comodule (`Comod`) whose vector space lives in the universe of `k` and is
finite-dimensional.

Convention: finite-dimensional comodules only, the objects of the source's categories of comodules (Proposition 1.9.5, and the categories written C-comod); the comodules of any dimension are `Comod`.

See more: egno-tensor-categories p.29 -/
structure FDComod (k : Type u) (A : Type v) [Field k] [AddCommMonoid A] [Module k A]
    [Coalgebra k A] extends Comod.{u, v, u} k A where
  [isFinite : Module.Finite k carrier]

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

instance instCoeSort : CoeSort (FDComod k A) (Type u) := ⟨fun M => M.carrier⟩

instance instAddCommGroup (M : FDComod k A) : AddCommGroup M.carrier := M.isAddCommGroup

instance instModule (M : FDComod k A) : Module k M.carrier := M.isModule

instance instFinite (M : FDComod k A) : Module.Finite k M.carrier := M.isFinite

theorem coassoc_apply (M : FDComod k A) (v : M) :
    TensorProduct.assoc k M A A (M.coact.rTensor A (M.coact v)) =
      (Coalgebra.comul (R := k) (A := A)).lTensor M (M.coact v) :=
  M.toComod.coassoc_apply v

theorem counit_apply (M : FDComod k A) (v : M) :
    (Coalgebra.counit (R := k) (A := A)).lTensor M (M.coact v) = v ⊗ₜ[k] (1 : k) :=
  M.toComod.counit_apply v

/-- The comodule maps from `M` to `N`: the `k`-linear maps `f` with
`coact ∘ f = (f ⊗ id) ∘ coact`, as a subspace of all linear maps. -/
def homSubmodule (M N : FDComod k A) : Submodule k (M →ₗ[k] N) where
  carrier := {f | N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact}
  add_mem' := by
    intro f g hf hg
    change N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact at hf
    change N.coact ∘ₗ g = g.rTensor A ∘ₗ M.coact at hg
    change N.coact ∘ₗ (f + g) = (f + g).rTensor A ∘ₗ M.coact
    rw [LinearMap.comp_add, hf, hg, LinearMap.rTensor_add, LinearMap.add_comp]
  zero_mem' := by
    change N.coact ∘ₗ (0 : M →ₗ[k] N) = (0 : M →ₗ[k] N).rTensor A ∘ₗ M.coact
    rw [LinearMap.comp_zero, LinearMap.rTensor_zero, LinearMap.zero_comp]
  smul_mem' := by
    intro c f hf
    change N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact at hf
    change N.coact ∘ₗ (c • f) = (c • f).rTensor A ∘ₗ M.coact
    rw [LinearMap.comp_smul, hf, LinearMap.rTensor_smul, LinearMap.smul_comp]

theorem mem_homSubmodule {M N : FDComod k A} (f : M →ₗ[k] N) :
    f ∈ homSubmodule M N ↔ N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact := Iff.rfl

theorem id_mem (M : FDComod k A) : (LinearMap.id : M →ₗ[k] M) ∈ homSubmodule M M := by
  rw [mem_homSubmodule, LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]

theorem comp_mem {M N P : FDComod k A} {f : M →ₗ[k] N} {g : N →ₗ[k] P}
    (hf : f ∈ homSubmodule M N) (hg : g ∈ homSubmodule N P) :
    g ∘ₗ f ∈ homSubmodule M P := by
  rw [mem_homSubmodule] at hf hg ⊢
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    LinearMap.rTensor_comp]

/-- The category of finite-dimensional right comodules: a morphism is a linear map that
commutes with the coactions; identities and composition are those of linear maps. -/
instance instCategory : Category (FDComod k A) where
  Hom M N := homSubmodule M N
  id M := ⟨LinearMap.id, id_mem M⟩
  comp f g := ⟨g.1 ∘ₗ f.1, comp_mem f.2 g.2⟩

/-- The linear map underlying a morphism of comodules. -/
def Hom.toLinearMap {M N : FDComod k A} (f : M ⟶ N) : M →ₗ[k] N := f.1

/-- A linear map commuting with the coactions, as a morphism of comodules. -/
def ofHom {M N : FDComod k A} (f : M →ₗ[k] N) (hf : N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact) :
    M ⟶ N := ⟨f, hf⟩

theorem hom_ext {M N : FDComod k A} {f g : M ⟶ N}
    (h : Hom.toLinearMap f = Hom.toLinearMap g) : f = g := Subtype.ext h

theorem hom_ext_iff {M N : FDComod k A} {f g : M ⟶ N} :
    f = g ↔ Hom.toLinearMap f = Hom.toLinearMap g := ⟨fun h => h ▸ rfl, hom_ext⟩

theorem Hom.comm {M N : FDComod k A} (f : M ⟶ N) :
    N.coact ∘ₗ Hom.toLinearMap f = (Hom.toLinearMap f).rTensor A ∘ₗ M.coact := f.2

theorem Hom.comm_apply {M N : FDComod k A} (f : M ⟶ N) (v : M) :
    N.coact (Hom.toLinearMap f v) = (Hom.toLinearMap f).rTensor A (M.coact v) :=
  LinearMap.congr_fun f.2 v

@[simp]
theorem toLinearMap_ofHom {M N : FDComod k A} (f : M →ₗ[k] N)
    (hf : N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact) : Hom.toLinearMap (ofHom f hf) = f := rfl

@[simp]
theorem toLinearMap_id (M : FDComod k A) : Hom.toLinearMap (𝟙 M) = LinearMap.id := rfl

@[simp]
theorem toLinearMap_comp {M N P : FDComod k A} (f : M ⟶ N) (g : N ⟶ P) :
    Hom.toLinearMap (f ≫ g) = Hom.toLinearMap g ∘ₗ Hom.toLinearMap f := rfl

/-- Morphisms of comodules are added as linear maps. -/
instance instPreadditive : Preadditive (FDComod k A) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubmodule M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.add_comp _ _ _)

/-- Morphisms of comodules are multiplied by scalars as linear maps. -/
instance instLinear : Linear k (FDComod k A) where
  homModule M N := inferInstanceAs (Module k (homSubmodule M N))
  smul_comp _ _ _ _ _ _ := Subtype.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (LinearMap.smul_comp _ _ _)

@[simp]
theorem toLinearMap_add {M N : FDComod k A} (f g : M ⟶ N) :
    Hom.toLinearMap (f + g) = Hom.toLinearMap f + Hom.toLinearMap g := rfl

@[simp]
theorem toLinearMap_zero (M N : FDComod k A) : Hom.toLinearMap (0 : M ⟶ N) = 0 := rfl

@[simp]
theorem toLinearMap_smul {M N : FDComod k A} (c : k) (f : M ⟶ N) :
    Hom.toLinearMap (c • f) = c • Hom.toLinearMap f := rfl

@[simp]
theorem toLinearMap_neg {M N : FDComod k A} (f : M ⟶ N) :
    Hom.toLinearMap (-f) = -Hom.toLinearMap f := rfl

@[simp]
theorem toLinearMap_sub {M N : FDComod k A} (f g : M ⟶ N) :
    Hom.toLinearMap (f - g) = Hom.toLinearMap f - Hom.toLinearMap g := rfl

theorem toLinearMap_sum {M N : FDComod k A} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) :
    Hom.toLinearMap (∑ i ∈ s, f i) = ∑ i ∈ s, Hom.toLinearMap (f i) :=
  map_sum (homSubmodule M N).subtype f s

end FDComod
