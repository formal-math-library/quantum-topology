import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The category of graded modules over a graded ring

For a ring `A` with a `ℤ`-grading `𝒜`, `GradedModuleCatB 𝒜` is the category whose objects are
the `ℤ`-graded left `A`-modules and whose morphisms are the `A`-linear maps that preserve the
degree.

## Main definitions

* `GradedModuleCatB 𝒜`: a graded left module, as a bundled structure.
* `GradedModuleCatB.homSubgroup M N`: the additive group of degree-preserving linear maps.
* the `Category` and `Preadditive` instances.
* `GradedModuleCatB.isFGProjective 𝒜`: the property of being finitely generated and projective;
  its full subcategory is the category of finitely generated graded projective modules.
-/

universe u w

open CategoryTheory

/-- A `ℤ`-graded left module over a ring `A` with a `ℤ`-grading `𝒜`: a left `A`-module that is
the internal direct sum of additive subgroups `deg n`, one for each integer `n`, such that an
element of degree `i` of `A` sends `deg j` into `deg (i + j)`.

Convention: a term of this type is one graded module, an object of the category of graded modules; the group of degrees is `ℤ`; finite generation is not required, and the morphisms of the category are the degree-preserving linear maps, given by the category structure on this type.

See more: andersen-jantzen-soergel p.306
See more: khovanov-lauda-i p.25 -/
structure GradedModuleCatB {A : Type u} [Ring A] {σ : Type w} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℤ → σ) [GradedRing 𝒜] where
  /-- The underlying type of the module. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A carrier]
  /-- The homogeneous component of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- The module is the internal direct sum of its homogeneous components. -/
  isInternal : DirectSum.IsInternal deg
  /-- The action of the ring is compatible with the degrees. -/
  smul_mem : ∀ {i j : ℤ} {a : A} {m : carrier}, a ∈ 𝒜 i → m ∈ deg j → a • m ∈ deg (i + j)

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

instance instCoeSort : CoeSort (GradedModuleCatB 𝒜) (Type u) :=
  ⟨carrier⟩

instance instAddCommGroup (M : GradedModuleCatB 𝒜) : AddCommGroup M :=
  M.isAddCommGroup

instance instModule (M : GradedModuleCatB 𝒜) : Module A M :=
  M.isModule

/-- The additive group of `A`-linear maps `M → N` that send each homogeneous component of `M`
into the component of `N` of the same degree. -/
def homSubgroup (M N : GradedModuleCatB 𝒜) : AddSubgroup (M →ₗ[A] N) where
  carrier := {f | ∀ (n : ℤ) (x : M), x ∈ M.deg n → f x ∈ N.deg n}
  add_mem' hf hg n x hx := add_mem (hf n x hx) (hg n x hx)
  zero_mem' n _ _ := (N.deg n).zero_mem
  neg_mem' hf n x hx := neg_mem (hf n x hx)

/-- Graded modules form a category: the morphisms are the degree-preserving linear maps, with
the composition of maps. -/
instance instCategory : Category.{u} (GradedModuleCatB 𝒜) where
  Hom M N := homSubgroup M N
  id M := ⟨LinearMap.id, fun _ _ hx => hx⟩
  comp f g := ⟨g.1.comp f.1, fun n x hx => g.2 n _ (f.2 n x hx)⟩

/-- The category of graded modules is preadditive: morphisms are added pointwise. -/
instance instPreadditive : Preadditive (GradedModuleCatB 𝒜) where
  homGroup M N := AddSubgroup.toAddCommGroup (homSubgroup M N)
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (LinearMap.add_comp f.1 g'.1 g.1)

/-- The property of a graded module of being finitely generated and projective as a module
over the underlying ring. The full subcategory of `GradedModuleCatB 𝒜` on these objects is the
category of finitely generated graded projective modules, with the degree-preserving linear
maps as morphisms.

Convention: projective means projective as a module over the underlying ring; a finitely generated graded module is so exactly when it is a projective object among the finitely generated graded modules.

See more: khovanov-lauda-i p.25 -/
def isFGProjective (𝒜 : ℤ → σ) [GradedRing 𝒜] : ObjectProperty (GradedModuleCatB 𝒜) :=
  fun M => Module.Finite A M ∧ Module.Projective A M

end GradedModuleCatB
