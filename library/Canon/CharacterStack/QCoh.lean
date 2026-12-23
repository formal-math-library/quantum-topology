/-
Quasi-coherent sheaves on a stack over a commutative ring, given by its category of points.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Quasi-coherent sheaves on a stack

A category `𝒳` over the category of commutative `k`-algebras is read as a diagram of affine
schemes over `k`: an object `x` stands for `Spec (𝒳.p.obj x)`, and a morphism `x ⟶ y` for the
map `Spec (𝒳.p.obj y) → Spec (𝒳.p.obj x)` given by the algebra map under it.  A stack over `k`
gives such a diagram, its category of points with values in commutative `k`-algebras.

A quasi-coherent sheaf on `𝒳` is a cartesian module sheaf on this diagram: a module over
`𝒳.p.obj x` for every object `x`, and for every morphism an identification of the module at
the target with the extension of scalars of the module at the source.

## Main definitions

* `CategoryTheory.BasedCategory.QCoh 𝒳`: the quasi-coherent sheaves on `𝒳`.
* a `Category` instance on `CategoryTheory.BasedCategory.QCoh 𝒳`.
-/

universe u v w

namespace CategoryTheory.BasedCategory

variable {k : Type u} [CommRing k]

/-- A **quasi-coherent sheaf** on a category `𝒳` over the category of commutative `k`-algebras:
a cartesian module sheaf on the diagram of affine schemes `x ↦ Spec (𝒳.p.obj x)`.  When `𝒳` is
the category of points of a stack over `k`, these are the quasi-coherent sheaves on the stack.
A sheaf consists of

* for every object `x` of `𝒳`, a module `module x` over the algebra `𝒳.p.obj x`, that is, a
  quasi-coherent sheaf on the affine scheme at `x`;
* for every morphism `φ : x ⟶ y`, lying over the algebra map `f = 𝒳.p.map φ`, an additive map
  `map φ : module x → module y` that is semilinear along `f`;

such that `map` is compatible with identities and composition, and every `map φ` is
cartesian: it makes `module y` the extension of scalars of `module x` along `f`.  This is
stated as the universal property of the extension of scalars: every map from `module x` to a
module `P` over the target algebra that is semilinear along `f` factors through `map φ` by a
unique linear map `module y → P`.

See more: goerss-quasi-coherent-sheaves p.17 Definition 1.13; goerss-quasi-coherent-sheaves p.18; bzbj-integrating-quantum-groups p.49
Convention: the diagram of schemes is one of affines over k, indexed by 𝒳.objᵒᵖ, its sheaves on affines being classical modules and θ the base change of `map`; for 𝒳 the points of a stack this is QCoh of the stack; morphisms (`QCoh.instCategory`): linear maps commuting with restriction. -/
structure QCoh (𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)) where
  /-- The module of sections over a point. -/
  module : ∀ x : 𝒳.obj, ModuleCat.{u} (𝒳.p.obj x)
  /-- The restriction along a morphism of points. -/
  map : ∀ {x y : 𝒳.obj} (φ : x ⟶ y), module x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] module y
  /-- The restriction along an identity is the identity. -/
  map_id : ∀ (x : 𝒳.obj) (m : module x), map (𝟙 x) m = m
  /-- The restriction along a composite is the composite of the restrictions. -/
  map_comp : ∀ {x y z : 𝒳.obj} (φ : x ⟶ y) (ψ : y ⟶ z) (m : module x),
    map (φ ≫ ψ) m = map ψ (map φ m)
  /-- Every restriction map is an extension of scalars. -/
  cartesian : ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (P : ModuleCat.{u} (𝒳.p.obj y))
    (g : module x →ₛₗ[(𝒳.p.map φ).hom.toRingHom] P),
    ∃! h : module y →ₗ[𝒳.p.obj y] P, ∀ m : module x, h (map φ m) = g m

namespace QCoh

variable {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}

/-- The morphisms of quasi-coherent sheaves on `𝒳`: for every point `x` a linear map between
the modules over `x`, compatible with the restriction maps. -/
def Hom (F G : QCoh 𝒳) : Type (max u w) :=
  { α : ∀ x : 𝒳.obj, F.module x →ₗ[𝒳.p.obj x] G.module x //
    ∀ {x y : 𝒳.obj} (φ : x ⟶ y) (m : F.module x), α y (F.map φ m) = G.map φ (α x m) }

/-- The category of quasi-coherent sheaves on `𝒳`. -/
instance instCategory : Category (QCoh 𝒳) where
  Hom := Hom
  id F := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp α β := ⟨fun x => (β.1 x).comp (α.1 x), fun φ m => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, α.2, β.2]⟩

end QCoh

end CategoryTheory.BasedCategory
