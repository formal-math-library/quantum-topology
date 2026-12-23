import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.CategoryTheory.ConcreteCategory.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The category of metrized complex lines

A metrized complex line is a complex vector space of dimension one with a hermitian inner
product.  The metrized complex lines form a category in which the morphisms are the unitary
isomorphisms; it is a groupoid, every object is isomorphic to `ℂ`, and the automorphisms of an
object are the multiplications by the complex numbers of modulus one.  Lines of this kind are the
values of the classical action of a gauge theory with finite gauge group on closed manifolds.

## Main definitions

* `MetrizedLine`: the metrized complex lines, bundled.
* `MetrizedLine.category`: the category structure, with morphisms `V ≃ₗᵢ[ℂ] W`; it is a concrete
  category, so that a morphism can be applied to a vector.
-/

universe u

/-- A metrized complex line: a complex inner product space whose dimension over `ℂ` is one,
bundled.  These are the objects of the category `L` of metrized complex lines, whose morphisms
are given by `MetrizedLine.category`.

See more: freed-quinn-finite-gauge-group p.5 -/
structure MetrizedLine where
  /-- The underlying type. -/
  carrier : Type u
  /-- The norm of the line, with its structure of abelian group. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- The structure of complex vector space with the hermitian inner product. -/
  [innerProductSpace : InnerProductSpace ℂ carrier]
  /-- The dimension over `ℂ` is one. -/
  finrank_eq_one : Module.finrank ℂ carrier = 1

namespace MetrizedLine

open CategoryTheory

instance : CoeSort MetrizedLine.{u} (Type u) := ⟨carrier⟩

/-- The norm of a metrized complex line, with its structure of abelian group. -/
instance (L : MetrizedLine.{u}) : NormedAddCommGroup L := L.normedAddCommGroup

/-- The hermitian inner product of a metrized complex line. -/
instance (L : MetrizedLine.{u}) : InnerProductSpace ℂ L := L.innerProductSpace

/-- The category `L` of metrized complex lines: a morphism from `V` to `W` is a unitary
isomorphism, that is a `ℂ`-linear bijection from `V` to `W` that preserves the inner product;
these are the linear isometric equivalences `V ≃ₗᵢ[ℂ] W`, since a linear map between inner
product spaces preserves the inner product exactly when it preserves the norm.  The identity of
`V` is the identity map, and `f ≫ g` is the map `g` after `f`.

See more: freed-quinn-finite-gauge-group p.5 -/
instance category : Category.{u} MetrizedLine.{u} where
  Hom L M := L ≃ₗᵢ[ℂ] M
  id L := LinearIsometryEquiv.refl ℂ L
  comp f g := f.trans g
  id_comp _ := LinearIsometryEquiv.ext fun _ => rfl
  comp_id _ := LinearIsometryEquiv.ext fun _ => rfl
  assoc _ _ _ := LinearIsometryEquiv.ext fun _ => rfl

/-- The morphisms of metrized complex lines are maps of the underlying types. -/
instance : ConcreteCategory MetrizedLine.{u} (fun L M => L ≃ₗᵢ[ℂ] M) where
  hom f := f
  ofHom f := f

end MetrizedLine
