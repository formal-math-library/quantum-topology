/-
Functors over a base category on the fibres, and squares of such functors and the fibre product.
-/
import Canon.CategoryTheory.FiberedCategory.Representable
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Fibres and fibre products of categories over a base

A functor between categories over `𝒮` gives a functor between their fibres over an object of `𝒮`.
A square of such functors that commutes up to an isomorphism gives a functor to the fibre product;
the square is a fibre square when this functor is an equivalence.

## Main definitions

* `FurtherNotions.mapFiber`: the functor between the fibres over an object.
* `FurtherNotions.toFiberProduct`: the functor to the fibre product that belongs to a square.
-/

universe v' u' v u

open CategoryTheory
open BasedFunctor.IsRepresentable (FiberProduct)

namespace FurtherNotions

variable {𝒮 : Type u} [Category.{v} 𝒮]

/-- The functor between the fibres over an object `S` of the base that belongs to a functor `F`
over the base: it sends an object `a` over `S` to `F a`. -/
def mapFiber {𝒳 𝒴 : BasedCategory.{v', u'} 𝒮} (F : 𝒳 ⟶ 𝒴) (S : 𝒮) :
    𝒳.p.Fiber S ⥤ 𝒴.p.Fiber S where
  obj a := ⟨F.obj a.1, (F.w_obj a.1).trans a.2⟩
  map φ := ⟨F.map φ.1, have := φ.2; F.preserves_isHomLift _ _⟩
  map_id a := Subtype.ext (F.map_id a.1)
  map_comp φ ψ := Subtype.ext (F.map_comp φ.1 ψ.1)

/-- The functor to the fibre product that belongs to a square of categories over `𝒮` which
commutes up to the isomorphism `α`: it sends an object `a` to its images `p a` and `q a`, with the
isomorphism of `f (p a)` and `g (q a)` in `α`. -/
def toFiberProduct {𝒵 𝒳 𝒴 ℬ : BasedCategory.{v', u'} 𝒮} {f : 𝒳 ⟶ ℬ} {g : 𝒴 ⟶ ℬ} {p : 𝒵 ⟶ 𝒳}
    {q : 𝒵 ⟶ 𝒴} (α : p ≫ f ≅ q ≫ g) : 𝒵.obj ⥤ FiberProduct f g where
  obj a := ⟨p.obj a, q.obj a, ((BasedNatTrans.forgetful _ _).mapIso α).app a,
    BasedNatTrans.isHomLift α.hom (BasedFunctor.w_obj q a).symm⟩
  map φ := ⟨(p.map φ, q.map φ), α.hom.toNatTrans.naturality φ⟩
  map_id a := Subtype.ext (Prod.ext (p.map_id a) (q.map_id a))
  map_comp φ ψ := Subtype.ext (Prod.ext (p.map_comp φ ψ) (q.map_comp φ ψ))

end FurtherNotions
