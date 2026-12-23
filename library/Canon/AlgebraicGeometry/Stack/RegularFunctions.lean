/-
The algebra of regular functions on a stack over a base scheme.
-/
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Regular functions on a stack

A stack `X` over a base scheme `S` is given here by its values: a pseudofunctor from the opposite
of the category of schemes over `S` to categories, sending a scheme `T` over `S` to the category
`X(T)` of objects of `X` over `T`. A regular function on `X` is a morphism from `X` to the affine
line over `S`, whose value on `T` is the set `Γ(T, 𝒪_T)`, with only identity morphisms: it gives
every object `ξ` of every `X(T)` a function on `T`, the same for objects joined by a morphism of
`X(T)`, and compatibly with pullback along every morphism `T' ⟶ T` of schemes over `S`. Added and
multiplied value by value, the regular functions form a commutative algebra over `Γ(S, 𝒪_S)`.

## Main definition

* `CategoryTheory.Pseudofunctor.regularFunctions X`: the algebra `𝒪(X) = Γ(X, 𝒪_X)` of regular
  functions on `X`, as a subalgebra of the algebra of all families of functions.
-/

open CategoryTheory Bicategory Opposite AlgebraicGeometry

universe u v w

namespace CategoryTheory.Pseudofunctor

variable {S : Scheme.{u}}

/-- The ring of global functions of a scheme `T` over `S` is an algebra over the ring of global
functions of `S`, through pullback of functions along the structure morphism `T ⟶ S`. -/
local instance overAlgebraGlobalSections (T : Over S) : Algebra Γ(S, ⊤) Γ(T.left, ⊤) :=
  T.hom.appTop.hom.toAlgebra

/-- The algebra `𝒪(X) = Γ(X, 𝒪_X)` of regular functions on a stack `X` over a base scheme `S`,
a commutative algebra over `Γ(S, 𝒪_S)`. The stack is given by the pseudofunctor sending a scheme
`T` over `S` to the category `X(T)`. A regular function `φ` is a morphism from `X` to the affine
line over `S`: it gives every object `ξ` of `X(T)` an element `φ T ξ` of `Γ(T, 𝒪_T)`, such that
`φ T ξ = φ T ξ'` whenever `X(T)` has a morphism `ξ ⟶ ξ'`, and such that `φ T' (g^* ξ)` is the
pullback of the function `φ T ξ` along `g`, for every morphism `g : T' ⟶ T` of schemes over `S`.
Sums and products are taken value by value, and a function `s` on `S` acts through its pullbacks
to the schemes `T`.

See more: fock-goncharov-moduli-local-systems p.190
Convention: the descent condition that makes the pseudofunctor a stack plays no part in the definition and is not asked; the categories `X(T)` need not be groupoids, and every morphism of `X(T)`, invertible or not, forces equal values. -/
def regularFunctions (X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w}) :
    Subalgebra Γ(S, ⊤) (∀ T : Over S, X.obj (.mk (op T)) → Γ(T.left, ⊤)) where
  carrier := {φ | (∀ (T : Over S) ⦃ξ ξ' : X.obj (.mk (op T))⦄, (ξ ⟶ ξ') → φ T ξ = φ T ξ') ∧
    ∀ ⦃T T' : Over S⦄ (g : T' ⟶ T) (ξ : X.obj (.mk (op T))),
      φ T' ((X.map g.op.toLoc).toFunctor.obj ξ) = g.left.appTop.hom (φ T ξ)}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    exact ⟨fun T ξ ξ' a => by simp only [Pi.mul_apply, h₁ T a, k₁ T a],
      fun T T' g ξ => by simp only [Pi.mul_apply, h₂ g ξ, k₂ g ξ, map_mul]⟩
  add_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨k₁, k₂⟩
    exact ⟨fun T ξ ξ' a => by simp only [Pi.add_apply, h₁ T a, k₁ T a],
      fun T T' g ξ => by simp only [Pi.add_apply, h₂ g ξ, k₂ g ξ, map_add]⟩
  algebraMap_mem' s := by
    refine ⟨fun T ξ ξ' a => rfl, fun T T' g ξ => ?_⟩
    simp only [Pi.algebraMap_apply, RingHom.algebraMap_toAlgebra]
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, Over.w]

end CategoryTheory.Pseudofunctor
