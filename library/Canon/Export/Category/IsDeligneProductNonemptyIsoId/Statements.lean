/-
Statement: uniqueness of right exact linear functors out of a Deligne tensor product.
-/
import Canon.TensorCat.DeligneTensor

/-!
# Uniqueness in the universal property of the Deligne tensor product

A right exact linear functor out of a Deligne tensor product is determined up to isomorphism by
its composite with the universal bifunctor; in particular an endofunctor fixing it is isomorphic
to the identity.
-/

open CategoryTheory

namespace Export

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
  {X : Type u} [Category.{v} X] [Abelian X] [Linear k X] {p : C ⥤ D ⥤ X}

/-- If `p` exhibits `X` as the Deligne tensor product of `C` and `D`, two right exact linear
functors out of `X` with isomorphic composites with `p` are isomorphic; in particular a right
exact linear endofunctor `T` with `T ∘ p ≅ p` is isomorphic to the identity.

Catalogue: qt-thm-w-export-isdeligneproduct-nonempty-iso-id
Convention: the bifunctor is given in curried form, and the three categories, and the targets of the universal property, lie in one pair of universes. -/
theorem isDeligneProduct_nonempty_iso_id (hp : TensorCat.IsDeligneTensorProduct k p) :
    (∀ T : X ⥤ X, TensorCat.IsRightExactLinear k T →
        Nonempty (p ⋙ (Functor.whiskeringRight D X X).obj T ≅ p) → Nonempty (T ≅ 𝟭 X)) ∧
      ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L] (G G' : X ⥤ L),
        TensorCat.IsRightExactLinear k G → TensorCat.IsRightExactLinear k G' →
        Nonempty (p ⋙ (Functor.whiskeringRight D X L).obj G ≅
          p ⋙ (Functor.whiskeringRight D X L).obj G') →
        Nonempty (G ≅ G') :=
  sorry

end Export
