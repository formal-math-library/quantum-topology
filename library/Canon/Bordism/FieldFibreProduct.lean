/-
Locality of fields: the fields on a glued bordism are the fibre product of the fields on the
two pieces over the fields on the common boundary.
-/
import Canon.Bordism.FieldRestriction
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Locality of fields

Let `X` be a bordism from `Y₀` to `Y₁` and `X'` a bordism from `Y₁` to `Y₂`, and let `F` be a
system of fields: a functor which gives to every closed manifold and to every bordism the
category of the fields on it, with the symmetries of the fields as morphisms, and which
restricts fields to the ends of a bordism and to the pieces of a glued bordism and carries them
along diffeomorphisms.  Restriction to the common boundary `Y₁` gives functors `t` from the
fields on `X` and `s'` from the fields on `X'` to the fields on `Y₁`, and restriction to the two
pieces gives functors `r` and `r'` from the fields on the glued bordism to the fields on `X` and
on `X'`.  The fields are local at this gluing when `r` and `r'` make the fields on the glued
bordism the fibre product of `t` and `s'`.

Fields have symmetries, so the fibre product is the one of categories: its objects are a field
on `X`, a field on `X'` and an isomorphism between their restrictions to `Y₁`.

## Main definitions

* `Unoriented.BordismB.IsFibreProductOfFields F X X'`: the fields of `F` on the glue of `X` and
  `X'` are the fibre product of the fields on `X` and on `X'` over the fields on `Y₁`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ} {Y₀ Y₁ Y₂ : ClosedManifold m}

/-- **Locality of fields** at the gluing of the bordisms `X` from `Y₀` to `Y₁` and `X'` from
`Y₁` to `Y₂`: the fields of the system `F` on the glued bordism form the fibre product of the
fields on `X` and the fields on `X'` over the fields on `Y₁`, with the restrictions to `X` and
to `X'` as the two projections.  In full: send a field `w` on the glued bordism to its
restrictions to `X` and to `X'`, which have the same restriction to `Y₁`; this functor, from the
fields on the glued bordism to the category of triples of a field `a` on `X`, a field `b` on
`X'` and an isomorphism from the restriction of `a` to that of `b` on `Y₁`, is an equivalence
of categories.

See more: freed-remarks-chern-simons p.9
Convention: a system of fields is a functor to categories (groupoids in the source) on the closed manifolds and the bordisms: it restricts fields to the ends of a bordism and to the pieces of a gluing and carries them along diffeomorphisms, nothing more; the fibre product is Mathlib's categorical pullback. -/
def IsFibreProductOfFields (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂) : Prop :=
  ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (restrictFields F X.outEndHom) (restrictFields F X'.inEndHom)
      (F.obj (op (glue X X').toRestriction))).obj
    { fst := restrictFields F (glueLeftHom X X')
      snd := restrictFields F (glueRightHom X X')
      iso := eqToIso (restrictFields_glue_comm F X X') }).IsEquivalence

end BordismB

end Unoriented
