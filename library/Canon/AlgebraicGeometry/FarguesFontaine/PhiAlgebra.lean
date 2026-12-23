import Mathlib.Algebra.Algebra.Equiv
import Mathlib.CategoryTheory.Category.Basic

/-!
# Algebras with a Frobenius automorphism

The functions on the covering space of a Fargues–Fontaine curve form an algebra with an
automorphism, its Frobenius. This file gives the category of such algebras.
-/

universe w u

open CategoryTheory

namespace ComplementaryLemmas

/-- An algebra over `E` with an automorphism, its Frobenius. -/
structure PhiAlgebra (E : Type w) [CommRing E] where
  /-- The underlying ring. -/
  ring : Type u
  [commRing : CommRing ring]
  [algebra : Algebra E ring]
  /-- The Frobenius. -/
  frob : ring ≃ₐ[E] ring

namespace PhiAlgebra

variable {E : Type w} [CommRing E]

instance (R : PhiAlgebra.{w, u} E) : CommRing R.ring := R.commRing

instance (R : PhiAlgebra.{w, u} E) : Algebra E R.ring := R.algebra

/-- A map of algebras that commutes with the Frobenius automorphisms. -/
@[ext]
structure Hom (R A : PhiAlgebra.{w, u} E) where
  /-- The map of algebras. -/
  toAlgHom : R.ring →ₐ[E] A.ring
  /-- The map commutes with the Frobenius automorphisms. -/
  frob_apply : ∀ r, A.frob (toAlgHom r) = toAlgHom (R.frob r)

instance : Category (PhiAlgebra.{w, u} E) where
  Hom := Hom
  id R := ⟨.id E R.ring, fun _ => rfl⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, fun r =>
    (g.frob_apply _).trans (congrArg g.toAlgHom (f.frob_apply r))⟩

end PhiAlgebra

end ComplementaryLemmas
