/-
Biholomorphic maps between the complex points of algebras.
-/
import Canon.AlgebraicGeometry.Analytic.HolomorphicExtension

/-!
# Biholomorphic maps

The complex points of a finitely generated reduced `ℂ`-algebra form a closed analytic subspace of
some `ℂᵐ`.  A map to it is holomorphic when its coordinates are, and biholomorphic when it has an
inverse that is holomorphic too.

## Main definition

* `FurtherTheory.IsBiholomorphic φ`: the bijection `φ` of complex points is biholomorphic.
-/

namespace FurtherTheory

variable {A B : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- The bijection `φ` from the complex points of `A` to those of `B` is **biholomorphic**: it and
its inverse are holomorphic maps.  A map to the complex points of an algebra is holomorphic when
the value of each element of the algebra at the image is a holomorphic function of the point; it is
enough to know this for generators, whose values are the coordinates of the image.

Original citation: Gunning, Rossi, Analytic Functions of Several Complex Variables.
See more: Lebl, Guide to Cultivating Complex Analysis; Lebl, Tasty Bits of Several Complex Variables,
Definition 1.4.1
Convention: the definition is read for any two commutative `ℂ`-algebras; their points are analytic spaces when the algebras are finitely generated and reduced. -/
def IsBiholomorphic (φ : (A →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ)) : Prop :=
  (∀ b : B, (fun χ => φ χ b) ∈ Algebra.holomorphicFunctions A) ∧
    ∀ a : A, (fun ψ => φ.symm ψ a) ∈ Algebra.holomorphicFunctions B

end FurtherTheory
