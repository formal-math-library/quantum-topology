import Canon.AlgebraicGeometry.Group.TorusFunctionField

/-!
# Positive rational functions on a split torus

A rational function on a split algebraic torus is positive when it lies in the smallest
subsemifield of the field of rational functions that contains the characters of the torus:
the smallest set of rational functions which contains the characters and is closed under
sums, products and inverses.

## Main definition

* `AlgebraicGeometry.torusOfLattice.IsPositive`: the rational function is positive.
-/

namespace AlgebraicGeometry.torusOfLattice

variable {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- A **positive rational function** on the split algebraic torus `X_Λ` of a lattice `Λ`, the
product of `n` copies of the multiplicative group when `Λ = ℤ ^ n`: an element of the field of
rational functions of the torus which lies in the smallest subsemifield containing the
characters of the torus, that is, in the smallest set of rational functions which contains
the characters and is closed under sums, products and inverses. A positive rational function is
thus a quotient of two sums of characters; subtraction is not allowed, and zero is not
positive.

See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
See more: fock-goncharov-cluster-ensembles p.3
See more: fock-goncharov-moduli-local-systems p.15
Convention: the torus is `torusOfLattice Λ` for a free abelian group `Λ` (`torusOfRank n` when `Λ = ℤ ^ n`); the character of `v ∈ Λ` is read as a rational function, the image `toFunctionField Λ (single v 1)` of the basis element of `v` in the ring of functions, the group ring of `Λ`. -/
inductive IsPositive : (torusOfLattice Λ).X.left.functionField → Prop
  /-- The characters of the torus are positive. -/
  | character (v : Λ) : IsPositive (toFunctionField Λ (AddMonoidAlgebra.single v 1))
  /-- The sum of two positive rational functions is positive. -/
  | add {f g : (torusOfLattice Λ).X.left.functionField} :
      IsPositive f → IsPositive g → IsPositive (f + g)
  /-- The product of two positive rational functions is positive. -/
  | mul {f g : (torusOfLattice Λ).X.left.functionField} :
      IsPositive f → IsPositive g → IsPositive (f * g)
  /-- The inverse of a positive rational function is positive. -/
  | inv {f : (torusOfLattice Λ).X.left.functionField} : IsPositive f → IsPositive f⁻¹

end AlgebraicGeometry.torusOfLattice
