/-
The universal property of the stated skein algebra.
-/
import Canon.Export.Skein.StatedInvariant

/-!
# Homomorphisms from the stated skein algebra

The statement that a function on stated tangles obeying the rules of the stated skein algebra
extends to exactly one homomorphism of algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **The universal property of the stated skein algebra.**  Let `F` be an oriented surface with
boundary, such as a punctured bordered surface, `R` a commutative ring, `u` a unit of `R` and `B`
an `R`-algebra.  A function from the stated tangles of `F` to `B` that is invariant under
isotopy, sends the empty tangle to `1` and stacking to the product, and satisfies the skein, loop
and boundary relations at `q ^ (1/2) = u`, gives a unique homomorphism of `R`-algebras from the
stated skein algebra to `B` that takes the class of each stated tangle to the value of the
function.

Catalogue: qt-thm-w-export-existsunique-alghom -/
theorem existsUnique_algHom {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {R : Type*} [CommRing R] (u : Rˣ) {B : Type*} [Ring B]
    [Algebra R B] (v : Skein.StatedSurfaceTangle (𝓡∂ 2) F → B)
    (hv : IsStatedSkeinInvariant o u v) :
    ∃! f : Skein.StatedSkein o R u →ₐ[R] B, ∀ α, f (Skein.StatedSkein.mk o R u α) = v α :=
  sorry

end Export
