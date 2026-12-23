import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Presentation
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Taking sections on an open is exact, natural in the open

The sum over the weights of the sections on an open preserves homology and finite limits and
colimits, and restriction to a smaller open is natural in the module.

## Main definitions

* `AlgebraicGeometry.GradedRingDiagram.totResNat`: restriction, natural in the module.
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- Restriction to a smaller open, natural in the module. -/
def totResNat {U V : P} (h : U ≤ V) :
    totFunctor (X := X) U ⟶ totFunctor V ⋙ ModuleCat.restrictScalars (X.res h).toRingHom where
  app M := totResHom M h
  naturality _ _ φ := ModuleCat.hom_ext <| LinearMap.ext fun y => (totRes_totMap h φ y).symm

instance (U : P) : PreservesFiniteLimits (totFunctor (X := X) U) := by
  have := ((Functor.exact_tfae (totFunctor (X := X) U)).out 1 3).mp (exact_map_totFunctor U)
  exact this.1

instance (U : P) : PreservesFiniteColimits (totFunctor (X := X) U) := by
  have := ((Functor.exact_tfae (totFunctor (X := X) U)).out 1 3).mp (exact_map_totFunctor U)
  exact this.2

instance (U : P) : (totFunctor (X := X) U).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (exact_map_totFunctor U)

end AlgebraicGeometry.GradedRingDiagram
