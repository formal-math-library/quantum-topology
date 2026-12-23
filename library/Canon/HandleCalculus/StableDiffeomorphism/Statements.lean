/-
Stable diffeomorphism of simply connected closed four-manifolds.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.StablyDiffeomorphic
import Canon.Manifold.HomologyIntersectionForm
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Wall's theorem on stable diffeomorphism

* `HandleCalculus.isStablyDiffeomorphic_of_simplyConnected_of_isometry`: simply connected closed
  oriented smooth 4-manifolds with isomorphic intersection forms become diffeomorphic after sums
  with the same number of copies of `S² × S²`.
-/

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Wall's stable diffeomorphism theorem.**  A closed simply connected oriented smooth
4-manifold has an intersection form on `H₂( ; ℤ)`.  If the forms `P` of `X` and `Q` of `Y` are
isomorphic, a linear equivalence of the second homology groups carrying one to the other, then for
some `k ≥ 0` the connected sums of `X` and of `Y` with `k` copies of `S² × S²` are diffeomorphic
by a map which preserves orientation.

Convention: a closed 4-manifold is a bordism from the empty 3-manifold to itself.

Catalogue: qt-thm-w-step-stable-diffeomorphism-of-simply-connected-four-manifolds -/
theorem isStablyDiffeomorphic_of_simplyConnected_of_isometry
    (X Y : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] :
    (∃ P, Manifold.IsHomologyIntersectionForm X.orientation (k := 2) P) ∧
      ∀ P Q, Manifold.IsHomologyIntersectionForm X.orientation (k := 2) P →
        Manifold.IsHomologyIntersectionForm Y.orientation (k := 2) Q →
        ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X.carrier)) ≃ₗ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y.carrier)),
          (∀ x y, Q (φ x) (φ y) = P x y) → X.IsStablyDiffeomorphic Y :=
  sorry

end HandleCalculus
