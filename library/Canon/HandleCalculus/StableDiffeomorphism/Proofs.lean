/-
Proof of Wall's theorem on stable diffeomorphism.
-/
import Canon.HandleCalculus.StableDiffeomorphism.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Main

/-!
# Proof of Wall's theorem on stable diffeomorphism

* `HandleCalculus.isStablyDiffeomorphic_of_simplyConnected_of_isometry_proved`
-/

open AlgebraicTopology BordismB CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Wall's stable diffeomorphism theorem**, proved.

Route: in place of Wall's h-cobordism between manifolds with one form there is an oriented bordism
between sums with projective planes.  Its Morse functions give surgeries on circles, and as turns
bound in such sums, they are stably diffeomorphic as soon as their Euler characteristics and
signatures agree (`FurtherTheorems.StableTheory.isStablyDiffeomorphic_of_sameImageClass`).  So a simply
connected manifold is stably a sum of projective planes (`Wall.isPlanesStable_of_simplyConnected`).
Counting planes by the forms leaves one pair of planes (`Wall.exists_planesPair`); Wall's
diffeomorphisms of a stabilised manifold realising isometries (`Wall.exists_orbitDiffeomorph`) give
two spheres with one class (`Wall.exists_spherePair`).
`Wall.IsSpherePair.exists_whitneyStep_of_odd` removes their crossings by Whitney moves after
surgery on the Whitney circles, and `Wall.IsSpherePair.isStablyDiffeomorphic_of_disjoint`
concludes for disjoint spheres by surgery on an even presentation of a level between them. -/
theorem isStablyDiffeomorphic_of_simplyConnected_of_isometry_proved
    (X Y : BordismB (𝟙_ (BordismB.ClosedOrientedManifold 3))
      (𝟙_ (BordismB.ClosedOrientedManifold 3)))
    [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] :
    (∃ P, Manifold.IsHomologyIntersectionForm X.orientation (k := 2) P) ∧
      ∀ P Q, Manifold.IsHomologyIntersectionForm X.orientation (k := 2) P →
        Manifold.IsHomologyIntersectionForm Y.orientation (k := 2) Q →
        ∀ φ : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X.carrier)) ≃ₗ[ℤ]
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y.carrier)),
          (∀ x y, Q (φ x) (φ y) = P x y) → X.IsStablyDiffeomorphic Y :=
  ⟨let ⟨Q, hQ, _⟩ :=
      Wall.existsUnique_form (M := (show Wall.ClosedFour from X).carrier) X.orientation;
    ⟨Q, hQ⟩,
    fun P Q hP hQ φ hφ => Wall.isStablyDiffeomorphic_of_formsIsometric (X := X) (Y := Y)
      ⟨P, Q, φ, hP, hQ, Wall.form_injective (W := X) hP, hφ⟩⟩

end HandleCalculus
