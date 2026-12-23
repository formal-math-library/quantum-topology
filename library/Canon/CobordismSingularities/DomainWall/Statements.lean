import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.NaturalHomotopy
import Canon.HigherCat.WeakEquivalence

/-!
# Two points as link give domain walls

The bordisms of manifolds with the datum of domain walls are compared with the framed bordisms
with a domain wall.
-/

namespace CobordismSingularities

open CategoryTheory HigherCat HigherBord CobordismProgram

/-- **Singular bordisms with two points as link are bordisms with a domain wall.**  There is a
span of maps of `Γ`-objects from one diagram to the bordisms of the datum of length one with two
labels and two points as link and to the framed bordisms with a domain wall, both weak homotopy
equivalences at every value and every multi-index, and for either side a map from the framed
bordisms into the apex that gives, up to natural homotopy, the framed bordisms labelled by that
side and the framed bordisms put on that side of the wall.

Catalogue: qt-thm-w-test-singularities-recover-walls

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: a zigzag of levelwise weak equivalences of diagrams is given as one span, to which every zigzag shortens; compatibility is by maps into the apex; true is +; the source's n ≥ 1 is n + 1; framed variation; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem exists_levelwise_weakEquivalence_wallBord (n : ℕ) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
      (f : W ⟶ (wallDatum n).bord) (g : W ⟶ PBordFrWallGamma n (n + 1)),
      (∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((f.app m).app K) ∧ IsWeakEquivalence ((g.app m).app K)) ∧
      ∀ s : Bool, ∃ h : PBordFrGamma (n + 1) (n + 1) ⟶ W,
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f))
          (Functor.uncurry.map ((wallDatum n).baseInclusion s)) ∧
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g))
          (Functor.uncurry.map (wallSideInclusion n s)) :=
  sorry

end CobordismSingularities
