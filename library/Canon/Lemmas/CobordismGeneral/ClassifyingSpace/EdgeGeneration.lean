import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.SimplexGeneration
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.SimplexTracks

/-!
# Edge paths generate the fundamental groupoid between vertices

Every arrow of the fundamental groupoid of the realisation of a simplicial set between the points
at two vertices is a composite of classes of edge paths and their inverses.

## Main results

* `CobordismGeneral.Monodromy.forall_of_edgePath`: a property of arrows that is closed under
  composition and inverses and holds of edge paths holds of all arrows between vertices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace CobordismGeneral.Monodromy

/-- A property of arrows of the fundamental groupoid of a realisation that is closed under
composition and inverses and holds of the paths along edges holds of every arrow between the
points at vertices. -/
theorem forall_of_edgePath {X : SSet.{u}}
    (P : MorphismProperty (FundamentalGroupoid (SSet.toTop.obj X)))
    (hcomp : ∀ {a b c} (g : a ⟶ b) (h : b ⟶ c), P g → P h → P (g ≫ h))
    (hinv : ∀ {a b} (g : a ⟶ b), P g → P (inv g))
    (hedge : ∀ s : X _⦋1⦌,
      P (X := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 0)))
        (Y := FundamentalGroupoid.mk (X.toTopVertex (HigherCat.vertex s 1)))
        (Path.Homotopic.Quotient.mk (edgePath s)))
    (v w : X _⦋0⦌) (g : FundamentalGroupoid.mk (X.toTopVertex v) ⟶
      FundamentalGroupoid.mk (X.toTopVertex w)) : P g := by
  obtain ⟨Q, hQcomp, hQinv, hQsimp, hQP⟩ := exists_tracks P hcomp hinv hedge
  exact hQP v w g (forall_of_simplexArrows hQcomp hQinv hQsimp g)

end CobordismGeneral.Monodromy
