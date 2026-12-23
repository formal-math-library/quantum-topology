/-
Surgery semisimple four-dimensional theories do not see exotic smooth structures.
-/
import Canon.Bordism.SurgerySemisimple.Proofs.Homeomorphic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Main

/-!
# Surgery semisimple theories do not see exotic smooth structures

* `BordismB.TQFT.partitionFunction_eq_of_homeomorphPreserves_of_isSurgerySemisimple`: a surgery
  semisimple theory has the same value on homeomorphic closed 4-manifolds.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BordismB

namespace TQFT

/-- **Surgery semisimple theories do not see exotic smooth structures.**  In these theories a
surgery on a circle can be undone by a point operator.  This is another condition than the
semisimplicity `BordismB.TQFT.IsSemisimple` of the source's theorem.

Route: where the source cites Gompf's theorem that homeomorphic manifolds are stably diffeomorphic
and the invariance of semisimple theories under that relation, the argument here runs through
surgeries on circles, with no smoothing theory.  The numbers of positive and negative squares less
the first Betti number are invariant under homeomorphisms
(`HandleCalculus.Wall.HasCounts.of_homeomorph`).  Two connected manifolds with the same numbers
become equivalent by equally many surgeries on circles
(`HandleCalculus.Wall.exists_isSurgeries_equiv`), as surgeries make them odd and simply connected
(`HandleCalculus.Wall.exists_surgeries_simplyConnected`) and such manifolds are stably sums of
planes (`HandleCalculus.Wall.isPlanesStable_of_simplyConnected`, in place of Wall's and Kreck's
classification).  A surgery semisimple theory does not lose information in such surgeries
(`map_eq_of_isSurgeries`), and manifolds which are not connected go component by component
(`partitionFunction_eq_of_forall_connected`). -/
theorem partitionFunction_eq_of_homeomorphPreserves_of_isSurgerySemisimple {k : Type u} [Field k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSurgerySemisimple)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    Z.partitionFunction M = Z.partitionFunction N :=
  partitionFunction_eq_of_isPlanesStable
    (fun _ _ => HandleCalculus.Wall.isPlanesStable_of_simplyConnected) Z hZ M N h hh

end TQFT

end BordismB
