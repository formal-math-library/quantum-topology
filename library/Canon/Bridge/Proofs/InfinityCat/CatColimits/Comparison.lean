import Canon.Bridge.Proofs.InfinityCat.CatColimits.SimplexLast
import Canon.Lemmas.InfinityCat.CatColimits.TransportCocone
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# Maps out of elements that invert transport are cocones

The natural map from maps out of elements that invert transport to cocones is an equivalence on
every shape as soon as it is one over every point: over a simplex both sides restrict by
equivalences to the last vertex, and equivalences are checked on simplices.

## Main results

* `InfinityCat.isEquivalence_toCocones_simplex`, `InfinityCat.isEquivalence_toCocones`.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- If the comparison is an equivalence over points, it is one over simplices. -/
theorem isEquivalence_toCocones_simplex
    (h₀ : ∀ t : (Δ[0] : SSet.{w}) ⟶ K, IsEquivalence ((toCocones p T).app (op (Over.mk t))))
    (n : ℕ) (s : (Δ[n] : SSet.{w}) ⟶ K) :
    IsEquivalence ((toCocones p T).app (op (Over.mk s))) := by
  refine (isEquivalence_coconeFamily_last p T s).of_comp_right ?_
  rw [← (toCocones p T).naturality (lastOver s).op]
  exact (isEquivalence_transportFamily_last p T s).comp (h₀ _)

/-- If the comparison is an equivalence over points, it is one over every shape. -/
theorem isEquivalence_toCocones
    (h₀ : ∀ t : (Δ[0] : SSet.{w}) ⟶ K, IsEquivalence ((toCocones p T).app (op (Over.mk t))))
    (L : Over K) : IsEquivalence ((toCocones p T).app (op L)) := by
  have := kanComplex_transportFamily p T
  have := kanComplex_coconeFamily p T
  exact CatLimits.isEquivalence_app_of_simplices (toCocones p T)
    (isGluedOnSimplices_transportFamily p T) (isGluedOnSimplices_coconeFamily p T)
    (isIsofibration_transportFamily_boundary p T) (isIsofibration_coconeFamily_boundary p T)
    (isEquivalence_toCocones_simplex p T h₀) L

end InfinityCat
