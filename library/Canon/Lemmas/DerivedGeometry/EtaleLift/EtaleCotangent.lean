import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnramifiedCotangent

/-!
# The cotangent complex of an étale map is zero

When passing from dg algebras to animated algebras is an equivalence, an étale map is coCartesian
for `π₀`; being unramified on `π₀`, it then has the zero module as a cotangent complex.

## Main results

* `DerivedGeometry.Cotangent.exists_isCotangentComplex_isZero_of_isEtale`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Cotangent

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The cotangent complex of an étale map is zero.** -/
theorem exists_isCotangentComplex_isZero_of_isEtale
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {f : (animatedAlgebraMaps k) _⦋0⦌}
    (he : animatedAlgebras.IsEtale (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ d : (derivationsOf f) _⦋0⦌, IsCotangentComplex f d ∧
      animatedModules.IsZero (derivationsOf.pair d) := by
  refine exists_isCotangentComplex_isZero
    (animatedAlgebras.isCoCartesianEdge_of_isEtale hT (e := SSet.Edge.mk _ rfl rfl) he) ?_
  exact RingHom.Etale.formallyUnramified _ he.2

end DerivedGeometry.Cotangent
