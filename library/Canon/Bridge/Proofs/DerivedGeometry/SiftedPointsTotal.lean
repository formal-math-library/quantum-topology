import Canon.Bridge.Proofs.InfinityCat.Sifted.FiniteStages
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramPointsTotal

/-!
# The points of the algebra of a sifted diagram of polynomial algebras

For a diagram of polynomial algebras of sifted shape, the pairs of a simplex and a map from a
polynomial algebra `a` to the algebra of its first vertex are weakly equivalent to the points at
`a` of the simplicial algebra of the diagram: points at `a` are a finitary functor.

## Main results

* `DerivedGeometry.isWeakEquivalence_diagramPointsTotalMap`
-/

universe u

open CategoryTheory Simplicial InfinityCat

namespace DerivedGeometry

/-- For a sifted shape the points at a polynomial algebra of the algebra of a diagram are weakly
equivalent to the pairs of a simplex and a point of its algebra. -/
theorem isWeakEquivalence_diagramPointsTotalMap {k : Type u} [CommRing k] {K : SSet.{u}}
    (p : K ⟶ nerve (PolynomialAlgebraCat k)) (hK : IsSifted K) (a : PolynomialAlgebraCat k) :
    Canon.IsWeakEquivalence (diagramPointsTotalMap p a) := by
  have hK' : IsSifted (FiniteStages.indexSet (diagramCoproducts p)) :=
    (indexSet_diagramCoproducts p).symm ▸ hK
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← singleValuesMap_ι p a]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (FiniteStages.isWeakEquivalence_singleValuesι (isFinitary_coproductPoints a)
      (preservesStart_diagramCoproducts p) hK')

end DerivedGeometry
