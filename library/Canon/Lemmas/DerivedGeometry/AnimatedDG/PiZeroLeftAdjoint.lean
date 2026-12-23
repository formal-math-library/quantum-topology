import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.InfinityCat.AdjunctionUnit

/-!
# The algebra of components is a left adjoint

## Main results

* `DerivedGeometry.isLeftAdjoint_piZero`: `π₀` is left adjoint to the embedding of commutative
  algebras in animated algebras.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

/-- **`π₀` is left adjoint** to the functor that takes a commutative algebra to its discrete
animated algebra. -/
theorem isLeftAdjoint_piZero (k : Type u) [CommRing k] :
    InfinityCat.IsLeftAdjoint (animatedAlgebras.piZero k) (animatedAlgebras.ofAlgebraFunctor k) := by
  obtain ⟨_, _, ⟨adj⟩⟩ := exists_adjunction_piZero (k := k)
  exact ⟨_, adj.isUnitTransformation⟩

end DerivedGeometry
