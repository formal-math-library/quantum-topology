import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.VanishingValues

/-!
# Truncated algebras and homotopy discrete values

## Main results

* `DerivedGeometry.animatedAlgebras.isTruncated_zero_iff`: `0`-truncated means that all values
  are homotopy discrete.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k] (v : (animatedAlgebras k) _⦋0⦌)

/-- An animated algebra is `0`-truncated exactly when all its values are homotopy discrete. -/
theorem isTruncated_zero_iff :
    IsTruncated 0 v ↔ ∀ a, IsHomotopyEquivalence
      (componentsUnit (valueKan k (SSet.homOfVertex v.1) a)).hom :=
  forall_subsingleton_homotopyGroup_iff v

end DerivedGeometry.animatedAlgebras
