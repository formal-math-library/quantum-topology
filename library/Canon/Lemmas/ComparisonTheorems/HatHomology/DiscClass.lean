/-
The classes of discs between two generators of a pointed diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk

/-!
# Classes of discs of a pointed diagram

A short name for the homotopy classes of Whitney discs between two generators of a diagram.

## Main definitions

* `ComparisonTheorems.HatHomology.DiscClass D x y`: the classes from `x` to `y`.
-/

open Set HeegaardFloer FloerAnalysis

namespace ComparisonTheorems.HatHomology

/-- The classes of Whitney discs between two generators of a pointed diagram. -/
abbrev DiscClass (D : PointedDiagram) (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y

end ComparisonTheorems.HatHomology
