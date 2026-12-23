/-
The Ozsváth–Szabó τ-invariant of a knot, read from its grid diagrams.
-/
import Canon.Grid.HatTau
import Canon.Grid.Link

/-!
# The invariant `τ` of a knot through grid diagrams

By the theorem of Manolescu, Ozsváth and Sarkar the invariant `τ` of a knot in the three-sphere is
the least level of the filtered complex `Ĉ(G)` of a grid diagram `G` of the knot whose inclusion
is non-zero on homology.  This gives a combinatorial form of the invariant.

## Main definitions

* `KnotFloer.IsGridTau K m`: the integer `m` is the invariant `τ` of `K`, computed by grid
  diagrams.
-/

open scoped Manifold

namespace KnotFloer

/-- The integer `m` is the **Ozsváth–Szabó invariant `τ`** of the oriented knot `K` in the
three-sphere, computed combinatorially: `K` is presented by some grid diagram, and on every grid
diagram `G` presenting it `m` is the least level of `Ĉ(G)` whose inclusion is non-zero on
homology (`Grid.Diagram.IsHatTau`).

See more: manolescu-ozsvath-sarkar-combinatorial p.18
Convention: grid diagrams over the field with two elements stand for the Heegaard diagrams of `KnotFloer.IsTau`, their agreement being the theorem of Manolescu, Ozsváth and Sarkar; every presenting diagram must give `m`, and that such an `m` exists and is unique is proved, not built in. -/
def IsGridTau (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ) :
    Prop :=
  (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
    ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K → G.IsHatTau m

end KnotFloer
