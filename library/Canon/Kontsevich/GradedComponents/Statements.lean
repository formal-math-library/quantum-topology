/-
The graded components of the final Kontsevich integral are Vassiliev invariants.
-/
import Canon.Kontsevich.Normalized
import Canon.Knot.FiniteType

/-!
# The graded components of the final Kontsevich integral

The final Kontsevich integral `I(K)` of a knot is a formal series of chord diagrams, an element
of the graded completion of the space of chord diagrams; its component of degree `n` is a function
of knots with values in the space of chord diagrams with `n` chords. The statement of this file is
that this function is a Vassiliev invariant of order at most `n`.
-/

open scoped Manifold

namespace Kontsevich

/-- **The graded components of the Kontsevich integral are Vassiliev invariants.** The final
Kontsevich integral `I(K)` of a knot `K` in `ℝ³` takes its values in the graded completion of the
space of chord diagrams with complex coefficients. For every `n`, its component `I_n(K)` of
degree `n`, an element of the complex vector space of chord diagrams with `n` chords, is a
Vassiliev invariant of knots of order at most `n`: the function `K ↦ I_n(K)` takes the same value
on isotopic knots, and its extension to singular knots by the Vassiliev skein relation vanishes on
every singular knot with more than `n` double points.

Catalogue: qt-cor-the-nth-graded-piece-in-k-of-i-k-is-a-vassiliev-invariant-of
First proved or stated (we believe): Kontsevich (1993), Vassiliev's knot invariants. -/
theorem isVassilievOfOrderLE_finalIntegral (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n
      ((fun x => x n : ChordDiagram.Completed ℂ 1 → ChordDiagram.ReducedSpace.degree ℂ 1 n) ∘
        (finalIntegral :
          Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
            ChordDiagram.Completed ℂ 1)) :=
  sorry

end Kontsevich
