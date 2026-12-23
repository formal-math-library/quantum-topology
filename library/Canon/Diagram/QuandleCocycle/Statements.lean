/-
Statements: invariance of the 2-cocycle state sum and its dependence on the cohomology class.
-/
import Canon.Diagram.QuandleCocycle
import Canon.Diagram.Presents
import Canon.Diagram.PlaneMoves
import Canon.Diagram.ReidemeisterEquivalence

/-!
# The quandle 2-cocycle invariant of oriented links: statements
-/

open scoped Manifold

namespace Diagram

universe u v

/-- **Invariance of the quandle `2`-cocycle state sum.**  Let `φ` be a `2`-cocycle of a finite
quandle.  Oriented diagrams that are related by isotopies and oriented Reidemeister moves have
equal state sums, both for codes and for plane diagrams with their codes; hence any two diagrams of
isotopic oriented links in `ℝ³` have equal state sums.

Catalogue: qt-thm-w-invariance-of-the-quandle-2-cocycle-state-sum-fo
First proved or stated (we believe): Carter, Jelsovsky, Kamada, Langford, Saito (1999), Quandle Cohomology and State-sum Invariants of Knotted Curves and Surfaces. -/
theorem quandleStateSum_invariant {X : Type u} [Quandle X] [Finite X] {G : Type v} [CommGroup G]
    (φ : X → X → G) (hφ : Quandle.IsTwoCocycle φ) :
    (∀ D D' : Σ P : PD, P.Orientation, PD.OrientedReidemeisterEquivalent Set.univ D D' →
      D.1.quandleStateSum φ D.2 = D'.1.quandleStateSum φ D'.2) ∧
      (∀ (k : ℕ) (E E' : PlaneDiagram k), E.OrientedReidemeisterEquivalent E' →
        ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
          P.Presents o E → P'.Presents o' E' →
            P.quandleStateSum φ o = P'.quandleStateSum φ o') ∧
      ∀ (k : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
        L.Equivalent L' →
        ∀ (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
          P.IsDiagramOf o L → P'.IsDiagramOf o' L' →
            P.quandleStateSum φ o = P'.quandleStateSum φ o' :=
  sorry

/-- **The state sum depends only on the cohomology class.**  Cohomologous `2`-cocycles of a finite
quandle have equal state sums on every oriented diagram; in particular they give equal invariants
of every oriented link, whichever diagram of it is taken for each.

Catalogue: qt-thm-w-quandle-2-cocycle-state-sums-depend-only-on-the
First proved or stated (we believe): Carter, Jelsovsky, Kamada, Langford, Saito (1999), Quandle Cohomology and State-sum Invariants of Knotted Curves and Surfaces. -/
theorem quandleStateSum_eq_of_areCohomologous {X : Type u} [Quandle X] [Finite X] {G : Type v}
    [CommGroup G] (φ φ' : X → X → G) (hφ : Quandle.IsTwoCocycle φ) (hφ' : Quandle.IsTwoCocycle φ')
    (h : Quandle.AreCohomologous φ φ') :
    (∀ (D : PD) (o : D.Orientation), D.quandleStateSum φ o = D.quandleStateSum φ' o) ∧
      ∀ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.IsDiagramOf o L → P'.IsDiagramOf o' L →
          P.quandleStateSum φ o = P'.quandleStateSum φ' o' :=
  sorry

end Diagram
