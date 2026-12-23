/-
The quandle 2-cocycle invariant of oriented links: proofs.
-/
import Canon.Diagram.QuandleCocycle.Statements
import Canon.Lemmas.Diagram.QuandleStateSumCount
import Canon.Lemmas.Diagram.PresentsTriangle
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PlaneLift

/-!
# The quandle 2-cocycle invariant of oriented links: proofs

The state sum is determined by the numbers of colourings of each weight
(`Diagram.PD.quandleStateSum_eq_of_cocycleCount_eq`), which are invariant.
-/

open Quandles Quandle
open scoped Manifold

namespace Diagram

universe u v

/-- **Invariance of the quandle `2`-cocycle state sum**, proved.

Route: the source argues colouring by colouring and reduces the third move to one form with the
second move; here all forms are treated at once by signed colours, for which the weights of a
second move cancel and those of a third move are the cocycle identity
(`Diagram.PD.cocycleCount_eq_of_equivalent`).  The passage from Reidemeister moves to links, which
the source quotes, is `Diagram.PD.IsDiagramOf.orientedReidemeisterEquivalent`, and from plane
diagrams to codes
`Diagram.PlaneDiagram.OrientedReidemeisterEquivalent.orientedReidemeisterEquivalent_of_presents`. -/
theorem quandleStateSum_invariant_proved {X : Type u} [Quandle X] [Finite X] {G : Type v}
    [CommGroup G] (φ : X → X → G) (hφ : Quandle.IsTwoCocycle φ) :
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
            P.quandleStateSum φ o = P'.quandleStateSum φ o' := by
  have key : ∀ D D' : Σ P : PD, P.Orientation, PD.OrientedReidemeisterEquivalent Set.univ D D' →
      D.1.quandleStateSum φ D.2 = D'.1.quandleStateSum φ D'.2 := fun D D' h =>
    PD.quandleStateSum_eq_of_cocycleCount_eq
      (PD.cocycleCount_eq_of_equivalent hφ.1 hφ.2 h)
  refine ⟨key, fun k E E' h P o P' o' hP hP' =>
    key ⟨P, o⟩ ⟨P', o'⟩ (h.orientedReidemeisterEquivalent_of_presents hP hP'), ?_⟩
  rintro k L L' ⟨σ, hσ⟩ P o P' o' ⟨E, hP, hE⟩ hP'
  exact key ⟨P, o⟩ ⟨P', o'⟩ (PD.IsDiagramOf.orientedReidemeisterEquivalent
    ⟨E.reindex σ, hP.reindex σ, (hE.reindex σ).of_isotopic hσ⟩ hP')

/-- **The state sum depends only on the cohomology class**, proved.

Route: as in the source the two factors of the coboundary on every arc cancel
(`Diagram.PD.prod_cocycleWeight_eq_of_cohomologous`), here edge by edge, so the numbers of
colourings of each weight agree (`Diagram.PD.cocycleCount_eq_of_cohomologous`); for two diagrams
of one link this is combined with the invariance (`Diagram.PD.cocycleCount_eq_of_isDiagramOf`). -/
theorem quandleStateSum_eq_of_areCohomologous_proved {X : Type u} [Quandle X] [Finite X]
    {G : Type v} [CommGroup G] (φ φ' : X → X → G) (_hφ : Quandle.IsTwoCocycle φ)
    (hφ' : Quandle.IsTwoCocycle φ') (h : Quandle.AreCohomologous φ φ') :
    (∀ (D : PD) (o : D.Orientation), D.quandleStateSum φ o = D.quandleStateSum φ' o) ∧
      ∀ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
        (P : PD) (o : P.Orientation) (P' : PD) (o' : P'.Orientation),
        P.IsDiagramOf o L → P'.IsDiagramOf o' L →
          P.quandleStateSum φ o = P'.quandleStateSum φ' o' := by
  obtain ⟨ψ, hψ⟩ := h
  have key : ∀ (D : PD) (o : D.Orientation), D.quandleStateSum φ o = D.quandleStateSum φ' o :=
    fun D o => PD.quandleStateSum_eq_of_cocycleCount_eq
      (PD.cocycleCount_eq_of_cohomologous hψ D o)
  exact ⟨key, fun k L P o P' o' hP hP' => (key P o).trans
    (PD.quandleStateSum_eq_of_cocycleCount_eq
      (PD.cocycleCount_eq_of_isDiagramOf hφ'.1 hφ'.2 hP hP'))⟩

end Diagram
