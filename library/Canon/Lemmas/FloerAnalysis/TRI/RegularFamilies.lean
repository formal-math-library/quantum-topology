/-
Generic families over the triangle have regular triangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleNearbySections
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularityOpen

/-!
# Regular families over the triangle

Chart families exist along every triangle, nearby triangles of a piece are nearby sections and so
regularity is open in each piece.  Given coefficients and Fredholm linearisations, all triangles of
a generic family are therefore regular (Ozsváth and Szabó, Section 8.2).

## Main results

* `FloerAnalysis.MultiAnalyticData.holdsForGenericTriangleFamily_hasRegularTriangles`.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A generic family has regular triangles.** -/
theorem holdsForGenericTriangleFamily_hasRegularTriangles (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : ∀ T, 1 ≤ T → HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p) :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac
      (HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p) := by
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  have hsec := fun T (k : ℕ) =>
    Δ.hasNearbySections_trianglePieceSet (j := j) (Jab := Jab) (Jbc := Jbc) (Jac := Jac) (T := T)
      (he i l hil) (p := p) hp' (K := (k : ℝ) + 1) (by positivity)
  exact Δ.holdsForGenericTriangleFamily_of_inputs hij hjl hil hab hbc hac he hp hp'
    (fun T _ => Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' T) hcoef hfred
    (fun T _ => hsec T)
    (fun T hT k => isRegularityOpen_triangle hp hp' (he j i hij.symm).finite_inter
      (he l j hjl.symm).finite_inter (he l i hil.symm).finite_inter (hcoef T hT) (hfred T hT)
      (fun _ _ ⟨x, _, y, _, v, _, hW, hs, heq, _⟩ => ⟨x, y, v, hW, hs, heq⟩) (hsec T k))
    fun _ _ _ h => Δ.hasRegularTriangles_of_pieces hij hjl hil hab hbc hac he h

end FloerAnalysis.MultiAnalyticData
