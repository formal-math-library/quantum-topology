/-
What the model computations take from the theory of nice diagrams.
-/
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# Inputs from nice diagrams

In a nice diagram a basepoint-free class of index one with non-negative domain is an empty bigon
or square: the classification of positive domains, with the index formula for the hypothesis on
the measures.  The computations in band pairs and in the nice model of a slide ask for this form.

## Main results

* `FloerAnalysis.HS.isEmptyPolygon_of_class`: the classification for classes.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.HS

/-- **The polygons of a nice diagram**: a basepoint-free class of index one with a non-negative
domain is an empty bigon or square. -/
theorem isEmptyPolygon_of_class {D : PointedDiagram}
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
    (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (f : D.Surface → ℤ) (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) :
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f :=
  Cells.isEmptyPolygon_of_index_one hnice hf hpos
    (fun m => (hw m _).1 ((hf _ (D.w_notMem m) _).2 rfl))
    (D.maslovIndex_eq_measures x y hμ hf)

end FloerAnalysis.HS
