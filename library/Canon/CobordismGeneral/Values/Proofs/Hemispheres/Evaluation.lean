import Canon.CobordismGeneral.Slices.Proofs.Evaluation

/-!
# Maps seen as equivalences from one vertex

When evaluation at a vertex and at its image under a map are weak equivalences into a diagram,
restriction along the map is one.

## Main results

* `CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex`
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism CobordismLow
open CobordismLow.Slices (elementMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- A map along which evaluation at a vertex and at its image are equivalences is seen as an
equivalence. -/
theorem isWeakEquivalence_precomp_of_vertex {N : ℕ} {X Y M : Local.Diagram N} (f : X ⟶ Y)
    {d : Local.Index N} (x : (X.obj d) _⦋0⦌)
    (hx : Canon.IsWeakEquivalence (mapSpace.precomp (elementMap x) M))
    (hy : Canon.IsWeakEquivalence
      (mapSpace.precomp (elementMap ((f.app d).app (op ⦋0⦌) x)) M)) :
    Canon.IsWeakEquivalence (mapSpace.precomp f M) := by
  rw [← Slices.elementMap_comp x f, Canon.mapSpace.precomp_comp] at hy
  exact (Canon.IsWeakEquivalence.comp_iff_left hx).1 hy

end CobordismGeneral.Values
