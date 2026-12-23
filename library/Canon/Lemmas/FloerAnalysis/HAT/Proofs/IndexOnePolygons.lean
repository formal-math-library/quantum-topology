/-
The non-negative domains of index one of a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.HAT.IndexOneDomains
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# Domains of index one of a nice diagram

On a nice diagram the index of a domain is the sum of its measures at the corners and of the Euler
measure, so a non-negative domain of index one that avoids the basepoints is an empty bigon or
square.

## Main results

* `FloerAnalysis.CodeCells.indexOneDomainsArePolygons`: the shape of these domains.
-/

open Set
open FloerAnalysis.NICE (circlePoint arc norm_of_mem_arc IsDiscMap exists_isDiscMap)
open scoped Real

namespace FloerAnalysis

namespace CodeCells

open Cells (cellPair)

variable {D : PointedDiagram}

/-- **On a nice diagram every non-negative domain of index one avoiding the basepoints is an
empty bigon or square.** -/
theorem indexOneDomainsArePolygons
    (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w)) :
    IndexOneDomainsArePolygons D := fun x y φ f hf hw hμ hpos =>
  Cells.isEmptyPolygon_of_index_one hnice hf hpos
    ((hf.isWFree_iff fun m => D.w_notMem m).1 hw) (D.maslovIndex_eq_measures x y hμ hf)

end CodeCells

end FloerAnalysis
