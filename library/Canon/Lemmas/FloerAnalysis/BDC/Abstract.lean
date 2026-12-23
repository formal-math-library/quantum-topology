/-
Entries of the components of a complex over positions.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Counts
import Canon.Lemmas.FloerAnalysis.BDC.KhovanovPage

/-!
# Components of a complex over positions

The component of a differential between two sets of positions has the entries of the differential.

## Main results

* `FloerAnalysis.BDC.component_single_apply`.
-/

namespace FloerAnalysis.BDC

open HeegaardFloer CubeComplex

/-- An entry of a component is an entry of the differential. -/
theorem component_single_apply {X P : Type*} {pos : X → P}
    (d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)) {A B : Set P} (a : {x // pos x ∈ A})
    (b : {x // pos x ∈ B}) :
    component pos d A B (Finsupp.single a 1) b = d (Finsupp.single a.1 1) b.1 := by
  change d (Finsupp.mapDomain Subtype.val (Finsupp.single a 1)) b.1 = _
  rw [Finsupp.mapDomain_single]

end FloerAnalysis.BDC
