/-
The counts of a rigid admissible code are its counts of polygons.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexCode
import Canon.Lemmas.FloerAnalysis.HAT.CodeBridge
import Canon.Lemmas.FloerAnalysis.HAT.CodePolygons

/-!
# The counts of domains and the hat differential

In a rigid admissible code the non-negative domains of index one are the bigons and squares, so
the matrix of their counts gives the differential of the code and its homology.

Sarkar and Wang, *An algorithm for computing some Heegaard Floer homologies*, Theorem 3.3.

## Main results

* `FloerAnalysis.Gadget.countMatrix_eq_polygonCount`: the entries.
* `FloerAnalysis.Gadget.linearEquivFunOnFinite_rowMap_countMatrix`: the differential.
* `FloerAnalysis.Gadget.nonempty_hatHomology_equiv`: the homology.
-/

open Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} (hc : IsDartCode edge circ) (hgood : IsRigidBase edge P)
  (hadm : IsAdmissibleCode edge P)

include hgood hadm

/-- An entry of the matrix of counts is a count of polygons. -/
theorem countMatrix_eq_polygonCount (x y : Gen circ) :
    countMatrix hc P x y = (polygonCount edge P x.1 y.1 : ZMod 2) := by
  rw [CodeDarts.polygonCount_eq_ncard hc hgood.faces hadm x.2 y.2 hgood.jumps]
  rfl

/-- On functions the matrix of counts is the differential of the code. -/
theorem linearEquivFunOnFinite_rowMap_countMatrix (v : Gen circ →₀ ZMod 2) :
    Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Gen circ) (rowMap (countMatrix hc P) v) =
      hatDifferential edge circ P (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) _ v) := by
  rw [linearEquivFunOnFinite_rowMap, hatDifferential]
  refine LinearMap.congr_fun (congrArg Matrix.mulVecLin (Matrix.ext fun y x => ?_)) _
  simp [countMatrix_eq_polygonCount hc hgood hadm]

/-- The matrix of counts has the homology of the code. -/
theorem nonempty_hatHomology_equiv :
    Nonempty (hatHomology edge circ P ≃ₗ[ZMod 2]
      differentialHomology (rowMap (countMatrix hc P))) :=
  CodeBridge.nonempty_equiv_differentialHomology edge circ P (Equiv.refl _) _ fun x y => by
    rw [Equiv.refl_apply, Equiv.refl_apply, rowMap_single_apply,
      countMatrix_eq_polygonCount hc hgood hadm]

end FloerAnalysis.Gadget
