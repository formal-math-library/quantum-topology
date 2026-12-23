/-
The Khovanov homologies of the two trefoils differ.
-/
import Canon.Khovanov.Detection.Statements
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Khovanov.TrefoilRank

/-!
# Khovanov homology tells the two trefoils apart

The left-handed trefoil has homology in the bidegree `(-3, -9)`; the right-handed one, which has
a positive diagram, has none in negative height.

## Main results

* `KhovanovB.false_of_right_left`: the two homologies differ in that bidegree.
-/

open scoped Manifold DirectSum
open Metric

namespace KhovanovB

open Diagram

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- The left-handed trefoil has homology in the bidegree `(-3, -9)`, the right-handed one has
none. -/
theorem false_of_right_left (hD : D.IsDiagramOfSphere o Knot.leftTrefoil.toSphere)
    (hD' : D'.IsDiagramOfSphere o' Knot.rightTrefoil.toSphere)
    (h : Nonempty (homology (ZMod 2) D o (-3) (-9) ≃ₗ[ZMod 2]
      homology (ZMod 2) D' o' (-3) (-9))) : False := by
  obtain ⟨P, q, hP, hpos⟩ := PD.exists_isDiagramOfSphere_rightTrefoil_isPositive
  obtain ⟨e'⟩ := nonempty_homologyEquiv_of_planarChain (ZMod 2)
    (hD'.planarChain_of_isotopic (Knot.Link.IsotopicB.refl _) hP) (-3) (-9)
  obtain ⟨e⟩ := h
  have h1 := (e.trans e').finrank_eq
  have hneg : (Finset.univ.filter fun c : Fin P.numCrossings => P.sign q c = -1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    exact absurd ((hpos c).symm.trans hc) (by decide)
  rw [finrank_homology_of_isDiagramOfSphere_leftTrefoil D o hD,
    finrank_homology_eq_zero_of_height (ZMod 2) q _ _ (Or.inl (by rw [hneg]; norm_num))] at h1
  norm_num at h1

end KhovanovB
