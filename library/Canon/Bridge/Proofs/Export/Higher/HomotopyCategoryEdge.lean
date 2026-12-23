import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Isomorphisms of the homotopy category in a quasicategory

An edge of a quasicategory whose class is an isomorphism of the homotopy category of the
2-truncation is an equivalence edge of the older part of the library.

## Main results

* `Export.Higher.isEquivalenceEdge_of_isIso_homMk`
-/

universe u

open CategoryTheory Simplicial Opposite
open SSet.Truncated (HomotopyCategory HomotopyCategory₂)

namespace Export.Higher

/-- In a quasicategory an edge whose class in the homotopy category of the 2-truncation is an
isomorphism is an equivalence edge. -/
theorem isEquivalenceEdge_of_isIso_homMk {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (e : SSet.Edge x y) (h : IsIso (HomotopyCategory.homMk e.toTruncated)) :
    SSet.IsEquivalenceEdge_o e := by
  rw [Canon.isEquivalenceEdge_iff_isIso_homMk]
  have h' := Functor.map_isIso (HomotopyCategory.lift (fun v => HomotopyCategory₂.mk v)
      (fun f => HomotopyCategory₂.homMk f) (fun v => HomotopyCategory₂.homMk_id ⟨v⟩)
      (fun c => c.homotopyCategory₂_fac)) (HomotopyCategory.homMk e.toTruncated)
  erw [HomotopyCategory.lift_map_homMk] at h'
  exact h'

end Export.Higher
