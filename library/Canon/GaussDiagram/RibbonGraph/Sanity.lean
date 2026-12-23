import Canon.GaussDiagram.RibbonGraph
import Canon.Lemmas.RibbonGraph.ConnectedGenus
import Canon.Lemmas.GaussDiagram.SmallDiagrams

/-!
# Tests for the ribbon graph of a Gauss diagram

The vertices have valence four and there are two edges for each crossing.  Kinks, the classical
Hopf link and two circles that cross twice without linking have genus zero; the virtual Hopf
link, the virtual trefoil and two circles with two equal crossings of one direction have genus
one.
-/

namespace GaussDiagramB.RibbonGraphTests

open Combinatorics GaussDiagramB.SmallDiagrams

variable {n : ℕ}

/-- Two edges for each crossing. -/
theorem card_edge (D : GaussDiagramB n) : Nat.card D.ribbonGraph.Edge = 2 * D.arrows := by
  have h := D.ribbonGraph.two_mul_natCard_edge
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- The genus of a connected diagram is found from the number of boundary circles. -/
theorem genus_of_connected (D : GaussDiagramB n) (a₀ : Fin D.arrows)
    (h : ∀ a, a = a₀ ∨ ∃ x : (Fin D.arrows × Bool) × Bool, x.1.1 = a₀ ∧ (D.arcPerm x).1.1 = a) :
    D.ribbonGraph.genus =
      (2 + 2 * D.arrows - (D.arrows + Diagram.numCycles (D.sideTurn * D.arcPerm))) / 2 := by
  rw [D.ribbonGraph.genus_eq_of_connected (fun a => ⟨((a, false), false), rfl⟩) D.arcPerm
    (fun _ => rfl) a₀ h, Nat.card_eq_fintype_card, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [show D.arrows * 2 * 2 / 2 = 2 * D.arrows by omega]
  rfl

/-- A curl of either sign lies in the plane. -/
theorem genus_kink : (kink 1).ribbonGraph.genus = 0 ∧ (kink (-1)).ribbonGraph.genus = 0 := by
  constructor <;> rw [genus_of_connected _ (0 : Fin 1) (by decide)] <;> decide

/-- The virtual Hopf link needs a torus. -/
theorem genus_virtualHopf :
    (virtualHopf 1).ribbonGraph.genus = 1 ∧ (virtualHopf (-1)).ribbonGraph.genus = 1 := by
  constructor <;> rw [genus_of_connected _ (0 : Fin 1) (by decide)] <;> decide

/-- One circle over another lies in the plane exactly when the two signs differ. -/
theorem genus_overTwice :
    (overTwice 1 (-1)).ribbonGraph.genus = 0 ∧ (overTwice 1 1).ribbonGraph.genus = 1 := by
  constructor <;> rw [genus_of_connected _ (0 : Fin 2) (by decide)] <;> decide

/-- Two circles over one another in turn lie in the plane exactly when the signs agree. -/
theorem genus_linked :
    (linked 1 1).ribbonGraph.genus = 0 ∧ (linked (-1) (-1)).ribbonGraph.genus = 0 ∧
      (linked 1 (-1)).ribbonGraph.genus = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [genus_of_connected _ (0 : Fin 2) (by decide)] <;> decide

/-- The trefoil lies in the plane and the virtual trefoil does not. -/
theorem genus_trefoil :
    trefoil.ribbonGraph.genus = 0 ∧ virtualTrefoil.ribbonGraph.genus = 1 := by
  constructor
  · rw [genus_of_connected trefoil (0 : Fin 3) (by decide)]
    decide
  · rw [genus_of_connected virtualTrefoil (0 : Fin 2) (by decide)]
    decide

/-- At a positive crossing the end leaving on the lower branch is next counterclockwise after the
end leaving on the upper branch; at a negative one it is the end arriving on the lower branch. -/
theorem next_tail_side :
    (kink 1).ribbonGraph.next (((0 : Fin 1), false), true) = (((0 : Fin 1), true), true) ∧
      (kink (-1)).ribbonGraph.next (((0 : Fin 1), false), true) =
        (((0 : Fin 1), true), false) := by
  constructor <;> rfl

/-- Every vertex has valence four, and the arc after an end leads to the next end. -/
theorem valence_and_flip (D : GaussDiagramB n) :
    (∀ a, Nat.card {x // D.ribbonGraph.vert x = a} = 4) ∧
      ∀ e, D.ribbonGraph.flip (e, true) = (D.next e, false) := by
  refine ⟨fun a => ?_, fun e => rfl⟩
  let f : {x // D.ribbonGraph.vert x = a} ≃ Bool × Bool :=
    { toFun := fun x => (x.1.1.2, x.1.2)
      invFun := fun y => ⟨((a, y.1), y.2), rfl⟩
      left_inv := by rintro ⟨⟨⟨a', b⟩, s⟩, h⟩; obtain rfl : a' = a := h; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f]
  simp

end GaussDiagramB.RibbonGraphTests
