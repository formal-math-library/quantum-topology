/-
The coupons of the picture read as coupons of the word.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.Picture
import Canon.Homfly.GraphBasis.Proofs.Pairing.RowsRead

/-!
# The labels of the picture

With the colours that morphisms of rows give, the two coupons of the picture are the coupons of
the word of the pairing.

## Main results

* `SkeinStructure.GraphBasis.Pairing.colourLabelling_lab_pictureDiagram`
-/

noncomputable section

open CategoryTheory MonoidalCategory RibbonGraphB Set
open RibbonDiagramB.OtherBridge (nest)

universe v u

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {G : ℕ}

/-- **The labels of the picture** are the two coupons of the word. -/
theorem colourLabelling_lab_pictureDiagram (row : List (C × Bool)) (l m : Fin G → C)
    (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l)
    (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
    let D := pictureDiagram G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c hc
    D.colourLabelling.lab (0 : Fin 2) = lowerLabel row l m f ∧
      D.colourLabelling.lab (1 : Fin 2) = upperLabel row l m g := by
  intro D
  constructor
  · refine colourLabelling_lab_eq_lowerLabel row m (D := D) (by
      simp [Diagram.ends, D, pictureDiagram]) ?_ (arrow_pictureColouring_lower row l m _ _)
    show List.map _ ((pictureGraph G row).legs 0 true) = _
    rw [legs_pictureGraph_lower]
    exact map_upward_legList (pictureGraph G row) (pictureColour row l m) _ _ false l
      (fun i => ⟨pictureCases_leg _ _ _ i,
        pictureCases_leg (fun i => (row.get i).2) (fun _ => false) (fun _ => false) i⟩)
      fun j => ⟨pictureCases_loop _ _ _ j,
        pictureCases_loop (fun i => (row.get i).2) (fun _ => false) (fun _ => false) j⟩
  · refine colourLabelling_lab_eq_upperLabel row l (D := D) ?_ (by
      simp [Diagram.ends, D, pictureDiagram]) (arrow_pictureColouring_upper row l m _ _)
    show List.map _ ((pictureGraph G row).legs 1 false) = _
    rw [legs_pictureGraph_upper]
    exact map_upward_legList (pictureGraph G row) (pictureColour row l m) _ _ true m
      (fun i => ⟨pictureCases_leg _ _ _ i,
        pictureCases_leg (fun i => (row.get i).2) (fun _ => false) (fun _ => false) i⟩)
      fun j => ⟨pictureCases_hook _ _ _ j,
        pictureCases_hook (fun i => (row.get i).2) (fun _ => false) (fun _ => false) j⟩

end SkeinStructure.GraphBasis.Pairing

end
