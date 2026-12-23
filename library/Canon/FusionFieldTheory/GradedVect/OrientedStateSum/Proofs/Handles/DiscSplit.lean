/-
Morphisms of labels over the values of an oriented theory at the two discs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BirthValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelBirths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.DeathSquare
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumCounit
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MaximumRows

/-!
# Morphisms of labels over the values at the discs

An oriented theory with values in a target with duals sends the standard disc into the component
of a square carrying a unit and the reflected disc into that of a square carrying a counit. So
morphisms of labels of a circle over these values, whiskered, split.

## Main results

* `FusionFieldTheory.Handles.isSplitEpi_labelLoop_of_reversedDisc`: **the death.**
* `FusionFieldTheory.Handles.isSplitMono_labelLoop_of_orientedDisc`: **the birth.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon.Bordism CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs squareMember)
open FusionFieldTheory.RotationSphere (discIndex)
open Canon (mapSpace)
open HigherCat.Bridge (levelPoint)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

section Value

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The square of the value of an oriented theory at a disc. -/
abbrev discValue
    (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
    (q : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌) :
    ((((C.obj (1 : ℕ)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌ :=
  (((Functor.uncurry.obj C).map (eqToHom Extension.cubeCell_eq_cell)).app (op ⦋0⦌)
    ((coherentNat.evalAt (G := Functor.uncurry.obj C) discIndex q).app (op ⦋0⦌) W) :)

variable (hC : IsSymmetricMonoidalComplete C)
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)

include hC in
/-- The image in the model of the value at a disc is the strict value at its member. -/
theorem π₀_mk_toModelCells_discValue
    (q : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌) :
    SSet.π₀.mk ((((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (discValue W q)) =
      SSet.π₀.mk (((strictHom W).app _).app (op ⦋0⦌) (squareMember.app (op ⦋0⦌) q)) :=
  (π₀_mk_strictHom_map (fun d => (hC.2 d.1).2.1 d.2.unop) W
    (eqToHom Extension.cubeCell_eq_cell) q).symm

variable (hd : HasDuals C)

include hd in
/-- **The value at the reflected disc is in the component of a square carrying a counit.** -/
theorem exists_counitSquare_reversedDisc :
    ∃ (U : (((diagramCells (CobordismLow.Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (z : levelPoint (diagramCells (CobordismLow.Local.model C)) 2),
      IsCounitSquare (isSegalSpace_cells_row
          (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
        (isSegalSpace_cells_column
          (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) U z ∧
      SSet.π₀.mk ((((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (discValue W reversedDisc)) = SSet.π₀.mk U :=
  ⟨_, _, Extension.isCounitUpperLeft_secondBirth hC hd (strictHom W),
    (π₀_mk_toModelCells_discValue hC W reversedDisc).trans
      ((Bridge.π₀_mk_app_eq ((strictHom W).app _) π₀_mk_maximumMember).trans
        (congrArg SSet.π₀.mk Extension.cellValue_postcomp_secondBirth.symm))⟩

include hd in
/-- **The value at the standard disc is in the component of a square carrying a unit.** -/
theorem exists_unitSquare_orientedDisc :
    ∃ (U : (((diagramCells (CobordismLow.Local.model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (z : levelPoint (diagramCells (CobordismLow.Local.model C)) 2),
      IsUnitSquare (isSegalSpace_cells_row
          (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
        (isSegalSpace_cells_column
          (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) U z ∧
      SSet.π₀.mk ((((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (discValue W orientedDisc)) = SSet.π₀.mk U := by
  have hu := (Extension.unitCorner_firstBirth hC hd (strictHom W) (𝟙 _)
    (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC)).unit
  rw [Category.comp_id] at hu
  refine ⟨_, _, hu, (π₀_mk_toModelCells_discValue hC W orientedDisc).trans
    ((Bridge.π₀_mk_app_eq ((strictHom W).app _) π₀_mk_squareMember_orientedDisc).trans
      (congrArg SSet.π₀.mk ?_))⟩
  rw [Extension.postcomp_firstBirth]
  exact (Extension.cornerBox_minimumMember (strictHom W)).symm

end Value

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (W : (coherentNat (fieldBord (structureClassType 2 (Signs 2))) (Functor.uncurry.obj C)) _⦋0⦌)
  (e : (C.obj (0 : ℕ)).Obj)
  {x y : (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))).Obj}
  (f : (homSpace (n := 0) (homSpace (n := 0 + 1) (C.obj (1 : ℕ)) (gammaBase C e (1 : ℕ))
    (gammaBase C e (1 : ℕ))) x y).Obj)

/-- The square of an arrow of labels of a circle. -/
abbrev loopSquare : (((C.obj (1 : ℕ)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌) _⦋0⦌ :=
  arrowSquare f

include hd in
/-- **The death**: a morphism of labels over the value at the reflected disc, whiskered by its
source, is a split epimorphism. -/
theorem isSplitEpi_labelLoop_of_reversedDisc
    (i : hoCat.mk y ≅ hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
    (h : SSet.π₀.mk (loopSquare e f) = SSet.π₀.mk (discValue W reversedDisc)) :
    IsSplitEpi ((labelLoop (n := 0) e hC.2).map
        (X := hoCat.mk x) (Y := hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))))
        (hoCat.homMk f ≫ i.hom) ▷ (labelLoop (n := 0) e hC.2).obj (hoCat.mk x)) := by
  obtain ⟨U, z, hU, hUW⟩ := exists_counitSquare_reversedDisc hC W hd
  exact isSplitEpi_labelLoop_of_counitSquare hC hd e f i hU
    ((Bridge.π₀_mk_app_eq (((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)) h).trans hUW)

include hd in
/-- **The birth**: a morphism of labels over the value at the standard disc, whiskered by its
target, is a split monomorphism. -/
theorem isSplitMono_labelLoop_of_orientedDisc
    (i : hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ))) ≅ hoCat.mk x)
    (h : SSet.π₀.mk (loopSquare e f) = SSet.π₀.mk (discValue W orientedDisc)) :
    IsSplitMono ((labelLoop (n := 0) e hC.2).map
        (X := hoCat.mk ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ)))) (Y := hoCat.mk y)
        (i.hom ≫ (hoCat.homMk f :)) ▷ (labelLoop (n := 0) e hC.2).obj (hoCat.mk y)) := by
  obtain ⟨U, z, hU, hUW⟩ := exists_unitSquare_orientedDisc hC W hd
  exact isSplitMono_labelLoop_of_unitSquare hC hd e f i hU
    ((Bridge.π₀_mk_app_eq (((toModelCells C).app (op ⦋1⦌)).app (op ⦋1⦌)) h).trans hUW)

end FusionFieldTheory.Handles
