import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetElbows
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcRigid

/-!
# Oriented cells of closed bordisms and the cells under them

The oriented endomorphism of the unit under a closed framed bordism is the only one which lies
under it, and the oriented class of a cell is the only one under it. The standard circles lie
over the composite of the two oriented elbows.

## Main results

* `CobordismLow.FramedTwoCell.Underlies.orientedEnds_map`: a class under a cell is its oriented
  class.
* `CobordismLow.closedOriented_obj_circleTurn`: the endomorphism under a standard circle.
-/

open CategoryTheory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData

noncomputable section

namespace CobordismLow

variable {X Y : FramedPoints} {X' Y' : BordismPoints ℤˣ} {P : BordismPoints ℤˣ}

/-- Between given signed points one oriented bordism lies under a framed one. -/
theorem FramedBordism.Underlies.unique {M : FramedBordism X Y} {A A' : MooreBordism X' Y'}
    (h : M.Underlies A) (h' : M.Underlies A') : A = A' :=
  MooreBordism.ext (h.length_eq.trans h'.length_eq.symm)
    (eq_of_cylinder_eq (h.cylinder_eq.trans h'.cylinder_eq.symm))

/-- The oriented endomorphism lies under the framed one. -/
theorem underlies_orientedEnds_obj (h : X.orientedPoints = P) (M : FramedBordism X X) :
    M.Underlies ((orientedEnds h).obj M) := by
  subst h
  exact .oriented M

/-- An endomorphism under a framed one is the oriented endomorphism. -/
theorem FramedBordism.Underlies.orientedEnds_obj (h : X.orientedPoints = P) {M : FramedBordism X X}
    {A : P ⟶ P} (hA : M.Underlies A) : (orientedEnds h).obj M = A :=
  (underlies_orientedEnds_obj h M).unique hA

/-- A class under a cell is its oriented class. -/
theorem FramedTwoCell.Underlies.orientedEnds_map (h : X.orientedPoints = P)
    {M N : FramedBordism X X} {x : M ⟶ N} {A B : P ⟶ P} {θ : A ⟶ B}
    (hx : FramedTwoCell.Underlies x θ) :
    (orientedEnds h).map x = CategoryTheory.eqToHom (hx.source.orientedEnds_obj h) ≫ θ ≫
      CategoryTheory.eqToHom (hx.target.orientedEnds_obj h).symm := by
  obtain rfl := hx.source.orientedEnds_obj h
  obtain rfl := hx.target.orientedEnds_obj h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (underlies_orientedEnds_map h x).unique hx

/-- Under every standard circle lies the composite of the oriented elbows. -/
theorem closedOriented_obj_circleTurn (n : ℤ) :
    closedOriented.obj (FramedModel.circleTurn n) = coevHom (1 : ℤˣ) ≫ evHom 1 :=
  (FramedModel.underlies_circleTurn n).orientedEnds_obj _

end CobordismLow
