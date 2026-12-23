import Canon.AlgebraicTopology.DoldKan.GammaLax.CoassocSum

open CategoryTheory Limits HomologicalComplex AlgebraicTopology Simplicial MonoidalCategory
  DGNerve DGNerve.AW

noncomputable section

namespace DGNerve.AWAssoc

variable (X Y Z : SimplicialObject A)

/-- `awD` with its codomain read as the monoidal tensor `C_*(X) ⊗ C_*(Y)`. -/
def awN : CC (X ⊗ Y) ⟶ CC X ⊗ CC Y := awD X Y

/-- `awD_coassoc` for `awN`. -/
@[reassoc]
theorem awN_coassoc :
    awN (X ⊗ Y) Z ≫ (awN X Y ▷ CC Z) ≫ (α_ (CC X) (CC Y) (CC Z)).hom =
      (alternatingFaceMapComplex A).map (α_ X Y Z).hom ≫ awN X (Y ⊗ Z) ≫ (CC X ◁ awN Y Z) :=
  awD_coassoc X Y Z

variable {X Y} in
/-- `P_∞` commutes with the maps of simplicial objects. -/
theorem PInfty_map (f : X ⟶ Y) :
    DoldKan.PInfty ≫ (alternatingFaceMapComplex A).map f =
      (alternatingFaceMapComplex A).map f ≫ DoldKan.PInfty :=
  HomologicalComplex.hom_ext _ _ fun n => by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      alternatingFaceMapComplex_map_f, DoldKan.PInfty_f_naturality]

variable {X Y} in
/-- The inclusion `N ⊆ C` commutes with the maps of simplicial objects. -/
theorem incl_map (f : X ⟶ Y) :
    NA.map f ≫ inclusionOfMooreComplexMap Y =
      inclusionOfMooreComplexMap X ≫ (alternatingFaceMapComplex A).map f :=
  (inclusionOfMooreComplex A).naturality f

/-- `π ≫ u = P_∞`. -/
theorem πN_u : πN X ≫ inclusionOfMooreComplexMap X = DoldKan.PInfty :=
  DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X

variable (hAW : ∀ X Y : SimplicialObject A, AWComm X Y)

/-- `δN` is `u ≫ AW ≫ (π ⊗ π)`, read on `X ⊗ Y`. -/
theorem δN_eq : δN hAW X Y = inclusionOfMooreComplexMap (X ⊗ Y) ≫ awN X Y ≫ (πN X ⊗ₘ πN Y) := by
  rw [δN, normalizedAW, ← Category.assoc, incl_map, Category.assoc]
  rfl

/-- `π ≫ δN = AW ≫ (π ⊗ π)`, by `AWPInfty`. -/
theorem π_δN (hP : AWPInfty X Y (hAW X Y)) :
    πN (X ⊗ Y) ≫ δN hAW X Y = awN X Y ≫ (πN X ⊗ₘ πN Y) := by
  rw [δN_eq, ← Category.assoc, πN_u,
    awN, awD, Category.assoc, ← Category.assoc DoldKan.PInfty, PInfty_map, Category.assoc]
  exact congrArg ((alternatingFaceMapComplex A).map (diagIso X Y).hom ≫ ·) hP

/-- The left side after `π ≫ δN`. -/
theorem left_π (hP : AWPInfty X Y (hAW X Y)) :
    (πN (X ⊗ Y) ⊗ₘ πN Z) ≫ (δN hAW X Y ▷ NA.obj Z) ≫ (α_ _ _ _).hom =
      (awN X Y ▷ CC Z) ≫ (α_ _ _ _).hom ≫ (πN X ⊗ₘ (πN Y ⊗ₘ πN Z)) := by
  rw [← tensorHom_id (δN hAW X Y) (NA.obj Z), tensorHom_comp_tensorHom_assoc, Category.comp_id,
    π_δN X Y hAW hP, ← associator_naturality, ← tensorHom_id (awN X Y) (CC Z),
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The right side after `π ≫ δN`. -/
theorem right_π (hP : AWPInfty Y Z (hAW Y Z)) :
    (πN X ⊗ₘ πN (Y ⊗ Z)) ≫ (NA.obj X ◁ δN hAW Y Z) =
      (CC X ◁ awN Y Z) ≫ (πN X ⊗ₘ (πN Y ⊗ₘ πN Z)) := by
  rw [← id_tensorHom (NA.obj X) (δN hAW Y Z), tensorHom_comp_tensorHom, Category.comp_id,
    π_δN Y Z hAW hP, ← id_tensorHom (CC X) (awN Y Z), tensorHom_comp_tensorHom, Category.id_comp]

/-- H2c: the normalized Alexander–Whitney maps are coassociative against Mathlib's
associator, for any `hAW`, given `AWPInfty` (Remark 1.2.3.25). -/
theorem awCoassoc (hP : ∀ X Y : SimplicialObject A, AWPInfty X Y (hAW X Y)) : AWCoassoc hAW := by
  intro X Y Z
  rw [δN_eq (X ⊗ Y) Z hAW, δN_eq X (Y ⊗ Z) hAW]
  simp only [Category.assoc]
  rw [left_π X Y Z hAW (hP X Y), right_π X Y Z hAW (hP Y Z), ← Category.assoc (NA.map _),
    incl_map, Category.assoc, awN_coassoc_assoc]

end DGNerve.AWAssoc

end
