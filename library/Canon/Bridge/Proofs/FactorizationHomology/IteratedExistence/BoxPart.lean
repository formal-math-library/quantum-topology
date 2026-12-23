import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.BallsPart
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.Cubes
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Restriction

/-!
# Grids of boxes among numbers of cubes

The families of cubes of grids of boxes are numbers of cubes of the collage, in every universe.

## Main definitions and results

* `FactorizationHomology.Iterated.boxPart`
* `FactorizationHomology.Iterated.boxPart_cubesToFamilies`
-/

universe w

open CategoryTheory MonoidalCategory Opposite Simplicial InfinityCat

noncomputable section

namespace FactorizationHomology.Iterated

open CubeCollage

variable {n : ℕ}

/-- The families of cubes of grids of boxes are families of single cubes. -/
def boxSingles (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (CategoryTheory.nerve (BoxGrid n)) ⟶
    (singleCubes.{w} n : SSet.{w}) :=
  SSet.Subcomplex.lift (boxCubes.{w} n) (range_le_fullSubcomplex _ fun _ _ ↦ rfl)

/-- Grids of boxes as numbers of cubes of the collage. -/
def boxPart (n : ℕ) : CategoryTheory.nerve (BoxGrid n) ⟶ (cubesPart n : SSet.{0}) :=
  let ψ := boxSingles.{0} n ≫ @inv _ _ _ _ (toSingleCubes.{0} n) isIso_toSingleCubes
  { app := fun m ↦ ↾fun x ↦ (ψ.app m ⟨x⟩).down
    naturality := fun _ _ g ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      congrArg ULift.down (NatTrans.naturality_apply ψ g ⟨x⟩) }

theorem boxPart_cubesToFamilies_zero :
    SSet.uliftFunctor.{0, 0}.map (boxPart n) ≫ cubesToFamilies.{0} n = boxCubes.{0} n := by
  have := isIso_toSingleCubes.{0} (n := n)
  have h : SSet.uliftFunctor.{0, 0}.map (boxPart n) =
      boxSingles.{0} n ≫ inv (toSingleCubes.{0} n) :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have e : inv (toSingleCubes.{0} n) ≫ cubesToFamilies n = (singleCubes n).ι :=
    (IsIso.inv_comp_eq _).2 rfl
  rw [h, Category.assoc, e]
  rfl

/-- Without the sides, the numbers of cubes of grids of boxes are their families of cubes. -/
theorem toFrOp_boxPart {m : SimplexCategoryᵒᵖ} (x : (CategoryTheory.nerve (BoxGrid n)).obj m) :
    (CubeCollage.toFrOp n).app m ((boxPart n).app m x).1 =
      (FrOp.ofNerve n).app m (x ⋙ toCubeGrid.{0} n ⋙ CubeGrid.toCubes n) := by
  have h := congrArg (fun f ↦ (f.app m (ULift.up x)).1) (boxPart_cubesToFamilies_zero (n := n))
  refine Eq.trans ?_ h
  refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) fun i j ↦ (Category.comp_id _).trans ?_
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  rfl

/-- In every universe they are the families of cubes of grids of boxes. -/
theorem boxPart_cubesToFamilies :
    SSet.uliftFunctor.map (boxPart n) ≫ cubesToFamilies.{w} n = boxCubes.{w} n := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  show EnrichedFunctor.comp SSet ((CubeCollage.toFrOp n).app m ((boxPart n).app m x.down).1)
      liftFunctor = (FrOp.ofNerve.{w} n).app m (x.down ⋙ toCubeGrid.{w} n ⋙ CubeGrid.toCubes n)
  rw [toFrOp_boxPart]
  refine EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl) fun i j ↦ (Category.comp_id _).trans ?_
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun t ↦ ?_)
  refine Eq.trans ?_ (FrFam.simplexMap_constSimplex _ d t).symm
  exact FrFam.simplexMap_constSimplex _ d t

end FactorizationHomology.Iterated
