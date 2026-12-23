import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientMaps
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Maps out of a complex with zero differential, as a product

For `V` with zero differential the simplicial family of maps between the base changes is the
product, over the generators of `V`, of the spaces of maps from one cell, as simplicial objects of
functors of the algebra.

## Main definitions

* `DerivedGeometry.RanContractible.valueFan`: the evaluations.
* `DerivedGeometry.RanContractible.isLimitValueFan`: they form a product.
-/

universe u

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace DerivedGeometry.RanContractible

open DGModule (LevelHom)

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]
  {V : SemifreeModule (groundAlgebra k).obj} (W : SemifreeModule (groundAlgebra k).obj)
  (ι : J ⥤ CommDGAlgCat.{u} k) (hV : ∀ i, V.differential i = 0)

/-- The space of maps from one cell, as abelian groups. -/
abbrev coefficientGroups (i : V.basis) : SimplicialObject (J ⥤ AddCommGrpCat.{u}) :=
  coefficientSpace W ι (V.degree i) ⋙
    (Functor.whiskeringRight J _ _).obj (forget₂ (ModuleCat.{u} k) AddCommGrpCat.{u})

/-- The evaluations at the generators. -/
def valueFan : Fan (coefficientGroups W ι (V := V)) :=
  Fan.mk (mapFamily V W ι) fun i => valueHom W ι (hV i)

variable (s : Fan (coefficientGroups W ι (V := V)))

/-- A compatible family of values comes from a unique simplex of maps. -/
theorem exists_valueHom_eq (l : SimplexCategoryᵒᵖ) (j : J) (x : (s.pt.obj l).obj j) :
    ∃! g : LevelHom (coefficients V (ι.obj j)) (coefficients W (ι.obj j)) l,
      ∀ i, ((valueHom W ι (hV i)).app l).app j g = ((s.proj i).app l).app j x := by
  obtain ⟨g, hg⟩ := (valueHom_bijective ι hV l j).2 fun i => ((s.proj i).app l).app j x
  exact ⟨g, fun i => congrFun hg i,
    fun g' hg' => (valueHom_bijective ι hV l j).1
      (funext fun i => (hg' i).trans (congrFun hg i).symm)⟩

/-- The simplices of maps with given values, additively. -/
def valueLift (l : SimplexCategoryᵒᵖ) (j : J) :
    (s.pt.obj l).obj j ⟶ (mapLevel V W ι l).obj j :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x => (exists_valueHom_eq W ι hV s l j x).exists.choose) fun x y => by
      refine (exists_valueHom_eq W ι hV s l j (x + y)).unique
        (exists_valueHom_eq W ι hV s l j (x + y)).exists.choose_spec fun i => ?_
      refine (map_add (((valueHom W ι (hV i)).app l).app j).hom _ _).trans
        ((congrArg₂ (· + ·) ((exists_valueHom_eq W ι hV s l j x).exists.choose_spec i)
          ((exists_valueHom_eq W ι hV s l j y).exists.choose_spec i)).trans
            (map_add (((s.proj i).app l).app j).hom x y).symm))

/-- The lifted simplices have the given values. -/
theorem valueLift_valueHom (l : SimplexCategoryᵒᵖ) (j : J) (i : V.basis) :
    valueLift W ι hV s l j ≫ ((valueHom W ι (hV i)).app l).app j =
      ((s.proj i).app l).app j :=
  AddCommGrpCat.ext fun x => (exists_valueHom_eq W ι hV s l j x).exists.choose_spec i

/-- Maps into the simplices of maps agree when their values agree. -/
theorem valueHom_jointly_mono {A : AddCommGrpCat.{u}} (l : SimplexCategoryᵒᵖ) (j : J)
    {a b : A ⟶ (mapLevel V W ι l).obj j}
    (h : ∀ i, a ≫ ((valueHom W ι (hV i)).app l).app j =
      b ≫ ((valueHom W ι (hV i)).app l).app j) : a = b :=
  AddCommGrpCat.ext fun x => (valueHom_bijective ι hV l j).1 (funext fun i => congr($(h i) x))

/-- The lifted simplices, natural in the algebra. -/
def valueLiftLevel (l : SimplexCategoryᵒᵖ) : s.pt.obj l ⟶ mapLevel V W ι l where
  app := valueLift W ι hV s l
  naturality j j' f := valueHom_jointly_mono W ι hV l j' fun i => by
    refine (Category.assoc _ _ _).trans ((congrArg ((s.pt.obj l).map f ≫ ·)
      (valueLift_valueHom W ι hV s l j' i)).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine (((s.proj i).app l).naturality f).trans (Eq.trans ?_
      (congrArg (valueLift W ι hV s l j ≫ ·) (((valueHom W ι (hV i)).app l).naturality f)).symm)
    exact (congrArg (· ≫ _) (valueLift_valueHom W ι hV s l j i).symm).trans (Category.assoc _ _ _)

/-- **The evaluations at the generators form a product.** -/
def isLimitValueFan : IsLimit (valueFan W ι hV) :=
  Fan.IsLimit.mk _
    (fun t =>
      { app := valueLiftLevel W ι hV t
        naturality := fun l l' θ => NatTrans.ext (funext fun j =>
          valueHom_jointly_mono W ι hV l' j fun i => by
            refine (Category.assoc _ _ _).trans ((congrArg ((t.pt.map θ).app j ≫ ·)
              (valueLift_valueHom W ι hV t l' j i)).trans
                (Eq.trans ?_ (Category.assoc _ _ _).symm))
            refine (congrArg (fun u => u.app j) ((t.proj i).naturality θ)).trans (Eq.trans ?_
              (congrArg (valueLift W ι hV t l j ≫ ·)
                (congrArg (fun u => u.app j) ((valueHom W ι (hV i)).naturality θ))).symm)
            exact (congrArg (· ≫ _) (valueLift_valueHom W ι hV t l j i).symm).trans
              (Category.assoc _ _ _)) })
    (fun t i => NatTrans.ext (funext fun l => NatTrans.ext (funext fun j =>
      valueLift_valueHom W ι hV t l j i)))
    fun t m hm => NatTrans.ext (funext fun l => NatTrans.ext (funext fun j =>
      valueHom_jointly_mono W ι hV l j fun i =>
        (congrArg (fun u => (u.app l).app j) (hm i)).trans
          (valueLift_valueHom W ι hV t l j i).symm))

end DerivedGeometry.RanContractible

end
