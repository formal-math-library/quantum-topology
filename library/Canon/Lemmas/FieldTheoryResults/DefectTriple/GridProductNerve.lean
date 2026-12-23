/-
The product of grids with families of cubes as a product of operadic nerves.
-/
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.FieldTheoryResults.DefectTriple.GridCubes

/-!
# Products of grids with families of cubes on operadic nerves

Read on operadic nerves, the product of grids of intervals with families of unions of cubes is
the product of the families of intervals of the grids with the families, with the half open ends
forgotten.

## Main results

* `FieldTheoryResults.DefectTriple.gridProduct_eq`: the identification.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.OperadicNerve ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

open HalfIntervals

/-- A simplex of morphisms between renamed families, point by point. -/
theorem simplexMap_eqToHom_app {n : ℕ} {a a' b b' : FrFam.{1} n} (ha : a = a') (hb : b = b')
    (h : SimplicialCategory.sHom a b = SimplicialCategory.sHom a' b') {k : SimplexCategoryᵒᵖ}
    (s : (SimplicialCategory.sHom a b).obj k) (t : stdSimplex ℝ (Fin (k.unop.len + 1))) :
    FrFam.simplexMap ((eqToHom h).app k s) t =
      eqToHom ha.symm ≫ FrFam.simplexMap s t ≫ eqToHom hb := by
  subst ha hb
  simp

/-- A rectilinear morphism of renamed families of unions of cubes. -/
theorem toRectHom_conj {n : ℕ} {X X' Y Y' : CubeObj.Families n} (hX : X' = X) (hY : Y = Y')
    (F : X ⟶ Y) :
    (CubeObj.toRectHom (eqToHom hX ≫ F ≫ eqToHom hY)).1 =
      eqToHom (congrArg (fun Z => (CubeObj.toRect Z).1) hX) ≫ (CubeObj.toRectHom F).1 ≫
        eqToHom (congrArg (fun Z => (CubeObj.toRect Z).1) hY) := by
  subst hX hY
  simp

variable (d : ℕ)

/-- **The product of grids with families of unions of cubes is that of their intervals with
them**, with the half open ends forgotten. -/
theorem gridProduct_eq :
    (gridFamiliesNerve ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap HalfCubes.keepsDisjoint_forget HalfCubes.continuous_forget_map ≫
        (cubesAsNerve (d + 1)).inv =
      gridProduct d := by
  have hinv : ∀ n, (cubesAsNerve n).inv =
      (CubeObj.nerveIso n).hom ≫ RectFam.nerveIso.hom := fun _ => rfl
  rw [← cancel_epi (nerve (CubeGrid.{1} 1) ◁ (cubesAsNerve d).inv), ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id, hinv (d + 1), hinv d]
  ext Δ ⟨x, T⟩
  have ho : ∀ i : SimplicialThickening (ULift (Fin (Δ.unop.len + 1))),
      (CubeObj.toRect ((forgetFamilies d).obj
        ((intervalCubes d).famObj (gridFamilies.obj (gridAt x i)) (T.obj i)))).1 =
      prodFam (DeltaN.numCells (gridAt x i).shape) (CubeObj.toRect (T.obj i)).1 := fun i =>
    congrArg (fun Z => (CubeObj.toRect Z).1) (gridPair_obj_eq (gridAt x i) (T.obj i))
  refine Subtype.ext (EnrichedFunctor.ext _ ho fun i j => ?_)
  ext k e
  refine (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun t => ?_)
  refine (simplexMap_eqToHom_app (ho i) (ho j) _ _ t).trans ?_
  change _ = FrFam.simplexMap ((productMap x
    (RectFam.nerveIso.hom.app Δ ((CubeObj.nerveIso d).hom.app Δ T)) i j).app k e) t
  refine Eq.trans ?_ (((simplexMap_productMap x _ _ t).trans
    (productPath_eq x _ _ t (γ := gridStep x (le_of_path e)) rfl
      (f := (CubeObj.toRectHom (Fam.simplexMap ((T.map i j).app k e) t)).1) rfl
      (CubeObj.toRectHom (Fam.simplexMap ((T.map i j).app k e) t)).2)).symm)
  refine Eq.trans ?_ (toRectHom_gridPair (gridStep x (le_of_path e))
    (Fam.simplexMap ((T.map i j).app k e) t))
  rw [gridPair, toRectHom_conj]
  refine congrArg (fun F => eqToHom _ ≫ F ≫ eqToHom _) ?_
  refine congrArg (fun F => (CubeObj.toRectHom ((forgetFamilies d).map F)).1) ?_
  refine (PairingData.simplexMap_prodPath _ _ _ t).trans ?_
  refine congrArg (fun F => (intervalCubes d).famHom F _) ?_
  exact Fam.simplexMap_constSimplex (gridHom (gridStep x (le_of_path e))) k t

end FieldTheoryResults.DefectTriple

end
