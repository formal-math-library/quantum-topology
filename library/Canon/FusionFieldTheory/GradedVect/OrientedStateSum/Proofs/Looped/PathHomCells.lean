/-
The morphisms of paths of objects as cells of paths.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PathCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PathHom

/-!
# Morphisms of paths as cells of paths

The morphism of a path of objects of a complete multisimplicial space is the cell of that path.

## Main results

* `FusionFieldTheory.zeroFunctor_map_pathHom`: **morphisms of paths are cells of paths.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace FusionFieldTheory

open HigherCat.NUpleSimplicialSpace Dualizable

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {a b : X.Obj}

/-- **The morphism of a path of objects is the cell of that path.** -/
theorem zeroFunctor_map_pathHom (hX : IsCompleteNFoldSegal X)
    (γ : Δ[1] ⟶ X.obj (op (zeroIndex (n + 1))))
    (h₀ : intervalVertex 0 ≫ γ = SSet.const a) (h₁ : intervalVertex 1 ≫ γ = SSet.const b)
    (e₀ : pathEnd (γ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) 0 =
      ((zeroFunctor hX).obj (hoCat.mk a)).point)
    (e₁ : pathEnd (γ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) 1 =
      ((zeroFunctor hX).obj (hoCat.mk b)).point) :
    (zeroFunctor hX).map (pathHom γ h₀ h₁) =
      HoPoint.pathCell (γ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) e₀ e₁ := by
  refine HoPoint.arrow_injective ((arrow_zeroFunctor_map_homMk hX _).trans
    (Eq.trans ?_ (HoPoint.arrow_pathCell _ _ _).symm))
  refine Eq.trans ?_ (HoArrow.map_mk_pathPoint (constMap X.zeroSlice)
    ((constMap_app_zero_apply X.zeroSlice _).trans e₀)
    ((constMap_app_zero_apply X.zeroSlice _).trans e₁) _ _ _ _ _ _ _).symm
  refine congrArg (fun c => (⟨X.objZero a, X.objZero b, c⟩ : HoArrow X.zeroSlice)) ?_
  refine congrArg (fun c => SSet.π₀.mk (SSet.yonedaEquiv c))
    (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
  · refine Eq.trans ?_ (congrArg (((constMap X.zeroSlice).app (op ⦋1⦌)).app (op ⦋0⦌)) e₀).symm
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (X.zeroSlice.map k.op).app (op ⦋0⦌) (X.objZero a))
      (Subsingleton.elim _ _)
  · rw [constMap_app_zero, Category.comp_id]
    exact congrArg SSet.const e₀.symm
  · rw [constMap_app_zero, Category.comp_id]

end FusionFieldTheory
