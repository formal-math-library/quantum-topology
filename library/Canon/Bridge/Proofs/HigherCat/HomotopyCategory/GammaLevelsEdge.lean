import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.GammaLevels
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSum

/-!
# Classes of edges in the homotopy categories of levels

The comparison of the homotopy categories of the values of a functor on `Γ` with those of the
levels sends the class of an edge to that of its image.

## Main results

* `HigherCat.Bridge.toOtherHo_map_homOfEdge`
-/

open CategoryTheory Simplicial Opposite
open Canon

namespace HigherCat.Bridge

variable {A : Canon.GammaSpace.{0} 1} (hA : A.IsSymmetricMonoidalNFoldSegalSpace)

/-- The functor sends the class of an edge to that of its image in the first direction. -/
theorem toOtherHo_map_homOfEdge {m : ℕ} {x y : ((ofGammaSpace A).obj m).Obj}
    (e : (((ofGammaSpace A).obj m).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource ((ofGammaSpace A).obj m).zeroSlice e =
      ((ofGammaSpace A).obj m).objZero x)
    (ht : edgeTarget ((ofGammaSpace A).obj m).zeroSlice e =
      ((ofGammaSpace A).obj m).objZero y) :
    (toOtherHo hA m).map (hoCat.homOfEdge e hs ht) =
      eqToHom (congrArg (fun z => ({ pt := ((toOtherSlice A m).app (op ⦋0⦌)).app _ z } :
        SimplicialSpace.HomotopyCategory (A.segalSpaces.obj (Canon.SegalGamma.mk m))
          (hA.isSegalSpace_segalSpaces _))) hs.symm) ≫
      SimplicialSpace.HomotopyCategory.imageEdge (hA.isSegalSpace_segalSpaces _)
        (toOtherSlice A m) e ≫
      eqToHom (congrArg (fun z => ({ pt := ((toOtherSlice A m).app (op ⦋0⦌)).app _ z } :
        SimplicialSpace.HomotopyCategory (A.segalSpaces.obj (Canon.SegalGamma.mk m))
          (hA.isSegalSpace_segalSpaces _))) ht) := by
  refine (congrArg (SimplicialSpace.HomotopyCategory.map
      (hY := hA.isSegalSpace_segalSpaces _) (toOtherSlice A m)).map
    (toSegalHomotopy_map_homOfEdge _ e hs ht)).trans ?_
  exact (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
      (SimplicialSpace.HomotopyCategory.map_imageEdge_eq _ _ _) (eqToHom_map _ _))))

end HigherCat.Bridge
