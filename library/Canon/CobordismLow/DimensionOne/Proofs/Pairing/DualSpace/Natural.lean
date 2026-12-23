import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Push
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Pairings under maps of diagrams

A map of diagrams carries the points, the unit and the arrow of a pairing to those of its image.
So in symmetric monoidal Segal spaces the image of a universal pairing with dualizable first
object is universal.

## Main results

* `CobordismLow.DimensionOne.map_pairingHom`
* `CobordismLow.DimensionOne.isUniversalArrow_postcomp`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

/-- The morphism of an edge between renamed ends. -/
theorem homOfEdge_eq_eqToHom_comp_of_eq {X : NUpleSimplicialSpace.{0} 1} {x x' y y' : X.Obj}
    {f f' : (X.zeroSlice _⦋1⦌) _⦋0⦌} (hf : f' = f) (hx : x' = x) (hy : y = y')
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (hs' : edgeSource X.zeroSlice f' = X.objZero x')
    (ht' : edgeTarget X.zeroSlice f' = X.objZero y') :
    hoCat.homOfEdge f' hs' ht' = eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homOfEdge f hs ht ≫
      eqToHom (congrArg hoCat.mk hy) := by
  subst hf
  exact hoCat.homOfEdge_eq_eqToHom_comp X hx hy.symm f' hs' ht' hs ht

variable {G G' : Diagram} (β : G ⟶ G') (p : (mapSpace dualBase G) _⦋0⦌)

/-- A map of diagrams carries the arrow of a pairing to that of its image. -/
theorem map_pairingHom :
    pairingHom ((Canon.mapSpace.postcomp dualBase β).app _ p) =
      eqToHom (Bridge.hoCat_map_app_obj (Functor.curry.map β) _
          (hoCat.mk (X := (levelsOf G).obj (2 : ℕ)) (pairingPoints p))).symm ≫
        (hoCat.map ((Functor.curry.map β).app (1 : ℕ))).map (pairingHom p) ≫
          eqToHom (Bridge.hoCat_map_app_obj (Functor.curry.map β) _
            (hoCat.mk (X := (levelsOf G).obj (0 : ℕ)) (pairingUnit p))) := by
  obtain ⟨h₁, h₂, h⟩ := hoCat.exists_map_homOfEdge_eq ((Functor.curry.map β).app (1 : ℕ))
    (levelEdge (pairingArrow p))
    ((vertex_levelEdge _ 1 0 rfl).trans (congrArg _ (map_endArrow_one_pairingArrow p)))
    ((vertex_levelEdge _ 0 1 rfl).trans (congrArg _ (map_endArrow_zero_pairingArrow p)))
  refine Eq.trans ?_ (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) h).symm
  exact homOfEdge_eq_eqToHom_comp_of_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality arrowLevel) (op ⦋0⦌))
      (pairingArrow p)).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality foldTwo) (op ⦋0⦌))
      (pairingPoints p)).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality unitArrow) (op ⦋0⦌))
      (pairingUnit p)) h₁ h₂ _ _

/-- The image of a universal pairing with dualizable first object is universal. -/
theorem isUniversalArrow_postcomp (hG : IsSymmetricMonoidal (levelsOf G))
    (hG' : IsSymmetricMonoidal (levelsOf G')) (hp : IsUniversalArrow (levelsOf G) (pairingHom p))
    (hd : IsDualizable hG ((G.map (pointArrow 0)).app _ (pairingPoints p))) :
    IsUniversalArrow (levelsOf G')
      (pairingHom ((Canon.mapSpace.postcomp dualBase β).app _ p)) := by
  refine hp.map hG hG' (Functor.curry.map β) ?_ (map_pairingHom β p)
  exact hd

end CobordismLow.DimensionOne
