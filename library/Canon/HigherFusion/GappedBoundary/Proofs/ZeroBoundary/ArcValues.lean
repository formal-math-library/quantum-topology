/-
The values of a boundary theory at empty bordisms and at composites through an arc.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryLift
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.BordValue
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.NullArcs
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.PartCells

/-!
# Values at composites through an arc

A boundary theory takes the unit at empty bordisms.  If its value at the point is a 1-morphism
out of a unit of the fully dualizable part with only the identity as endomorphism, then its
values at composites through an arc are zero in the part, where they lie in it.

## Main results

* `HigherFusion.FusEmbedding.π₀_mk_bordValue_empty`
* `HigherFusion.FusEmbedding.exists_isZeroCell_bordValue`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory.ZeroUniverse (isCompleteNFoldSegal_curry_obj)
open FusionFieldTheory.Dualizable (subsingleton_π₀_gammaZero)

noncomputable section

namespace HigherFusion

/-- A map carries a null identity to a null identity. -/
theorem IsNullCell.map_idHom {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (Z : C ⟶ D)
    {x y : (C.obj (1 : ℕ)).Obj} {f : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {x' y' : (D.obj (1 : ℕ)).Obj} (hx : objMap (Z.app (1 : ℕ)) x = x')
    (hy : objMap (Z.app (1 : ℕ)) y = y') {f' : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    (hf : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f = f')
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f))) :
    IsNullCell ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).map φ)
      (hoCat.mk (((D.obj (1 : ℕ)).homSpace x' y').idHom f')) := by
  have h := H.map Z hx hy hf hf
  have e : (hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hf hf)).obj
      (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f)) =
        hoCat.mk (((D.obj (1 : ℕ)).homSpace x' y').idHom f') :=
    congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) hf)
  rw [e] at h
  exact h

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
include ha

/-- The images of the level over `⟨0⟩` are the degenerate image of a unit of the part. -/
theorem π₀_mk_unitHom_app {K : Fin 3 → SimplexCategory}
    (y : ((C.obj (0 : ℕ)).obj (op K)) _⦋0⦌) :
    SSet.π₀.mk (((C.map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
        (objMap (E.partι.app (1 : ℕ)) a)) := by
  obtain ⟨-, e, he⟩ := ha
  have := subsingleton_π₀_gammaZero E.isPart.1 (op K)
  refine (congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op K)))
    (Subsingleton.elim (SSet.π₀.mk y)
      (SSet.π₀.mk (((C.obj (0 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
        (objMap (E.partι.app (0 : ℕ)) e))))).trans ?_
  refine (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) (objMap (E.partι.app (0 : ℕ)) e))
    ((C.map (SegalGamma.unitHom (1 : ℕ))).naturality (toZero K).op))).trans ?_
  refine π₀_mk_app_eq ((C.obj (1 : ℕ)).map (toZero K).op) ((congrArg SSet.π₀.mk
    (congrArg (fun t => (t.app (op (zeroIndex 3))).app (op ⦋0⦌) e)
      (E.partι.naturality (SegalGamma.unitHom (1 : ℕ)))).symm).trans ?_)
  exact π₀_mk_app_eq ((E.partι.app (1 : ℕ)).app (op (zeroIndex 3)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.part_complete.2 _) _ _).1 he)

variable (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj)

/-- **A boundary theory takes the unit at empty bordisms.** -/
theorem π₀_mk_bordValue_empty {K : Fin 3 → SimplexCategory}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
    {e : (((freeBoundaryBord 2).obj (0 : ℕ)).obj (op K)) _⦋0⦌}
    (hp : SSet.π₀.mk p = SSet.π₀.mk
      ((((freeBoundaryBord 2).map (SegalGamma.unitHom (1 : ℕ))).app (op K)).app (op ⦋0⦌) e)) :
    SSet.π₀.mk (bordValue Zb p) = SSet.π₀.mk (((C.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌)
      (objMap (E.partι.app (1 : ℕ)) a)) :=
  ((π₀_mk_bordValue_congr Zb hp).trans (π₀_mk_bordValue_push Zb _ e)).trans
    (E.π₀_mk_unitHom_app ha _)

/-- **Values at composites through an arc are zero**, where they lie in the part, when the value
at the point has only the identity as endomorphism. -/
theorem exists_isZeroCell_bordValue {b : (E.part.obj (1 : ℕ)).Obj}
    {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (hf : E.IsPartBoundaryValue Zb f)
    [Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))]
    {p : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (hp : IsArcComposite p) (u : (((E.part.obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (hu : SSet.π₀.mk (bordValue Zb
        (K := op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) p) =
      SSet.π₀.mk (objMap
        ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌)) u)) :
    ∃ (a' b' : (E.part.obj (1 : ℕ)).Obj) (f₀ g₀ : (oneHom (E.part.obj (1 : ℕ)) a' b').Obj)
      (θ₀ : (twoHom (E.part.obj (1 : ℕ)) f₀ g₀).Obj),
      SSet.π₀.mk (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) f₀ g₀) θ₀) = SSet.π₀.mk u ∧
        IsZeroCell θ₀ := by
  have hC := E.isPart.1
  let X : NUpleSimplicialSpace.{0} 3 := C.obj (1 : ℕ)
  obtain ⟨c, φ, hφ⟩ := E.exists_isScalar 0
  let f' := objMap (homSpaceMapOfEq (E.partι.app (1 : ℕ)) (rfl : objMap (E.partι.app (1 : ℕ)) a = _)
    (rfl : objMap (E.partι.app (1 : ℕ)) b = _)) f
  have H := (IsNullCell.of_subsingleton E.part_complete (φ := φ) (o := c) (Iso.refl _)
    (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f))).map_idHom E.partι rfl rfl
    (f' := f') rfl
  obtain ⟨cc, d, hlong, ⟨e, hempty⟩, hmid, hhalf⟩ := hp
  let g : Fin 3 → (arrowIndex 2 ⟶
      (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1))) := fun j =>
    (consFunctor 2).map ((𝟙 _, stepVertex j) :
      ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))
  let δd : Fin 3 → (arrowIndex 2 ⟶ (consFunctor 2).obj (⦋2⦌, zeroIndex 2)) := fun j =>
    (consFunctor 2).map ((SimplexCategory.δ j, 𝟙 _) :
      ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 2))
  let cv : ((X.curry _⦋1⦌).curry _⦋2⦌).Obj :=
    bordValue Zb (K := op ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))) cc
  let dv : (X.curry _⦋2⦌).Obj :=
    bordValue Zb (K := op ((consFunctor 2).obj (⦋2⦌, zeroIndex 2))) d
  have hsrc : SSet.π₀.mk (((X.curry _⦋1⦌).map (stepVertex 0).op).app (op ⦋0⦌) cv) =
      SSet.π₀.mk ((X.map (toZero (arrowIndex 2)).op).app (op ⦋0⦌)
        (objMap (E.partι.app (1 : ℕ)) a)) :=
    (π₀_mk_bordValue_map Zb (g 0).op cc).symm.trans (E.π₀_mk_bordValue_empty ha Zb hempty)
  have hmid' : SSet.π₀.mk (((X.curry _⦋1⦌).map (stepVertex 1).op).app (op ⦋0⦌) cv) =
      SSet.π₀.mk (objMap (X.curry.δ 1) dv) :=
    (π₀_mk_bordValue_map Zb (g 1).op cc).symm.trans
      ((π₀_mk_bordValue_congr Zb hmid).trans (π₀_mk_bordValue_map Zb (δd 1).op d))
  have hhalf' : SSet.π₀.mk (objMap (X.curry.δ 2) dv) =
      SSet.π₀.mk (objMap (homSpaceArrow X _ _) f') := by
    refine ((π₀_mk_bordValue_map Zb (δd 2).op d).symm.trans
      (π₀_mk_bordValue_congr Zb hhalf)).trans ?_
    refine ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_curry_obj (hC.2 (1 : ℕ)) ⦋1⦌) _ _).1 hf).trans ?_
    exact congrArg (fun F => SSet.π₀.mk (objMap (homSpaceArrow X _ _) (objMap F f)))
      (homSpaceMapOfEq_rfl (E.partι.app (1 : ℕ)) a b).symm
  obtain ⟨g₁, θ, hθ, hnull⟩ := IsNullCell.exists_long_edge hC H cv dv hsrc hmid' hhalf'
  refine E.exists_isZeroCell ha hφ θ hnull u ((hθ.trans ?_).trans hu)
  exact (π₀_mk_bordValue_map Zb ((consFunctor 2).map ((𝟙 _, (consFunctor 1).map
    ((SimplexCategory.δ 1, 𝟙 _) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))).op cc).symm.trans
    (π₀_mk_bordValue_congr Zb hlong)

end FusEmbedding

end HigherFusion

end
