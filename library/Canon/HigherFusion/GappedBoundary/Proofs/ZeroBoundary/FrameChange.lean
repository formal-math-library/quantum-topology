/-
Null and zero cells do not depend on the choice of ends.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.FusionFieldTheory.Proofs.Powers.IntervalHoms
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.NonzeroTransfer
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArrowPaths
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.NullCells
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# Null and zero cells and the choice of ends

An object of a space of cells is zero when it is a zero object of the homotopy category.  Whether
a 2-morphism is zero, and whether the identity of a 1-morphism is null, depends only on the
component of the cell among all cells of its level: two choices of ends are the ends of a path of
cells, and evaluation of paths gives equivalences.

## Main definitions

* `HigherFusion.IsZeroCell θ`

## Main results

* `HigherFusion.IsZeroCell.twoHom_congr`: zero 2-morphisms.
* `HigherFusion.IsNullCell.idHom_congr`: null 1-morphisms.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)

noncomputable section

namespace HigherFusion

/-- The object `θ` is a zero object of the homotopy category: it has exactly one morphism to each
object and exactly one from each. -/
def IsZeroCell {Z : NUpleSimplicialSpace.{0} 1} (θ : Z.Obj) : Prop :=
  IsZero (hoCat.mk θ)

namespace IsZeroCell

variable {Z Z' : NUpleSimplicialSpace.{0} 1} {θ : Z.Obj}

/-- Being zero depends only on the component. -/
theorem congr (hZ : IsCompleteNFoldSegal Z) (h : IsZeroCell θ) {θ' : Z.Obj}
    (e : SSet.π₀.mk (X := Z.core) θ = SSet.π₀.mk θ') : IsZeroCell θ' :=
  IsZero.of_iso h (hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hZ θ θ').2 e)).some.symm

/-- Along an equivalence of homotopy categories. -/
theorem map_iff (φ : Z ⟶ Z') [(hoCat.map φ).IsEquivalence] {θ' : Z'.Obj} (h : objMap φ θ = θ') :
    IsZeroCell θ ↔ IsZeroCell θ' := by
  subst h
  refine ⟨fun hθ => ?_, IsZero.of_full_of_faithful_of_isZero (hoCat.map φ) (hoCat.mk θ)⟩
  refine IsZero.of_full_of_faithful_of_isZero (hoCat.map φ).inv _ ?_
  exact IsZero.of_iso hθ ((hoCat.map φ).asEquivalence.unitIso.symm.app (hoCat.mk θ))

/-- In a complete 2-fold Segal space: whether a 1-morphism is zero among the arrows between its
ends depends only on its component among all arrows. -/
theorem arrow_congr {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y)
    {f g f' g' : Y.Obj}
    {θ : (Y.homSpace f g).Obj} {θ' : (Y.homSpace f' g').Obj}
    (h : SSet.π₀.mk (X := (Y.curry _⦋1⦌).core) (objMap (homSpaceArrow Y f g) θ) =
      SSet.π₀.mk (objMap (homSpaceArrow Y f' g') θ'))
    (hθ : IsZeroCell θ) : IsZeroCell θ' := by
  obtain ⟨γ, δ, hγ, hδ, hγ', hδ', w, hw, hw'⟩ :=
    exists_arrowPath hY (K := zeroIndex 1) θ θ' h
  have hB := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hY
  have h₀ := FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev hY 0 hγ hδ
  have h₁ := FusionFieldTheory.isEquivalence_hoCat_map_homSpaceMapOfEq_ev hY 1 hγ' hδ'
  exact (map_iff _ hw').1 ((map_iff (θ := w) _ hw).2 hθ)

/-- **Whether a 2-morphism is zero does not depend on the choice of ends.** -/
theorem twoHom_congr {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    {a b a' b' : X.Obj} {f g : (oneHom X a b).Obj} {f' g' : (oneHom X a' b').Obj}
    {θ : (twoHom X f g).Obj} {θ' : (twoHom X f' g').Obj}
    (h : SSet.π₀.mk (X := ((X.curry _⦋1⦌).curry _⦋1⦌).core) (objMap (doubleArrowMap X f g) θ) =
      SSet.π₀.mk (objMap (doubleArrowMap X f' g') θ'))
    (hθ : IsZeroCell θ) : IsZeroCell θ' := by
  obtain ⟨γ, δ, hγ, hδ, hγ', hδ', w, hw, hw'⟩ := exists_arrowPath hX
    (K := (consFunctor 1).obj (⦋1⦌, zeroIndex 1))
    (objMap (homSpaceArrow (oneHom X a b) f g) θ)
    (objMap (homSpaceArrow (oneHom X a' b') f' g') θ') h
  let W := (pathUple X).homSpace γ δ
  obtain ⟨k, k', ω, hω⟩ := exists_homSpaceArrow_eq W w
  have hB := FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX
  have hW : IsCompleteNFoldSegal W := isCompleteNFoldSegal_homSpace hB γ δ
  have key : ∀ (i : Fin 2) {c c' : X.Obj} (hc : objMap (pathUple.ev X i) γ = c)
      (hc' : objMap (pathUple.ev X i) δ = c') {l l' : (oneHom X c c').Obj}
      {ξ : (twoHom X l l').Obj},
      ((homSpaceMapOfEq (pathUple.ev X i) hc hc').app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) w =
        objMap (homSpaceArrow (oneHom X c c') l l') ξ →
      (IsZeroCell ω ↔ IsZeroCell ξ) := by
    intro i c c' hc hc' l l' ξ hξ
    let ψ : W ⟶ oneHom X c c' := homSpaceMapOfEq (pathUple.ev X i) hc hc'
    have hY : IsCompleteNFoldSegal (oneHom X c c') := isCompleteNFoldSegal_homSpace hX c c'
    have := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW hY
      (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX i hc hc')
      (x := k) (x' := k') (rfl : objMap ψ k = _) (rfl : objMap ψ k' = _)
    have harr : objMap (homSpaceArrow (oneHom X c c') (objMap ψ k) (objMap ψ k'))
        (objMap (homSpaceMapOfEq ψ rfl rfl) ω) = objMap (homSpaceArrow (oneHom X c c') l l') ξ :=
      (homSpaceArrow_app_homSpaceMapOfEq ψ rfl rfl (op (zeroIndex 1)) ω).trans
        ((congrArg (objMap ((curryMap ψ).app (op ⦋1⦌))) hω).trans hξ)
    rw [map_iff (homSpaceMapOfEq ψ (rfl : objMap ψ k = _) (rfl : objMap ψ k' = _)) rfl]
    exact ⟨arrow_congr hY (congrArg SSet.π₀.mk harr),
      arrow_congr hY (congrArg SSet.π₀.mk harr.symm)⟩
  exact (key 1 hγ' hδ' hw').1 ((key 0 hγ hδ hw).2 hθ)

/-- A zero object has only the identity as endomorphism. -/
theorem not_hasEndo (hZ : IsCompleteNFoldSegal Z) (h : IsZeroCell θ) : ¬ HasEndo Z θ :=
  fun ⟨_, hη⟩ => hη ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace hZ θ θ) _ _).2
      ((FusionFieldTheory.homMk_eq_iff hZ).1 (IsZero.eq_of_src h _ _)))

end IsZeroCell

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
include hC

/-- **Whether the identity of a 1-morphism is null does not depend on the choice of ends.** -/
theorem IsNullCell.idHom_congr {x y x' y' : (C.obj (1 : ℕ)).Obj}
    {f : ((C.obj (1 : ℕ)).homSpace x y).Obj} {f' : ((C.obj (1 : ℕ)).homSpace x' y').Obj}
    (h : SSet.π₀.mk (X := ((C.obj (1 : ℕ)).curry _⦋1⦌).core)
        (objMap (homSpaceArrow (C.obj (1 : ℕ)) x y) f) =
      SSet.π₀.mk (objMap (homSpaceArrow (C.obj (1 : ℕ)) x' y') f'))
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f))) :
    IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x' y').idHom f')) := by
  obtain ⟨γ, δ, hγ, hδ, hγ', hδ', w, hw, hw'⟩ :=
    exists_arrowPath (hC.2 (1 : ℕ)) (K := zeroIndex 2) f f' h
  have hB := (isSymmetricMonoidalComplete_pathGamma hC).2 (1 : ℕ)
  have hW := isCompleteNFoldSegal_homSpace hB γ δ
  let F₀ := hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) hγ hδ hw hw)
  let F₁ := hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) hγ' hδ' hw' hw')
  have : F₀.IsEquivalence := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq hW
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
    (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev (hC.2 (1 : ℕ)) 0 hγ hδ) _ _
  let c := hoCat.mk ((((pathGamma C).obj (1 : ℕ)).homSpace γ δ).idHom w)
  have e₀ : F₀.obj c = hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f) :=
    congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom
      (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) hγ hδ) hw)
  have e₁ : F₁.obj c = hoCat.mk (((C.obj (1 : ℕ)).homSpace x' y').idHom f') :=
    congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom
      (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) hγ' hδ') hw')
  have H₀ : IsNullCell φ (F₀.obj c) := e₀.symm ▸ H
  have H' := @IsUnitMultiple.pathEnds C hC γ δ w w x y x' y' f f f' f' hγ hδ hw hw hγ' hδ' hw' hw'
    ‹F₀.IsEquivalence› a φ (F₀.obj c) (F₀.obj c) (𝟙 _) (𝟙 _) H₀
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at H'
  exact e₁ ▸ IsNullCell.of_iso hC H' (F₁.mapIso (F₀.asEquivalence.unitIso.symm.app c))

end HigherFusion

end
