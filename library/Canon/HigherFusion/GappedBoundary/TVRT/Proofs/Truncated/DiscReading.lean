/-
The truncation of a theory at the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.AdjointRegular
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.DiscSource
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.DiscUnit
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.LoopTransport
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.UnitClass
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.UnitReading
import Canon.Lemmas.FurtherTheory.CircleValue.Proofs.Arcs

/-!
# The truncation of a theory at the bounding circle

The truncation of a theory of framed 3-manifolds takes at the disc a 1-morphism of `Cat_ℂ` out of
the unit, so an object of a linear category.  This category consists of the double loops at the
value of the theory at the point, and the object is their unit object, because the disc is the unit
of the adjunction of the two arcs of the circle.

## Main statements

* `FurtherProofs.TVRT.exists_disc_reading`: the disc is the unit object of the double loops.
* `FurtherProofs.TVRT.hasDiscReading_liftedTruncation`: the same for the truncation of a theory.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord TensorCat HigherFusion FurtherTheory
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

noncomputable section

namespace FurtherProofs.TVRT

/-- A symmetric monoidal functor takes at the disc an arrow out of a unit object. -/
theorem exists_arrow_disc {L : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (hL : IsSymmetricMonoidal L)
    (ψ : framedBordLoop.{1} ⟶ L) :
    ∃ (x y : (L.obj (1 : ℕ)).Obj) (l : ((L.obj (1 : ℕ)).homSpace x y).Obj), IsUnitObj L x ∧
      objMap (homSpaceArrow _ x y) l =
        (symmMonoidalFun.evalAt L (op _) boundingDiscLoop.{1}).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans ψ) := by
  let s : zeroIndex 2 ⟶ loopArrowLevel := fun _ => SimplexCategory.const _ _ 0
  let t : zeroIndex 2 ⟶ loopArrowLevel :=
    Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) fun _ => SimplexCategory.const _ _ 0
  obtain ⟨l, hl⟩ := exists_homSpaceArrow_eq_of_ends (L.obj (1 : ℕ))
    (((ψ.app (1 : ℕ)).app (op loopArrowLevel)).app (op ⦋0⦌) boundingDiscLoop.{1}) s t rfl rfl
  obtain ⟨e, he⟩ := exists_isEquivalentObj_source_boundingDiscLoop.{1} s rfl
  refine ⟨_, _, l, ⟨hL, objMap (ψ.app (0 : ℕ)) e, ?_⟩,
    hl.trans (symmMonoidalFun.evalAt_ofNatTrans ψ _ _).symm⟩
  have h := isEquivalentObj_objMap (ψ.app (1 : ℕ)) he
  have e₁ := congrArg (fun χ => objMap χ e) (ψ.naturality (SegalGamma.unitHom (1 : ℕ)))
  have e₂ := congrArg (fun χ => χ.app (op ⦋0⦌) boundingDiscLoop.{1})
    ((ψ.app (1 : ℕ)).naturality s.op)
  exact (congrArg₂ (IsEquivalentObj (L.obj (1 : ℕ))) e₁ e₂).mp h

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hA : IsSymmetricMonoidalComplete A)
  {Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj}
include hA

/-- The 2-morphisms around the disc are the double loops at the value at the point, and the disc is
their unit object. -/
theorem exists_disc_reading {B : Type*} [Category* B] [MonoidalCategory B] [BraidedCategory B]
    (l : GridComparisons (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) B) :
    ∃ (x y : (A.obj (1 : ℕ)).Obj) (f g : ((A.obj (1 : ℕ)).homSpace x y).Obj)
      (d : (((A.obj (1 : ℕ)).homSpace x y).homSpace f g).Obj)
      (G : hoCat (((A.obj (1 : ℕ)).homSpace x y).homSpace f g) ⥤ B),
      SSet.π₀.mk (objMap (doubleArrowMap (A.obj (1 : ℕ)) f g) d) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt A (op _) discVertex).app (op ⦋0⦌) Z) ∧
      G.IsEquivalence ∧ Nonempty (G.obj (hoCat.mk d) ≅ 𝟙_ B) := by
  refine (exists_arcs_theory hA Z).elim fun T q => q.elim fun O q => q.elim fun c q =>
    q.elim fun a q => q.elim fun w q => q.elim fun τ q => q.elim fun η k => ?_
  obtain ⟨-, -, -, l', -⟩ :=
    exists_loopComparisons_of_isEquivalentObj (hA.2 (1 : ℕ)) (isEquivalentObj_symm k.2.2.1) l
  refine (exists_unit_reading hA τ η k.1 k.2.1 l' k.2.2.2.2.2.2).elim fun G hG => ?_
  refine (exists_isUnitArrow_disc hA Z).elim fun u q => q.elim fun p q =>
    q.elim fun c' q => q.elim fun a' q => q.elim fun w' q => q.elim fun τ' q =>
      q.elim fun η' k' => ?_
  exact ⟨_, _, _, w, η.as, G, (doubleArrow_eq_of_isUnitArrow (hA.2 (1 : ℕ))
    k.2.2.2.2.2.1 k'.1 (k.2.2.2.1.trans k'.2.1.symm)).trans k'.2.2, hG⟩

/-- **The disc of the truncation of a theory** is read in the double loops at the value at the point
as their unit object, and so in every equivalent category `B`. -/
theorem hasDiscReading_liftedTruncation (hd : HasDuals A) {B' : Type*} [Category* B']
    [MonoidalCategory B'] [BraidedCategory B']
    (l : GridComparisons (A.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 A).app (op ⦋0⦌) Z) B')
    {B : Type 1} [Category.{0} B] (R : B' ⥤ B) [R.IsEquivalence] {b : B} (i : R.obj (𝟙_ B') ≅ b) :
    HasDiscReading (liftedTruncation Z) B b := by
  obtain ⟨_, _, _, _, d, G, hd', _, ⟨j⟩⟩ := exists_disc_reading hA l
  obtain ⟨x, y, f, hx, hf⟩ := exists_arrow_disc (isSymmetricMonoidal_truncationTarget hA.1 Z)
    (loopGammaMap 1 (symmMonoidalFun.strictify (liftedTheory Z)) (e := emptyBordBase) rfl)
  obtain ⟨F, _, ⟨k⟩⟩ := exists_equivalence_loops (hA.2 (1 : ℕ)) Z d hd' f hf
  exact ⟨x, y, f, hx, fun g => isRegularArrow_of_admitsAdjoints
    (isCompleteNFoldSegal_truncationTarget (hA.2 (1 : ℕ)) Z)
    (admitsAdjoints_truncationTarget (hA.2 (1 : ℕ)) hd.2 Z) g,
    hf ▸ IsEquivalentObj.refl _ _, F ⋙ G ⋙ R, inferInstance,
    ⟨R.mapIso (G.mapIso k ≪≫ j) ≪≫ i⟩⟩

end FurtherProofs.TVRT
