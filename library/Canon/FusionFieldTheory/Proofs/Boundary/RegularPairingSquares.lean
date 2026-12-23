/-
The halves of a circle carried to a zigzag of two squares under the unit.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairingCap
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ZigzagExchange

/-!
# The halves of a circle and a zigzag of two squares under the unit

Let two squares of a coevaluation and of an evaluation have a zigzag under the unit which is the
identity, the evaluation bending the second boundary to a left adjoint of the first, and let
one-sided inverses of endomorphisms of the second be two-sided. When a map of targets carries an
object to the first boundary, it carries the halves of a circle at this object, up to strong
arrows, to the square of the coevaluation and the exchanged square of the evaluation.

## Main results

* `FusionFieldTheory.Boundary.exists_pairingSquares`: **the two squares of the circle.**
* `FusionFieldTheory.Boundary.nonempty_pairingPartner_iso`: **the second object.**
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.BicatCoslice (IsStrong homMk)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C C₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC₀ : IsSymmetricMonoidalComplete C₀} (F : C₀ ⟶ C) {U₀ : ∀ m : SegalGamma, LabelBicat hC₀ m}
  (hU₀ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC₀ g).obj (U₀ m) = U₀ m')
  {o : LabelBicat hC noLabel} {e x y m t : LabelBicat hC oneLabel}
  (hv : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e)
  (hx : (labelMap hC (gammaToZero 1)).obj x = o)
  {ue : TensorObj hC e e e} (hue : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
  {zu : TripleObj hC e e e}
  (hzu : (labelMap hC (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
  {ux : TensorObj hC x e x} (hux : (labelMap hC inlLabel).obj x = ux.pair)
  {uz : TensorObj hC e x x} (huz : (labelMap hC inrLabel).obj x = uz.pair)
  {wm : TensorObj hC x y m} {wt : TensorObj hC m x t} {wt' : TensorObj hC x m t}
  {zt : TripleObj hC x y x} (hu : TripleObj.Bracketing zu ue ue ue ue)
  (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
  (hel : (labelMap hC inlLabel).obj e = ue.pair) (her : (labelMap hC inrLabel).obj e = ue.pair)
  (he₀ : (labelMap hC (gammaToZero 1)).obj e = o) (hsw : ue.swap = ue)
  {c : e ⟶ m} {ev : m ⟶ e} (hev : IsEvaluation wm.swap ev) {u : e ⟶ x} {v : e ⟶ y}
  (adj : Bicategory.Adjunction ((TensorObj.bendBefore uz wm.swap ev).obj v) u)
  (hsymm : ∀ s r : (⟨y, v⟩ : BicatCoslice e) ⟶ ⟨y, v⟩,
    (∃ (g : y ⟶ y) (a : v ≫ g ⟶ v),
        Nonempty (g ≅ 𝟙 y) ∧ s = homMk (X := ⟨y, v⟩) (Y := ⟨y, v⟩) g a) →
      s ≫ r = 𝟙 _ → r ≫ s = 𝟙 _)
  (β : c ⟶ (TensorObj.tensor ue wm.swap).obj (v, u))
  (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e)

include hU₀ hv hx hue hzu hux huz hu ht hel her he₀ hsw hev adj hsymm in
/-- **The two squares of the circle.** When a zigzag of two squares is the identity and a map of
targets carries `A` to the first boundary, it carries triangles isomorphic to the halves of the
circle of an exact pairing at `A` up to strong arrows to the square of the coevaluation and the
exchanged square of the evaluation. -/
theorem exists_pairingSquares
    (h : homMk (X := (⟨x, u⟩ : BicatCoslice e))
        (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 x, c))
        (bracketedCell hu ht (TensorObj.unitRightIso ue ux hel hux he₀ hx hv) β u) ≫
      homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev)
        (closedCell wt (TensorObj.unitLeftIso ue uz her huz he₀ hx hv) ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice e))
    (hF : (Extension.targetMap hC₀ hC F oneLabel).obj (U₀ oneLabel) = e)
    {A B : gammaLevel (UnderUnits.diagram hU₀) 1} (p : ExactPairing A B)
    (i : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj A ≅
      (⟨x, u⟩ : BicatCoslice e))
    {G₀ G₁ G₂ : gammaLevel (UnderUnits.diagram hU₀) 1} (r : G₀ ⟶ G₁) (s : G₁ ⟶ G₂)
    (a₀ : G₀ ≅ MonoidalCategoryStruct.tensorUnit _)
    (n : G₁ ≅ MonoidalCategoryStruct.tensorObj A B)
    (a₁ : G₂ ≅ MonoidalCategoryStruct.tensorUnit _) (hr : r ≫ n.hom = a₀.hom ≫ p.coevaluation')
    (hs : s ≫ a₁.hom =
      n.hom ≫ ((UnderUnits.segalDiagram hU₀).braidIso A B).hom ≫ p.evaluation') :
    ∃ (k₀ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj G₀ ⟶
        (⟨e, 𝟙 e⟩ : BicatCoslice e))
      (k₁ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj G₁ ⟶
        (⟨m, (TensorObj.tensor ue wm.swap).obj (v, u)⟩ : BicatCoslice e))
      (k₂ : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj G₂ ⟶
        (⟨e, 𝟙 e⟩ : BicatCoslice e)),
      IsStrong k₀ ∧ IsStrong k₁ ∧ IsStrong k₂ ∧
        (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).map r ≫ k₁ =
          k₀ ≫ homMk (X := ⟨e, 𝟙 e⟩) (Y := ⟨m, (TensorObj.tensor ue wm.swap).obj (v, u)⟩) c
            ((λ_ c).hom ≫ β) ∧
        (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).map s ≫ k₂ =
          k₁ ≫ homMk (X := ⟨m, (TensorObj.tensor ue wm.swap).obj (v, u)⟩) (Y := ⟨e, 𝟙 e⟩) ev
            ((exchangeIso (wm := wm) hsw rfl).hom.app (v, u) ▷ ev ≫ ε) := by
  obtain ⟨U, hU, rfl⟩ : ∃ (U : ∀ m, LabelBicat hC m)
      (_ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'),
      U noLabel = o :=
    ⟨fun m => (labelMap hC (SegalGamma.unitHom m)).obj o,
      fun g => (labelMap_obj_comp hC (SegalGamma.hom_zero_ext _ _) o).symm,
      (congrArg (fun g => (labelMap hC g).obj o) (SegalGamma.hom_zero_ext _ (𝟙 noLabel))).trans
        (obj_idLabel o)⟩
  obtain rfl : e = U oneLabel := hv.symm.trans (hU _)
  obtain ⟨P, P₁, P₂, P₃⟩ := ue
  obtain rfl : P = U twoLabel := hue.symm.trans (hU _)
  have hF' : ∀ l, (Extension.targetMap hC₀ hC F l).obj (U₀ l) = U l := fun l => by
    rw [← hU₀ (gammaToZero 1 ≫ SegalGamma.unitHom l), ← Extension.labelMap_obj_targetMap, hF, hU]
  have hz : uz = ux.swap := by
    obtain ⟨Q, Q₁, Q₂, Q₃⟩ := uz
    obtain rfl : Q = ux.swap.pair :=
      huz.symm.trans ((labelMap_obj_comp hC (g' := TensorObj.swapLabel)
        (SegalGamma.hom_ext (by decide +revert)) x).trans (congrArg _ hux))
    rfl
  subst hz
  have := UnderUnits.isEquivalence_bendBefore_pair hU ev ux hev
  have := UnderUnits.isEquivalence_bendBefore_pair hU ev wm hev
  obtain ⟨q, hq, hq'⟩ := UnderUnits.exists_exactPairing_of_zigzag_eq_id hU (hwm := rfl) β ε hx hu
    (hzu.symm.trans (hU _)) ht hux huz ((UnderUnits.leftUnitCell hU hx ux.swap huz).app u) adj
    hsymm h
  exact UnderUnits.exists_strong_squares wm.swap ev _ F hF' q (UnderUnits.unitBaseIso hU) β hq
    hq' p ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩ r s a₀ n a₁ hr hs

include hU₀ hv hx hue hzu hux huz hu ht hel her he₀ hsw hev adj hsymm in
/-- **The second object.** When the zigzag of the two squares is the identity and a map of targets
carries `A` to the first boundary, it carries every exact partner of `A` to the second. -/
theorem nonempty_pairingPartner_iso
    (h : homMk (X := (⟨x, u⟩ : BicatCoslice e))
        (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 x, c))
        (bracketedCell hu ht (TensorObj.unitRightIso ue ux hel hux he₀ hx hv) β u) ≫
      homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev)
        (closedCell wt (TensorObj.unitLeftIso ue uz her huz he₀ hx hv) ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice e))
    (hF : (Extension.targetMap hC₀ hC F oneLabel).obj (U₀ oneLabel) = e)
    {A B : gammaLevel (UnderUnits.diagram hU₀) 1} (p : ExactPairing A B)
    (i : (BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj A ≅
      (⟨x, u⟩ : BicatCoslice e)) :
    Nonempty ((BicatCoslice.map (Extension.targetMap hC₀ hC F oneLabel) hF).obj B ≅
      (⟨y, v⟩ : BicatCoslice e)) := by
  obtain ⟨U, hU, rfl⟩ : ∃ (U : ∀ m, LabelBicat hC m)
      (_ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'),
      U noLabel = o :=
    ⟨fun m => (labelMap hC (SegalGamma.unitHom m)).obj o,
      fun g => (labelMap_obj_comp hC (SegalGamma.hom_zero_ext _ _) o).symm,
      (congrArg (fun g => (labelMap hC g).obj o) (SegalGamma.hom_zero_ext _ (𝟙 noLabel))).trans
        (obj_idLabel o)⟩
  obtain rfl : e = U oneLabel := hv.symm.trans (hU _)
  obtain ⟨P, P₁, P₂, P₃⟩ := ue
  obtain rfl : P = U twoLabel := hue.symm.trans (hU _)
  have hF' : ∀ l, (Extension.targetMap hC₀ hC F l).obj (U₀ l) = U l := fun l => by
    rw [← hU₀ (gammaToZero 1 ≫ SegalGamma.unitHom l), ← Extension.labelMap_obj_targetMap, hF, hU]
  have hz : uz = ux.swap := by
    obtain ⟨Q, Q₁, Q₂, Q₃⟩ := uz
    obtain rfl : Q = ux.swap.pair :=
      huz.symm.trans ((labelMap_obj_comp hC (g' := TensorObj.swapLabel)
        (SegalGamma.hom_ext (by decide +revert)) x).trans (congrArg _ hux))
    rfl
  subst hz
  have := UnderUnits.isEquivalence_bendBefore_pair hU ev ux hev
  have := UnderUnits.isEquivalence_bendBefore_pair hU ev wm hev
  obtain ⟨q, -, -⟩ := UnderUnits.exists_exactPairing_of_zigzag_eq_id hU (hwm := rfl) β ε hx hu
    (hzu.symm.trans (hU _)) ht hux huz ((UnderUnits.leftUnitCell hU hx ux.swap huz).app u) adj
    hsymm h
  let := (UnderUnits.segalDiagram hU₀).symmetricCategory
  let := (UnderUnits.segalDiagram hU).symmetricCategory
  let L := SegalDiagram.levelFunctor (UnderUnits.targetDiagram F hU₀ hU hF') 1
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (UnderUnits.targetDiagram F hU₀ hU hF')
    (UnderUnits.segalDiagram hU₀) (UnderUnits.segalDiagram hU)
  have := b
  obtain ⟨j, -, -⟩ := exists_iso_of_exactPairing
    (@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ L _ A B p)
    (@BraidedCategory.exactPairing_swap _ _ _ _ (Extension.underObj hU v)
      (Extension.underObj hU u) q)
    (show L.obj A ≅ Extension.underObj hU u from ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩)
  exact ⟨⟨j.inv, j.hom, j.inv_hom_id, j.hom_inv_id⟩⟩

end FusionFieldTheory.Boundary
