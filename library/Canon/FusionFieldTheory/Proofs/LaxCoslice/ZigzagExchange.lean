/-
The exact pairing of a zigzag of two squares.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorExchange
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ZigzagReading
import Canon.FusionFieldTheory.Proofs.LaxCoslice.PairingImage

/-!
# The exact pairing of a zigzag under the units

The exchange takes the arrow of a square of an evaluation to that of the square preceded by the
exchange of the factors.  So a zigzag of two squares which is the identity gives an exact pairing
with the square of the coevaluation and the exchanged square of the evaluation.

## Main results

* `FusionFieldTheory.UnderUnits.evaluationArrow_eq_braidIso`: the exchanged evaluation.
* `FusionFieldTheory.UnderUnits.exists_exactPairing_of_zigzag_eq_id`: **the exact pairing.**
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart MonoidalCategory
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {x y q : LabelBicat hC oneLabel} {v : U oneLabel ⟶ y} {u : U oneLabel ⟶ x}
  {wq : TensorObj hC y x q} {wm : TensorObj hC x y q} (hwm : wm.swap = wq)
  {c : U oneLabel ⟶ q} (β : c ⟶ (TensorObj.tensor (unitTensor hU) wq).obj (v, u))
  {ev : q ⟶ U oneLabel}
  (ε : (TensorObj.tensor (unitTensor hU) wm).obj (u, v) ≫ ev ⟶ 𝟙 (U oneLabel))

/-- An arrow between two comparisons, followed by an arrow through them. -/
private theorem through_comp {D : Type*} [Category D] {A I P Q R S : D} {b : P ⟶ S}
    {tS : S ⟶ Q} (tR : P ⟶ R) {E : R ⟶ Q} {g : Q ⟶ I} {g' : R ⟶ I} (i : I ⟶ A)
    (h : b ≫ tS = tR ≫ E) (hg : E ≫ g = g') : b ≫ tS ≫ g ≫ i = tR ≫ g' ≫ i := by
  simp [reassoc_of% h, reassoc_of% hg]

/-- The exchanged arrow of a square of an evaluation. -/
theorem braidIso_evaluationArrow :
    ((segalDiagram hU).braidIso (point hU v) (point hU u)).hom ≫ evaluationArrow hU wm ε =
      evaluationArrow hU wq
        (((Boundary.exchangeIso (unitTensor_swap hU) hwm).hom.app (v, u)) ▷ ev ≫ ε) := by
  have h := braidIso_comp_tensorIso_exchange hU hwm v u
  let E : point hU ((TensorObj.tensor (unitTensor hU) wq).obj (v, u)) ≅
      point hU ((TensorObj.tensor (unitTensor hU) wm).obj (u, v)) :=
    BicatCoslice.cellIso ((Boundary.exchangeIso (unitTensor_swap hU) hwm).app (v, u))
  have hg : E.hom ≫ (BicatCoslice.homMk
      (X := (⟨q, (TensorObj.tensor (unitTensor hU) wm).obj (u, v)⟩ : BicatCoslice (U oneLabel)))
      (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε : point hU _ ⟶ point hU (𝟙 (U oneLabel))) =
      BicatCoslice.homMk
        (X := (⟨q, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨U oneLabel, 𝟙 _⟩) ev
          (((Boundary.exchangeIso (unitTensor_swap hU) hwm).hom.app (v, u)) ▷ ev ≫ ε) :=
    BicatCoslice.cellIso_hom_comp _ ev ε
  exact through_comp (D := gammaLevel (diagram hU) 1) _ _ (E := E.hom) h hg

/-- Two exchanges cancel under the units. -/
private theorem braidIso_comp_braidIso (X Y : gammaLevel (diagram hU) 1) :
    ((segalDiagram hU).braidIso X Y).hom ≫ ((segalDiagram hU).braidIso Y X).hom = 𝟙 _ := by
  let := (segalDiagram hU).symmetricCategory
  exact SymmetricCategory.symmetry X Y

/-- Two exchanges cancel in front of an arrow. -/
private theorem eq_comp_of_comp_eq {D : Type*} [Category D] {P Q R : D} {b : P ⟶ Q} {b' : Q ⟶ P}
    {e : P ⟶ R} {e' : Q ⟶ R} (hb : b ≫ b' = 𝟙 P) (h : b' ≫ e = e') : e = b ≫ e' := by
  simp [← h, reassoc_of% hb]

include hwm in
/-- The arrow of a square of an evaluation is the exchange before that of the exchanged square. -/
theorem evaluationArrow_eq_braidIso :
    evaluationArrow hU wm ε =
      ((segalDiagram hU).braidIso (point hU u) (point hU v)).hom ≫ evaluationArrow hU wq
        (((Boundary.exchangeIso (unitTensor_swap hU) hwm).hom.app (v, u)) ▷ ev ≫ ε) :=
  eq_comp_of_comp_eq (D := gammaLevel (diagram hU) 1) (braidIso_comp_braidIso hU _ _)
    (braidIso_evaluationArrow hU hwm ε)

section Pairing

open FusionFieldTheory.Extension (underObj underHom)

variable {t : LabelBicat hC oneLabel} {wt : TensorObj hC q x t} {wt' : TensorObj hC x q t}
  {zt : TripleObj hC x y x} (hx : (labelMap hC (gammaToZero 1)).obj x = U noLabel)
  {zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel)}
  (hu : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU) (unitTensor hU))
  (hzu : zu.triple = U threeLabel) (ht : TripleObj.Bracketing zt wm wt wq wt')
  {ux : TensorObj hC x (U oneLabel) x} (hxl : (labelMap hC inlLabel).obj x = ux.pair)
  {uz : TensorObj hC (U oneLabel) x x} (hz : (labelMap hC inrLabel).obj x = uz.pair)
  (split : (TensorObj.tensor (unitTensor hU) uz).obj (𝟙 (U oneLabel), u) ≅ u)
  (adj : Bicategory.Adjunction ((TensorObj.bendBefore uz wq ev).obj v) u)
  [(TensorObj.bendBefore uz wq ev).Full] [(TensorObj.bendBefore uz wq ev).Faithful]
  [(TensorObj.bendBefore wq wq ev).Full] [(TensorObj.bendBefore wq wq ev).Faithful]
  (hsymm : ∀ s r : underObj hU v ⟶ underObj hU v,
    (∃ (g : y ⟶ y) (a : v ≫ g ⟶ v), Nonempty (g ≅ 𝟙 y) ∧ s = underHom hU g a) →
      s ≫ r = 𝟙 _ → r ≫ s = 𝟙 _)

include hwm hu hzu ht split adj hsymm in
/-- **The exact pairing of two squares.** When the zigzag of two squares under the units is the
identity, the square of the coevaluation and the exchanged square of the evaluation are those of
an exact pairing. -/
theorem exists_exactPairing_of_zigzag_eq_id
    (h : BicatCoslice.homMk (X := (⟨x, u⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨t, (TensorObj.tensor (unitTensor hU) wt).obj
          ((TensorObj.tensor (unitTensor hU) wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 x, c))
        (Boundary.bracketedCell hu ht (rightUnitCell hU hx ux hxl) β u) ≫
      BicatCoslice.homMk (Y := ⟨x, u⟩) (Boundary.evBesideSelf wt uz ev)
        (Boundary.closedCell wt (leftUnitCell hU hx uz hz) ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice (U oneLabel))) :
    ∃ p : ExactPairing (underObj hU v) (underObj hU u),
      p.coevaluation' = (unitBaseIso hU).hom ≫
          underHom hU c ((Bicategory.leftUnitor c).hom ≫ β) ≫ (tensorIso hU wq v u).inv ∧
        p.evaluation' = ((segalDiagram hU).braidIso (underObj hU u) (underObj hU v)).hom ≫
          (tensorIso hU wq v u).hom ≫ underHom hU ev
              (((Boundary.exchangeIso (unitTensor_swap hU) hwm).hom.app (v, u)) ▷ ev ≫ ε) ≫
            (unitBaseIso hU).inv := by
  have hz' := zigzag_eq_id hU hx hu hzu ht hxl hz β ε h
  rw [evaluationArrow_eq_braidIso hU hwm ε] at hz'
  exact exists_exactPairing_of_zigzag wq ev _ split adj hsymm (unitBaseIso hU)
    (coevaluationArrow hU wq β) hz'

end Pairing

end FusionFieldTheory.UnderUnits
