import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CirclePowerImages
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.CircleFields
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBraidingLists
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetUnitors
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.RotationUnder
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ShadowInstance

/-!
# The operations of the free pair over the oriented circle

Read in the framed model along isomorphisms with the standard circles, the operations on the
circles of the powers of the free pair lie over those of the oriented circle, and so does the
symmetry, every closed 1-morphism being a product of circles.

## Main results

* `CobordismLow.FramedModel.exists_overCircle`: the operations lie over the oriented circle.
-/

open CategoryTheory Bicategory MonoidalCategory
open Canon Canon.Bord2 Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace CobordismLow.FramedModel

open FreeFramed (universalData)
open FramedTwoCell (Underlies)

/-- The value of a circle before closing. -/
theorem nonempty_map_legs_iso (q : ℤ) :
    Nonempty ((evalPseudofunctor model).map
        (universalData.evLeft ≫ universalData.circlePowers.pow (q, 0)) ≅
      (stateArrow (q - 1) : (FramedPoints.empty : FramedPoints) ⟶ pairEnd)) := by
  obtain ⟨z⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.positive
  obtain ⟨i⟩ := FreeFramed.nonempty_map_evLeft_comp_pow_iso model (ℓ := plusLine) ⟨z.symm⟩
    (fun m ↦ FramedBordism.nonempty_turnedLine_comp_iso FramedPoints.positive m 1)
    nonempty_evRight_iso_plusLine q
  obtain ⟨j⟩ := nonempty_coev_comp_turnedLine_iso (q - 1)
  exact ⟨i ≪≫ j⟩

/-- A chosen value of a circle before closing. -/
def legsValue (q : ℤ) :
    model.evalHom (universalData.evLeft ≫ universalData.circlePowers.pow (q, 0)) ≅
      (stateArrow (q - 1) : (FramedPoints.empty : FramedPoints) ⟶ pairEnd) :=
  (nonempty_map_legs_iso q).some

/-- A bordism isomorphic to a turned line of the pair lies over an isomorph of the identity. -/
theorem exists_iso_id_of_iso_lineArrow {M : (pairEnd : FramedPoints) ⟶ pairEnd} {n : ℤ}
    (e : M ≅ lineArrow n) {Z : BordismPoints ℤˣ}
    (hZ : Z.sheet = pairEnd.sheet.orientation) :
    ∃ t : Z ⟶ Z, FramedBordism.Underlies M t ∧ Nonempty (t ≅ 𝟙 Z) := by
  obtain rfl := pairEnd.eq_orientedPoints hZ
  obtain ⟨i, -, -⟩ := Underlies.exists_iso (.oriented M) (underlies_lineArrow n) e
  obtain ⟨j, -, -⟩ := Underlies.exists_iso (FramedBordism.Underlies.id hZ) (.oriented pairSheet)
    sheetIso
  exact ⟨_, .oriented M, ⟨i ≪≫ j.symm⟩⟩

/-- The value of a power on the object lies over an isomorph of the identity. -/
theorem exists_underlies_evalHom_pow (n : ℤ) :
    ∃ t : pairPoints (1 : ℤˣ) ⟶ pairPoints (1 : ℤˣ),
      FramedBordism.Underlies (model.evalHom (universalData.circlePowers.pow (n, 0))) t ∧
        Nonempty (t ≅ 𝟙 (pairPoints (1 : ℤˣ))) := by
  obtain ⟨s⟩ := universalData.nonempty_circlePowers_pow_iso n
  obtain ⟨l⟩ := nonempty_map_slide_iso n
  exact exists_iso_id_of_iso_lineArrow ((evalPseudofunctor model).map₂Iso s ≪≫ l)
    underlies_ev.source

/-- Rotations lie over identities. -/
theorem underlies_map_rotate (k q : ℤ)
    {N : (FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty}
    (e : (evalPseudofunctor model).map
      (universalData.circlePowers.circle universalData.adjLeft q) ≅ N)
    {X : Canon.BordismPoints ℤˣ} {A : X ⟶ X} (hA : FramedBordism.Underlies N A) :
    FramedTwoCell.Underlies (e.inv ≫ (evalPseudofunctor model).map₂
      (universalData.circlePowers.rotate universalData.adjLeft k q) ≫ e.hom) (𝟙 A) := by
  obtain ⟨z⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.positive
  obtain ⟨i⟩ := nonempty_map_legs_iso q
  obtain ⟨d⟩ := FreeFramed.nonempty_map_circlePowers_diag_iso model (ℓ := plusLine) ⟨z.symm⟩
    (fun m ↦ FramedBordism.nonempty_turnedLine_comp_iso FramedPoints.positive m 1)
    nonempty_evRight_iso_plusLine
    (ℓ' := fun m ↦
      (FramedBordism.turnedLine FramedPoints.negative m : data.minus ⟶ data.minus))
    (fun m ↦ nonempty_comp_ev_iso m) k
  exact SlidPowers.underlies_rotate _ _ (evalPseudofunctor model) k q
    (FramedBordism.rigid_oriented_of_iso i (rigid_oriented_stateTurn (q - 1)))
    rigid_oriented_ev
    (FramedBordism.nonempty_oriented_iso_id
      (d ≪≫ eqToIso (FramedBordism.turnedLine_disjUnion _ _ k))) e hA

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

/-- Evaluation on closed cells, into the closed framed bordisms. -/
abbrev closedEval : ((unit : FreeFramed.presentation.Free) ⟶ unit) ⥤
    ((FramedPoints.empty : FramedPoints) ⟶ FramedPoints.empty) :=
  endEval model

/-- Evaluation on closed cells is monoidal. -/
instance : closedEval.Monoidal := inferInstanceAs (endEval model).Monoidal

/-- The symmetry of standard circles lies over the symmetry. -/
theorem braidsOver_circleTurn (x y : ℤ) :
    FramedPoints.shadow.BraidsOver (circleTurn x : (unit : FramedPoints) ⟶ unit)
      (circleTurn y) := by
  intro a b ha hb
  have h₀ : BordismPoints.empty.sheet = FramedPoints.empty.sheet.orientation :=
    FramedPoints.orientedPoints_empty ▸ FramedPoints.empty.orientation_sheet.symm
  have h₁ : (pairPoints (1 : ℤˣ)).sheet = pairEnd.sheet.orientation := underlies_ev.source
  obtain ⟨R₁, hR₁, ⟨k₁⟩⟩ := FramedBordism.exists_underlies_rightUnitor h₀
    (FramedPoints.Bijection.rightUnit FramedPoints.empty).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  obtain ⟨R, hR, ⟨k⟩⟩ := FramedBordism.exists_underlies_rightUnitor h₁
    (FramedPoints.Bijection.rightUnit pairEnd).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  obtain ⟨L, hL, ⟨l⟩⟩ := FramedBordism.exists_underlies_leftUnitor_inv h₁
    (FramedPoints.Bijection.leftUnit pairEnd).symm
    fun u hu ↦ FramedPoints.Bijection.toFun_of_mem _ hu
  obtain rfl := FramedBordism.Underlies.unique ha ((underlies_stateTurn x).hcomp underlies_ev)
  obtain rfl := FramedBordism.Underlies.unique hb ((underlies_stateTurn y).hcomp underlies_ev)
  exact braid_circleTurn x y hR₁ k₁ hR k hL l

/-- The value of a closed 1-morphism is a list of standard circles. -/
theorem exists_evalHom_iso_listHom (x : (unit : FreeFramed.presentation.Free) ⟶ unit) :
    ∃ l, Nonempty (model.evalHom x ≅
      Generation.listHom (fun n ↦ (circleTurn n : (unit : FramedPoints) ⟶ unit)) l) := by
  obtain ⟨l, ⟨i⟩⟩ := FreeFramed.exists_iso_circles x
  refine ⟨l, ⟨(evalPseudofunctor model).map₂Iso (i ≪≫ eqToIso ?_) ≪≫
    Generation.listIso (evalPseudofunctor model) _ circleValue l⟩⟩
  clear i
  induction l with
  | nil => rfl
  | cons n l ih => exact congrArg (_ ≫ ·) ih

/-- Evaluation on closed cells keeps the symmetry over the symmetry. -/
theorem underlies_closedEval_braiding (P Q : (unit : FreeFramed.presentation.Free) ⟶ unit) :
    Underlies (Functor.LaxMonoidal.μ closedEval P Q ≫ closedEval.map (β_ P Q).hom ≫
        Functor.OplaxMonoidal.δ closedEval Q P)
      (β_ (closedShadow.obj (closedEval.obj P)) (closedShadow.obj (closedEval.obj Q))).hom := by
  obtain ⟨l, ⟨i⟩⟩ := exists_evalHom_iso_listHom P
  obtain ⟨l', ⟨j⟩⟩ := exists_evalHom_iso_listHom Q
  have h := CellShadow.braidsOver_of_lists (U := FramedPoints.shadow)
    (fun M ↦ ⟨_, underlies_closedShadow_obj M⟩) FramedBordism.Underlies.unique
    braidsOver_circleTurn i j _ _ (underlies_closedShadow_obj _) (underlies_closedShadow_obj _)
  rw [← evalCell_endUnitBraiding, ← Category.comp_id (evalCell model _),
    ← Category.id_comp (evalCell model _ ≫ _)] at h
  exact h

/-- The operations on the circles of the free pair lie over those of the oriented circle. -/
theorem exists_overCircle
    (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
    (turn) :
    ∃ e : ∀ q, closedEval.obj ((universalData.frobeniusOfTurns full turn).X q) ≅ circleTurn (q - 1),
      (universalData.frobeniusOfTurns full turn).OverCircle closedEval e := by
  let σ : ℤ → ((FramedPoints.empty : FramedPoints) ⟶ pairEnd) := fun q ↦ stateArrow (q - 1)
  have hσ : ∀ q, FramedBordism.Underlies (σ q) (Oriented.pointCellData (1 : ℤˣ)).coev :=
    fun q ↦ underlies_stateTurn (q - 1)
  have hv : FramedBordism.Underlies ev (Oriented.pointCellData (1 : ℤˣ)).ev := underlies_ev
  have P := exists_underlies_evalHom_pow
  let e := universalData.valueIso model (σ := σ) (v := evArrow) legsValue (Iso.refl _)
  refine ⟨e, ⟨fun q ↦ (hσ q).hcomp hv, fun q ↦ underlies_map_rotate 1 q (e q) ((hσ q).hcomp hv),
    fun h ↦ universalData.underlies_mul model legsValue (Iso.refl _) hσ hv P h,
    universalData.underlies_one model legsValue (Iso.refl _) hσ hv,
    universalData.underlies_counit model legsValue (Iso.refl _) hσ hv,
    fun h ↦ universalData.underlies_pair model legsValue (Iso.refl _) hσ hv P h,
    underlies_closedEval_braiding⟩⟩

end CobordismLow.FramedModel
