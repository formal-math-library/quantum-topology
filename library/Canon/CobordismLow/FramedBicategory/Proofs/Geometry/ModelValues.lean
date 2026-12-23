import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.LegImages
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.PantsListValue
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.PantsStrips
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.RotationValue
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Model
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.SlideImages

/-!
# Values in the model

Evaluation in the model takes the universal states to the turned coevaluations, so their circles
to the standard circles. Read so, the rotations, a birth, a death and, for every first leg and
turn, a pair of pants each way are values between lists of circles.

## Main definitions

* `CobordismLow.FramedModel.stateValue`, `CobordismLow.FramedModel.circleValue`.

## Main results

* `CobordismLow.FramedModel.exists_birth_value`, `exists_death_value`,
  `isListValue_rotation`, `exists_product_value`, `exists_coproduct_value`.
-/

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace CobordismLow.FramedModel

/-- A turned line on the positive point, between the values of the positive point. -/
abbrev plusLine (n : ℤ) : (data.plus : FramedPoints) ⟶ data.plus :=
  FramedBordism.turnedLine FramedPoints.positive n

/-- The first turned line gives the right adjoint of the evaluation. -/
theorem nonempty_evRight_iso_plusLine :
    Nonempty ((FullyDualData.ofModel model).evRight ≅
      (FullyDualData.ofModel model).coev ≫ tensorHom (plusLine 1) (𝟙 data.minus)) :=
  nonempty_coevFold_iso_coev_comp_turnedLine

/-- The universal states evaluate to the turned coevaluations. -/
theorem nonempty_map_state_iso (n : ℤ) :
    Nonempty ((evalPseudofunctor model).map (FreeFramed.universalData.state n) ≅
      (stateTurn n : (unit : FramedPoints) ⟶ tensorObj data.plus data.minus)) := by
  obtain ⟨z⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.positive
  obtain ⟨i⟩ := FreeFramed.nonempty_evalHom_serrePow_iso model (ℓ := plusLine) ⟨z.symm⟩
    (fun m ↦ FramedBordism.nonempty_turnedLine_comp_iso FramedPoints.positive m 1)
    nonempty_evRight_iso_plusLine n
  obtain ⟨k⟩ := nonempty_coev_comp_turnedLine_iso n
  exact ⟨whiskerLeftIso (FullyDualData.ofModel model).coev (tensorIso i (Iso.refl _)) ≪≫ k⟩

/-- A value of the universal state. -/
def stateValue (n : ℤ) :
    (evalPseudofunctor model).map (FreeFramed.universalData.state n) ≅
      (stateTurn n : (unit : FramedPoints) ⟶ tensorObj data.plus data.minus) :=
  (nonempty_map_state_iso n).some

/-- The value of a circle of states. -/
def circleValue (n : ℤ) :
    (evalPseudofunctor model).map (FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) ≅
      (endsFunctor (rfl : FramedPoints.empty = _)).obj (circleTurn n) :=
  Generation.circleIso (F := evalPseudofunctor model) (s := FreeFramed.universalData.state)
    (e₀ := FreeFramed.universalData.ev) stateValue (Iso.refl _) n

/-- A framed birth of a standard circle is a value. -/
theorem exists_birth_value : ∃ (a : ℤ) (θ : FramedBordism.id FramedPoints.empty ⟶ circleTurn a),
    HEq (FramedTwoCell.oriented θ) (Canon.Bord2.circleBirth (1 : ℤˣ)) ∧
      Generation.IsListValue (evalPseudofunctor model)
        (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) circleValue
        ((endsFunctor rfl).map θ) := by
  obtain ⟨σ₀⟩ := FreeFramed.universalData.nonempty_evLeft_iso_state
  have h : (evalPseudofunctor model).map₂ FreeFramed.universalData.adjLeft.unit = leftUnit := by
    change evalCell model ((universalModel (P := FreeFramed.presentation)).hom₂ .leftUnit) = _
    rw [eq_of_heq (FreeFramed.universalModel_hom₂ FreeFramed.Cell.leftUnit)]
    rfl
  obtain ⟨j, hj⟩ := Generation.exists_birth_isListValue (F := evalPseudofunctor model)
    (s := FreeFramed.universalData.state) (S := fun n ↦ stateArrow n) (E := evArrow)
    stateValue (Iso.refl _) (L := coevFoldArrow 1) (Iso.refl _) σ₀
    FreeFramed.universalData.adjLeft.unit leftUnit (by
      erw [h, id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id, Category.comp_id,
        Category.id_comp]
      exact Category.comp_id _)
  exact ⟨-1, leftUnit ≫ j.hom ▷ evArrow, heq_oriented_leftUnit_comp j, hj⟩

/-- A framed death of a standard circle is a value. -/
theorem exists_death_value : ∃ (a : ℤ) (θ : circleTurn a ⟶ FramedBordism.id FramedPoints.empty),
    HEq (FramedTwoCell.oriented θ) (Canon.Bord2.circleDeath (1 : ℤˣ)) ∧
      Generation.IsListValue (evalPseudofunctor model)
        (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) circleValue
        ((endsFunctor rfl).map θ) := by
  obtain ⟨σ₀⟩ := FreeFramed.universalData.nonempty_evRight_iso_state
  have h : (evalPseudofunctor model).map₂ FreeFramed.universalData.adjRight.counit =
      rightCounit := by
    change evalCell model ((universalModel (P := FreeFramed.presentation)).hom₂ .rightCounit) = _
    rw [eq_of_heq (FreeFramed.universalModel_hom₂ FreeFramed.Cell.rightCounit)]
    rfl
  obtain ⟨j, hj⟩ := Generation.exists_death_isListValue (F := evalPseudofunctor model)
    (s := FreeFramed.universalData.state) (S := fun n ↦ stateArrow n) (E := evArrow)
    stateValue (Iso.refl _) (R := coevFoldArrow (-1)) (Iso.refl _) σ₀
    FreeFramed.universalData.adjRight.counit rightCounit (by
      erw [h, id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp, Category.id_comp,
        Category.comp_id]
      exact Category.id_comp _)
  exact ⟨1, j.inv ▷ evArrow ≫ rightCounit, heq_oriented_comp_rightCounit j, hj⟩

/-- Rotations of standard circles are values. -/
theorem isListValue_rotation (n k : ℤ) :
    Generation.IsListValue (evalPseudofunctor model)
      (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) circleValue
      ((endsFunctor rfl).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k)) := by
  obtain ⟨z⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.positive
  obtain ⟨t, ⟨i⟩, hev, hst⟩ := FreeFramed.exists_slide_image model (ℓ := plusLine)
    (ℓ' := fun k ↦ (FramedBordism.turnedLine FramedPoints.negative k : data.minus ⟶ data.minus))
    ⟨z.symm⟩ (fun m ↦ FramedBordism.nonempty_turnedLine_comp_iso FramedPoints.positive m 1)
    nonempty_evRight_iso_plusLine (fun m ↦ nonempty_comp_ev_iso m) k
  exact Generation.isListValue_rotationHom rfl rfl circleValue n k ⟨Iso.refl _⟩
    (S := stateArrow n) HEq.rfl ⟨stateValue n⟩ (E := evArrow) HEq.rfl ⟨Iso.refl _⟩
    ⟨i ≪≫ eqToIso (FramedBordism.turnedLine_disjUnion _ _ k)⟩ hev (hst n)

/-- Values between lists, read at the empty object. -/
abbrev IsClosedValue {P Q : FramedBordism FramedPoints.empty FramedPoints.empty} (θ : P ⟶ Q) :
    Prop :=
  Generation.IsListValue (evalPseudofunctor model)
    (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) circleValue
    ((endsFunctor rfl).map θ)

/-- The slide of a power of the Serre automorphism on the object has a turned line as value. -/
theorem nonempty_map_slide_iso (n : ℤ) :
    Nonempty ((evalPseudofunctor model).map (tensorHom (FreeFramed.universalData.serrePow n)
      (𝟙 FreeFramed.universalData.minus)) ≅ lineArrow n) := by
  obtain ⟨z⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.positive
  obtain ⟨z'⟩ := FramedBordism.nonempty_turnedLine_zero_iso FramedPoints.negative
  obtain ⟨i⟩ := FreeFramed.nonempty_evalHom_serrePow_iso model (ℓ := plusLine) ⟨z.symm⟩
    (fun m ↦ FramedBordism.nonempty_turnedLine_comp_iso FramedPoints.positive m 1)
    nonempty_evRight_iso_plusLine n
  obtain ⟨p⟩ := nonempty_pairLine_iso n
  exact ⟨tensorIso i (z' : 𝟙 (data.minus : FramedPoints) ≅ _) ≪≫ p.symm⟩

/-- The comparison of two identifications is the identity. -/
theorem refl_trans_whisker {B : Type*} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (Iso.refl (f ≫ g) ≪≫ whiskerRightIso (Iso.refl f) g ≪≫ whiskerLeftIso f (Iso.refl g)).hom =
      𝟙 (f ≫ g) := by
  simp

/-- For every first leg and turn, some product cell is a value. -/
theorem exists_product_value (x n : ℤ) : ∃ (y z : ℤ)
    (J : stateArrow y ≅ coevFoldArrow 1 ≫ lineArrow n)
    (I : stateArrow x ≫ lineArrow n ≅ stateArrow z), IsClosedValue (productCell J.hom I.hom) := by
  obtain ⟨et⟩ := nonempty_map_slide_iso n
  obtain ⟨l⟩ := FreeFramed.universalData.nonempty_evLeft_iso_state
  obtain ⟨m⟩ := FreeFramed.universalData.nonempty_state_shift (-1) n
  obtain ⟨σ₂⟩ := FreeFramed.universalData.nonempty_state_shift x n
  have h : (evalPseudofunctor model).map₂ FreeFramed.universalData.adjLeft.counit =
      leftCounit := by
    change evalCell model ((universalModel (P := FreeFramed.presentation)).hom₂ .leftCounit) = _
    rw [eq_of_heq (FreeFramed.universalModel_hom₂ FreeFramed.Cell.leftCounit)]
    rfl
  obtain ⟨J, I, hJI⟩ := Generation.exists_product_isListValue (F := evalPseudofunctor model)
    (s := FreeFramed.universalData.state) (S := fun n ↦ stateArrow n) (E := evArrow)
    stateValue (Iso.refl _) et (L := coevFoldArrow 1) (Iso.refl _)
    FreeFramed.universalData.adjLeft.counit adjLeft (by
      erw [h]
      exact ((Category.comp_id _).trans ((Category.id_comp adjLeft.counit).symm.trans
        (congrArg (· ≫ adjLeft.counit) (refl_trans_whisker evArrow (coevFoldArrow 1)).symm))))
    (m.symm ≪≫ whiskerRightIso l.symm _) σ₂
  exact ⟨-1 + n, x + n, J, I, hJI⟩

/-- For every first leg and turn, some coproduct cell is a value. -/
theorem exists_coproduct_value (y n : ℤ) : ∃ (x z : ℤ)
    (J : coevFoldArrow (-1) ≫ lineArrow n ≅ stateArrow z)
    (I : stateArrow x ≅ stateArrow y ≫ lineArrow n), IsClosedValue (coproductCell I.hom J.hom) := by
  obtain ⟨et⟩ := nonempty_map_slide_iso n
  obtain ⟨r⟩ := FreeFramed.universalData.nonempty_evRight_iso_state
  obtain ⟨m⟩ := FreeFramed.universalData.nonempty_state_shift 1 n
  obtain ⟨σ₂⟩ := FreeFramed.universalData.nonempty_state_shift y n
  have h : (evalPseudofunctor model).map₂ FreeFramed.universalData.adjRight.unit =
      rightUnit := by
    change evalCell model ((universalModel (P := FreeFramed.presentation)).hom₂ .rightUnit) = _
    rw [eq_of_heq (FreeFramed.universalModel_hom₂ FreeFramed.Cell.rightUnit)]
    rfl
  obtain ⟨J, I, hJI⟩ := Generation.exists_coproduct_isListValue (F := evalPseudofunctor model)
    (s := FreeFramed.universalData.state) (S := fun n ↦ stateArrow n) (E := evArrow)
    stateValue (Iso.refl _) et (R := coevFoldArrow (-1)) (Iso.refl _)
    FreeFramed.universalData.adjRight.unit adjRight (by
      erw [h]
      exact ((congrArg (rightUnit ≫ ·) (refl_trans_whisker evArrow (coevFoldArrow (-1)))).trans
        ((Category.comp_id rightUnit).trans (Category.id_comp adjRight.unit).symm)))
    (whiskerRightIso r _ ≪≫ m) σ₂.symm
  exact ⟨y + n, 1 + n, J, I, hJI⟩

end CobordismLow.FramedModel
