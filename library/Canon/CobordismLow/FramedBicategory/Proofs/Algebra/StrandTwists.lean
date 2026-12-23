/-
The twists of a strand by the adjoints of the evaluation of fully dual data.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PowerCharts
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Serre
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.TQFT.Extended.ElbowCells

/-!
# The twists of a strand

For fully dual data the left adjoint of the evaluation inserted after the object and folded, and the
right adjoint inserted before it and folded, are two adjoint endomorphisms of the object. They are
the inverse of the Serre automorphism and the Serre automorphism, so the unit and the counit of
their adjunction are invertible. These two cells are induced by coherent integral powers.

## Main definitions

* `CobordismLow.FullyDualData.strandLeft`, `strandRight`: the two twists.
* `CobordismLow.FullyDualData.strandAdjunction`: their adjunction, composed of the two adjunctions
  of the evaluation.
* `CobordismLow.FullyDualData.strandPowers`: powers whose cancellations are its unit and counit.

## Main results

* `CobordismLow.FullyDualData.nonempty_strandRight_iso_serre`: the right twist is the Serre
  automorphism.
* `CobordismLow.FullyDualData.cancel_strandPowers_true`, `cancel_strandPowers_false`: the
  cancellations of the powers.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

/-- An adjunction whose right adjoint has a weak inverse has an invertible unit and an invertible
counit. -/
theorem isIso_unit_counit_of_weakInverse {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} {g' : a ⟶ b} (adj : f ⊣ g) (i : Canon.WeakInverse g g') :
    IsIso adj.unit ∧ IsIso adj.counit := by
  have ha : (precomp a g).IsEquivalence := Canon.HomFunctor.isEquivalence_precomp i a
  have hb : (precomp b g).IsEquivalence := Canon.HomFunctor.isEquivalence_precomp i b
  have := (Canon.precompAdjunction adj a).isEquivalence_right_of_isEquivalence_left
  have := (Canon.precompAdjunction adj b).isEquivalence_right_of_isEquivalence_left
  constructor
  · have h : IsIso ((λ_ (𝟙 a)).inv ≫ adj.unit ▷ 𝟙 a ≫ (α_ f g (𝟙 a)).hom) :=
      inferInstanceAs (IsIso ((Canon.precompAdjunction adj a).unit.app (𝟙 a)))
    simpa using h
  · have h : IsIso ((α_ g f (𝟙 b)).inv ≫ adj.counit ▷ 𝟙 b ≫ (λ_ (𝟙 b)).hom) :=
      inferInstanceAs (IsIso ((Canon.precompAdjunction adj b).counit.app (𝟙 b)))
    simpa using h

/-- The triangle of an adjunction, for the counit and an inverse of the unit. -/
theorem counit_whiskerRight_of_inverse {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) [IsIso adj.unit] :
    adj.counit ▷ g ≫ (λ_ g).hom = (α_ g f g).hom ≫ g ◁ inv adj.unit ≫ (ρ_ g).hom := by
  have h : g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
    rw [← adj.right_triangle]
    simp [rightZigzag, bicategoricalComp]
  rw [← cancel_epi (α_ g f g).inv, Iso.inv_hom_id_assoc, ← cancel_epi (g ◁ adj.unit),
    ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, reassoc_of% h]
  simp

namespace FullyDualData

open Canon Canon.SymmetricMonoidalBicategoryData Canon.Bord2

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] (D : FullyDualData M)

/-- The turned left adjoint inserted after the object. -/
abbrev insertLeft : D.plus ⟶ tensorObj (tensorObj D.plus D.minus) D.plus :=
  ((SymmetricMonoidalBicategoryData.rightUnitor D.plus).hom ≫
      tensorHom (𝟙 D.plus) (D.evLeft ≫ braiding D.plus D.minus)) ≫
    (SymmetricMonoidalBicategoryData.associator D.plus D.minus D.plus).inv

/-- The right adjoint inserted before the object. -/
abbrev insertRight : D.plus ⟶ tensorObj (tensorObj D.plus D.minus) D.plus :=
  (SymmetricMonoidalBicategoryData.leftUnitor D.plus).inv ≫ tensorHom D.evRight (𝟙 D.plus)

/-- The twist of the object by the left adjoint of the evaluation. -/
abbrev strandLeft : D.plus ⟶ D.plus :=
  D.insertLeft ≫ ElbowCells.foldLeft D.ev

/-- The twist of the object by the right adjoint of the evaluation. -/
abbrev strandRight : D.plus ⟶ D.plus :=
  D.insertRight ≫ ElbowCells.foldRight (b := D.minus) (braiding D.minus D.plus ≫ D.ev)

/-- The turned evaluation beside the object, with its left adjoint. -/
abbrev besideAdjunction :
    tensorHom (𝟙 D.plus) (D.evLeft ≫ braiding D.plus D.minus) ⊣
      tensorHom (𝟙 D.plus) (braiding D.minus D.plus ≫ D.ev) :=
  BicatAdjunction.tensor (Bicategory.Adjunction.id D.plus)
    (D.adjLeft.comp (BicatAdjunction.braiding D.plus D.minus))

/-- The twist by the left adjoint is left adjoint to the twist by the right adjoint. -/
def strandAdjunction : D.strandLeft ⊣ D.strandRight :=
  (((Equivalence.homAdjunction (SymmetricMonoidalBicategoryData.rightUnitor D.plus)).comp
      D.besideAdjunction).comp
    (Equivalence.invAdjunction
      (SymmetricMonoidalBicategoryData.associator D.plus D.minus D.plus))).comp
    ((BicatAdjunction.tensor D.adjRight (Bicategory.Adjunction.id D.plus)).comp
      (Equivalence.homAdjunction (SymmetricMonoidalBicategoryData.leftUnitor D.plus)))

open MonoidalCategory ClassCategory in
/-- The twist by the right adjoint is the Serre automorphism. -/
theorem nonempty_strandRight_iso_serre : Nonempty (D.strandRight ≅ D.serre) := by
  let x : ClassCategory M := ⟨D.plus⟩
  let y : ClassCategory M := ⟨D.minus⟩
  refine nonempty_iso ?_
  refine Eq.trans ?_ (serre_eq_turnedEv (X := x) (D := y) (cls D.ev) (cls D.evRight)).symm
  change ((λ_ x).inv ≫ (cls D.evRight ⊗ₘ 𝟙 x)) ≫
    ((α_ x y x).hom ≫ (𝟙 x ⊗ₘ ((β_ y x).hom ≫ cls D.ev)) ≫ (ρ_ x).hom) = _
  rw [tensorHom_id, id_tensorHom, Category.assoc]
  rfl

/-- A weak inverse of the twist by the right adjoint. -/
theorem exists_strandRight_inverse : ∃ g, Nonempty (WeakInverse D.strandRight g) := by
  obtain ⟨i⟩ := D.nonempty_strandRight_iso_serre
  obtain ⟨u⟩ := D.nonempty_serre_comp_serreInv
  obtain ⟨c⟩ := D.nonempty_serreInv_comp_serre
  exact ⟨D.serreInv, ⟨⟨(whiskerRightIso i _ ≪≫ u).symm, whiskerLeftIso _ i ≪≫ c⟩⟩⟩

/-- The unit and the counit of the adjunction of the twists are invertible. -/
theorem isIso_strandAdjunction :
    IsIso D.strandAdjunction.unit ∧ IsIso D.strandAdjunction.counit := by
  obtain ⟨g, ⟨i⟩⟩ := D.exists_strandRight_inverse
  exact isIso_unit_counit_of_weakInverse D.strandAdjunction i

/-- Two opposite twists cancel by the counit. -/
def strandCancelRight : D.strandRight ≫ D.strandLeft ≅ 𝟙 D.plus :=
  @asIso _ _ _ _ D.strandAdjunction.counit D.isIso_strandAdjunction.2

/-- Two opposite twists cancel by the inverse of the unit. -/
def strandCancelLeft : D.strandLeft ≫ D.strandRight ≅ 𝟙 D.plus :=
  (@asIso _ _ _ _ D.strandAdjunction.unit D.isIso_strandAdjunction.1).symm

/-- The two cancellations satisfy the triangle. -/
theorem strandCancel_triangle :
    D.strandCancelRight.hom ▷ D.strandRight ≫ (λ_ D.strandRight).hom =
      (α_ _ _ _).hom ≫ D.strandRight ◁ D.strandCancelLeft.hom ≫ (ρ_ D.strandRight).hom := by
  have := D.isIso_strandAdjunction.1
  exact counit_whiskerRight_of_inverse D.strandAdjunction

/-- There are powers whose cancellations are the unit and the counit of the twists. -/
theorem exists_strandPowers : ∃ (W : IntPowers D.plus) (r : D.strandRight ≅ W.pow 1)
    (l : D.strandLeft ≅ W.pow (-1)),
      W.cancel r l true = D.strandCancelRight ∧ W.cancel r l false = D.strandCancelLeft :=
  IntPowers.exists_cancel_eq _ _ D.strandCancel_triangle

/-- Powers whose cancellations are the unit and the counit of the twists. -/
def strandPowers : IntPowers D.plus :=
  D.exists_strandPowers.choose

/-- The power one is the twist by the right adjoint. -/
def strandChartRight : D.strandRight ≅ D.strandPowers.pow 1 :=
  D.exists_strandPowers.choose_spec.choose

/-- The power minus one is the twist by the left adjoint. -/
def strandChartLeft : D.strandLeft ≅ D.strandPowers.pow (-1) :=
  D.exists_strandPowers.choose_spec.choose_spec.choose

/-- Right followed by left, the powers cancel by the counit. -/
theorem cancel_strandPowers_true :
    D.strandPowers.cancel D.strandChartRight D.strandChartLeft true = D.strandCancelRight :=
  D.exists_strandPowers.choose_spec.choose_spec.choose_spec.1

/-- Left followed by right, the powers cancel by the inverse of the unit. -/
theorem cancel_strandPowers_false :
    D.strandPowers.cancel D.strandChartRight D.strandChartLeft false = D.strandCancelLeft :=
  D.exists_strandPowers.choose_spec.choose_spec.choose_spec.2

end FullyDualData

end CobordismLow
