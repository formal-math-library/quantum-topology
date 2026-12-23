/-
Rows of a symmetric Frobenius object and its dual read as tensor powers.
-/
import Canon.Lemmas.DefectTQFT.FRS.NetworkRotation
import Canon.Lemmas.DefectTQFT.FRS.PlanarWord
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeObjects

/-!
# Signed rows of a Frobenius object

The pairing identifies a Frobenius object with its dual, so the object of a row of signed copies of
it is a tensor power, and the value of a diagram between such rows is a morphism of tensor powers.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.dualIso`: the object and its dual.
* `DefectTQFT.FrobeniusNetwork.rowIso`: the object of a signed row and the tensor power.
* `DefectTQFT.FrobeniusNetwork.Reads`: a morphism of rows reads as one of tensor powers.

## Main results

* `DefectTQFT.FrobeniusNetwork.Reads.comp`: readings compose.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TangleB.RibbonCat

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A]

/-- The map from the dual back, through the copairing. -/
def fromDual : (Aᘁ : C) ⟶ A :=
  (ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ copairing A ≫ (α_ (Aᘁ : C) A A).inv ≫
    ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom

/-- The pairing map has `fromDual` as a retraction. -/
theorem pairingMapRight_fromDual :
    TensorCat.pairingMapRight A ε[A] ≫ fromDual A = 𝟙 A := by
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ⊗≫
        ((pairing A ▷ (Aᘁ : C)) ≫ 𝟙_ C ◁ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ copairing A)) ⊗≫
          ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by
        simp only [TensorCat.pairingMapRight, pairing, fromDual]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ⊗≫ (A ⊗ A) ◁ ((Aᘁ : C) ◁ copairing A) ⊗≫
          (pairing A ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ 𝟙_ C ≫ (A ⊗ (Aᘁ : C)) ◁ copairing A) ⊗≫
          A ◁ (A ◁ ε_ A (Aᘁ : C) ▷ A) ⊗≫ pairing A ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ copairing A ⊗≫
          A ◁ ((η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ▷ A) ⊗≫ pairing A ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        have h := whiskerLeft_copairing_pairing A
        calc _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [h]; monoidal

/-- The pairing map has `fromDual` as a section. -/
theorem fromDual_pairingMapRight :
    fromDual A ≫ TensorCat.pairingMapRight A ε[A] = 𝟙 _ := by
  calc _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ copairing A ⊗≫
        (ε_ A (Aᘁ : C) ▷ A ≫ 𝟙_ C ◁ ((ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C))) ⊗≫
          pairing A ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [TensorCat.pairingMapRight, pairing, fromDual]
        monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (copairing A ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ A (Aᘁ : C)) ⊗≫
          (ε_ A (Aᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ pairing A) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫
          (Aᘁ : C) ◁ (((copairing A ▷ A) ≫ (α_ A A A).hom ≫ A ◁ pairing A) ▷ (Aᘁ : C)) ⊗≫
            ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [copairing_whiskerRight_pairing A]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal


/-- The pairing identifies the object with its dual. -/
def dualIso : A ≅ (Aᘁ : C) where
  hom := TensorCat.pairingMapRight A ε[A]
  inv := fromDual A
  hom_inv_id := pairingMapRight_fromDual A
  inv_hom_id := fromDual_pairingMapRight A

omit [RightRigidCategory C] [FrobeniusObj A] in
/-- An evaluation is determined by its zigzag with the coevaluation. -/
theorem eq_evaluation_of_zigzag {X Y : C} [ExactPairing X Y] {q : Y ⊗ X ⟶ 𝟙_ C}
    (h : η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ q = (λ_ X).hom ≫ (ρ_ X).inv) : q = ε_ X Y := by
  have h1 : 𝟙 _ ⊗≫ Y ◁ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ q) ⊗≫ ε_ X Y ⊗≫ 𝟙 _ = ε_ X Y := by
    rw [h]
    monoidal
  rw [← h1]
  symm
  calc _ = 𝟙 _ ⊗≫ Y ◁ η_ X Y ▷ X ⊗≫ ((Y ⊗ X) ◁ q ≫ ε_ X Y ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ▷ X ⊗≫ q := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal

/-- The cup into the object and its dual reads as the copairing. -/
theorem coevaluation_fromDual : η_ A (Aᘁ : C) ≫ A ◁ fromDual A = copairing A := by
  calc _ = 𝟙 _ ⊗≫ (η_ A (Aᘁ : C) ▷ 𝟙_ C ≫ (A ⊗ (Aᘁ : C)) ◁ copairing A) ⊗≫
        A ◁ (ε_ A (Aᘁ : C) ▷ A) ⊗≫ 𝟙 _ := by
        simp only [fromDual]
        monoidal
    _ = 𝟙 _ ⊗≫ copairing A ⊗≫ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

/-- The cap out of the dual and the object reads as the pairing. -/
theorem evaluation_eq_fromDual : ε_ A (Aᘁ : C) = fromDual A ▷ A ≫ pairing A := by
  symm
  refine eq_evaluation_of_zigzag ?_
  calc _ = ((η_ A (Aᘁ : C) ≫ A ◁ fromDual A) ▷ A) ≫ (α_ A A A).hom ≫ A ◁ pairing A := by
        monoidal
    _ = _ := by
        rw [coevaluation_fromDual, copairing_whiskerRight_pairing]

/-- The cup of the other direction reads as the copairing. -/
theorem coevaluation_twistedPairing_fromDual [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    @ExactPairing.coevaluation C _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A) ≫
      fromDual A ▷ A = copairing A := by
  rw [← ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ A]
  calc _ = η_ A (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom ≫ fromDual A ▷ A ≫ A ◁ θ.hom.app A := by
        simp only [Category.assoc]
        erw [whisker_exchange]
    _ = (η_ A (Aᘁ : C) ≫ A ◁ fromDual A) ≫ (β_ A A).hom ≫ A ◁ θ.hom.app A := by
        simp only [Category.assoc, BraidedCategory.braiding_naturality_right_assoc]
    _ = _ := by
        rw [coevaluation_fromDual]
        exact (copairing_braiding_twist A hθ hs).1

/-- The cap of the other direction reads as the pairing. -/
theorem evaluation_twistedPairing_eq [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    @ExactPairing.evaluation C _ _ (Aᘁ : C) A (TensorCat.twistedPairing θ A) =
      A ◁ fromDual A ≫ pairing A := by
  let := TensorCat.twistedPairing θ A
  symm
  refine eq_evaluation_of_zigzag ?_
  have hc : η_ (Aᘁ : C) A = copairing A ≫ TensorCat.pairingMapRight A ε[A] ▷ A := by
    rw [← coevaluation_twistedPairing_fromDual A hθ hs, Category.assoc, ← comp_whiskerRight,
      fromDual_pairingMapRight, id_whiskerRight, Category.comp_id]
  rw [hc]
  calc _ = 𝟙 _ ⊗≫ copairing A ▷ (Aᘁ : C) ⊗≫ (TensorCat.pairingMapRight A ε[A] ▷ (A ⊗ (Aᘁ : C)) ≫
        (Aᘁ : C) ◁ (A ◁ fromDual A ≫ pairing A)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (copairing A ▷ (Aᘁ : C) ≫ (A ⊗ A) ◁ fromDual A) ⊗≫ A ◁ pairing A ⊗≫
          TensorCat.pairingMapRight A ε[A] ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ fromDual A ⊗≫ (copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A) ⊗≫
          TensorCat.pairingMapRight A ε[A] ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (fromDual A ≫ TensorCat.pairingMapRight A ε[A]) ⊗≫ 𝟙 _ := by
        rw [copairing_whiskerRight_pairing]
        monoidal
    _ = _ := by
        rw [fromDual_pairingMapRight]
        monoidal

/-- A signed copy of the object is the object. -/
def signIso : ∀ b : Bool, signedObj (A, b) ≅ A
  | true => Iso.refl A
  | false => (dualIso A).symm

/-- The object of a row of signed copies of the object is a tensor power. -/
def rowIso : ∀ l : List Bool, Autonomous.listObj signedObj (l.map fun b => (A, b)) ≅ pow A l.length
  | [] => Iso.refl _
  | b :: l => signIso A b ⊗ᵢ rowIso l

/-- The morphism `f` between the objects of two signed rows reads as the morphism `g` between
tensor powers. -/
def Reads {v w : List (C × Bool)} {p q : ℕ} (f : Autonomous.listObj signedObj v ⟶
    Autonomous.listObj signedObj w) (g : pow A p ⟶ pow A q) : Prop :=
  ∃ (l m : List Bool) (hv : v = l.map fun b => (A, b)) (hw : w = m.map fun b => (A, b))
    (hp : l.length = p) (hq : m.length = q),
      f = (Autonomous.castIso signedObj hv).hom ≫ (rowIso A l).hom ≫ eqToHom (congrArg (pow A) hp) ≫
        g ≫ eqToHom (congrArg (pow A) hq.symm) ≫ (rowIso A m).inv ≫
          (Autonomous.castIso signedObj hw).inv

/-- Readings compose. -/
theorem Reads.comp {u v w : List (C × Bool)} {p q r : ℕ}
    {f : Autonomous.listObj signedObj u ⟶ Autonomous.listObj signedObj v}
    {f' : Autonomous.listObj signedObj v ⟶ Autonomous.listObj signedObj w}
    {g : pow A p ⟶ pow A q} {g' : pow A q ⟶ pow A r} (h : Reads A f g) (h' : Reads A f' g') :
    Reads A (f ≫ f') (g ≫ g') := by
  obtain ⟨l, m, hu, hv, hp, hq, rfl⟩ := h
  obtain ⟨m', n, hv', hw, hq', hr, rfl⟩ := h'
  obtain rfl : m = m' := by
    have e := congrArg (List.map Prod.snd) (hv.symm.trans hv')
    simpa [List.map_map, Function.comp_def] using e
  refine ⟨l, n, hu, hw, hp, hr, ?_⟩
  subst hp hq hr hu hw
  simp

end DefectTQFT.FrobeniusNetwork

end
