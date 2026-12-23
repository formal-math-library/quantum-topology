/-
The weighted crossing of the first of two objects.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Laws
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Nested
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# Weighted crossings

When two objects cross `T` one after the other the surface between them carries `ψ` below and
above the line, so the first one crosses by `ψ ≫ τ ≫ ψ`.  These weighted crossings slide past
`α` and are inverse to each other with other weights than the crossings themselves.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.weightedTau`, `weightedTauBar`: these crossings.

## Main results

* `CrossingObject.weightedTau_slide_fst`, `weightedTau_slide_snd`, `weightedTau_slide_third`.
* `CrossingObject.weightedTau_weightedTauBar`, `weightedTauBar_weightedTau`.
* `CrossingObject.pairTau_eq`, `CrossingObject.pairTauBar_eq`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- The crossing of the sheet `i` with `ψ` below and above it on the right of the object. -/
def weightedTau (i : Fin 2) : X.X ⊗ D.T ⟶ D.T ⊗ X.X :=
  actRightBy X.bimodule.actRight D.psi.hom ▷ D.T ≫ X.tau i ≫
    D.T ◁ actRightBy X.bimodule.actRight D.psi.hom

/-- The crossing back with `ψ` below and above it on the right of the object. -/
def weightedTauBar (i : Fin 2) : D.T ⊗ X.X ⟶ X.X ⊗ D.T :=
  D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ X.tauBar i ≫
    actRightBy X.bimodule.actRight D.psi.hom ▷ D.T

/-- The crossing of a pair is a weighted crossing after a crossing. -/
theorem pairTau_eq (i : Fin 2) :
    pairTau X Y i = crossPair (X.weightedTau i) (Y.tau i) := by
  rw [weightedTau, ← Category.assoc, ← crossPair_whiskerLeft_fst]
  simp only [crossPair, pairTau, Category.assoc, comp_whiskerRight]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

/-- The crossing back of a pair is a weighted crossing back before a crossing back. -/
theorem pairTauBar_eq (i : Fin 2) :
    pairTauBar X Y i = crossPairBar (X.weightedTauBar i) (Y.tauBar i) := by
  simp only [weightedTauBar, crossPairBar, pairTauBar, Category.assoc, comp_whiskerRight]
  rw [associator_inv_naturality_middle_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- Two weights on the right of an object as one. -/
theorem psi_psi : actRightBy X.bimodule.actRight D.psi.hom ≫
      actRightBy X.bimodule.actRight D.psi.hom =
    actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) :=
  actRightBy_comp X.bimodule.actRight_mul _ D.psi_mul_left

/-- The weight and its inverse cancel. -/
@[reassoc]
theorem psi_psi_inv : actRightBy X.bimodule.actRight D.psi.hom ≫
      actRightBy X.bimodule.actRight D.psi.inv = 𝟙 X.X := by
  rw [actRightBy_comp X.bimodule.actRight_mul _ D.isCentralEnd_psi_inv.mul_left, Iso.hom_inv_id,
    actRightBy_id X.bimodule.actRight_one]

/-- The inverse weight and the weight cancel. -/
@[reassoc]
theorem psi_inv_psi : actRightBy X.bimodule.actRight D.psi.inv ≫
      actRightBy X.bimodule.actRight D.psi.hom = 𝟙 X.X := by
  rw [actRightBy_comp X.bimodule.actRight_mul _ D.psi_mul_left, Iso.inv_hom_id,
    actRightBy_id X.bimodule.actRight_one]

/-- Two weights on the right of an object below a crossing are the weight of `T`. -/
theorem psi_psi_tau (i : Fin 2) :
    actRightBy X.bimodule.actRight D.psi.hom ▷ D.T ≫
        actRightBy X.bimodule.actRight D.psi.hom ▷ D.T ≫ X.tau i =
      X.X ◁ D.weightLeft ≫ X.tau i := by
  rw [← comp_whiskerRight_assoc, psi_psi, weightLeft_eq, actRightBy_tau]

/-- The slide past `α` onto the first sheet, for a crossing of two strands. -/
theorem slide_fst_dbl :
    dblCross (X.tau 0) (β_ D.T X.X).inv ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.tau 0) (X.X ◁ D.weightLeft ≫ X.tau 0) := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simp only [Category.assoc, dblCross_hom]
  simpa only [dblCross, Category.assoc] using X.slide_fst

/-- The slide past `α` onto the second sheet, for a crossing of two strands. -/
theorem slide_snd_dbl :
    dblCross (X.tau 1 ≫ D.weightAt 1 ▷ X.X) (X.tau 0) ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.tau 0) (X.X ◁ D.weightLeft ≫ X.tau 1) := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simp only [Category.assoc, dblCross_hom]
  simpa only [dblCross, Category.assoc] using X.slide_snd

/-- The slide past `α` onto the third sheet, for a crossing of two strands. -/
theorem slide_third_dbl :
    dblCross (X.tau 1 ≫ D.weightAt 1 ▷ X.X) (X.tau 1) ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.tau 1) (β_ X.X D.T).hom := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simpa [dblCross] using X.slide_third

/-- The crossing onto the second sheet with `ψ` below and `ψ⁻¹` above and the weight of the
sheet. -/
def reweightedTau : X.X ⊗ D.T ⟶ D.T ⊗ X.X :=
  actRightBy X.bimodule.actRight D.psi.hom ▷ D.T ≫ (X.tau 1 ≫ D.weightAt 1 ▷ X.X) ≫
    D.T ◁ actRightBy X.bimodule.actRight D.psi.inv

/-- The weight of the sheet above a weighted crossing moves below it. -/
theorem weightedTau_weightAt :
    X.weightedTau 1 ≫ D.weightAt 1 ▷ X.X = X.X ◁ D.weightAt 1 ≫ X.reweightedTau := by
  simp only [weightedTau, reweightedTau, Category.assoc]
  rw [whisker_exchange_assoc]
  conv_rhs => rw [weightAt_eq, reassoc_of% (X.actAtBy_tau 1 (D.psi.hom ≫ D.psi.hom)),
    ← psi_psi, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
    psi_psi_inv, Category.comp_id]
  rw [whisker_exchange, weightAt_eq]

/-- Weights around two crossings: the outer ones come out. -/
theorem dblCross_weights {a b : X.X ⊗ D.T ⟶ D.T ⊗ X.X} (f g h : X.X ⟶ X.X) :
    dblCross (f ▷ D.T ≫ a ≫ D.T ◁ g) (b ≫ D.T ◁ h) =
      f ▷ (D.T ⊗ D.T) ≫ dblCross a (g ▷ D.T ≫ b) ≫ (D.T ⊗ D.T) ◁ h := by
  rw [dblCross_whiskerLeft, whiskerRight_dblCross, Category.assoc, ← dblCross_mid,
    Category.assoc]

/-- The weighted slide onto the first sheet. -/
theorem weightedTau_slide_fst :
    dblCross (X.weightedTau 0) (β_ D.T X.X).inv ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.weightedTau 0) (X.weightedTau 0) := by
  have e : dblCross (X.weightedTau 0) (β_ D.T X.X).inv =
      actRightBy X.bimodule.actRight D.psi.hom ▷ (D.T ⊗ D.T) ≫
        dblCross (X.tau 0) (β_ D.T X.X).inv ≫
          (D.T ⊗ D.T) ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    rw [weightedTau, dblCross_whiskerLeft, ← braiding_inv_naturality_left, ← dblCross_mid,
      whiskerRight_dblCross]
  rw [e, Category.assoc, Category.assoc, whisker_exchange, reassoc_of% X.slide_fst_dbl,
    ← whisker_exchange_assoc]
  congr 1
  rw [← psi_psi_tau, dblCross_whiskerLeft, whiskerRight_dblCross]
  simp only [Category.assoc]
  rw [← dblCross_mid]
  simp [weightedTau]

/-- The weighted slide onto the second sheet. -/
theorem weightedTau_slide_snd :
    dblCross X.reweightedTau (X.weightedTau 0) ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.weightedTau 0) (X.weightedTau 1) := by
  have e : dblCross X.reweightedTau (X.weightedTau 0) =
      actRightBy X.bimodule.actRight D.psi.hom ▷ (D.T ⊗ D.T) ≫
        dblCross (X.tau 1 ≫ D.weightAt 1 ▷ X.X) (X.tau 0) ≫
          (D.T ⊗ D.T) ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    rw [reweightedTau, weightedTau, ← Category.assoc (actRightBy _ D.psi.hom ▷ D.T) (X.tau 0),
      dblCross_weights, ← comp_whiskerRight_assoc, psi_inv_psi, id_whiskerRight,
      Category.id_comp]
  rw [e, Category.assoc, Category.assoc, whisker_exchange, reassoc_of% X.slide_snd_dbl,
    ← whisker_exchange_assoc]
  congr 1
  rw [← psi_psi_tau, dblCross_whiskerLeft, whiskerRight_dblCross]
  simp only [Category.assoc]
  rw [← dblCross_mid]
  simp [weightedTau]

/-- The weighted slide onto the third sheet. -/
theorem weightedTau_slide_third :
    dblCross X.reweightedTau (X.weightedTau 1) ≫ D.alpha ▷ X.X =
      X.X ◁ D.alpha ≫ dblCross (X.weightedTau 1) (β_ X.X D.T).hom := by
  have e : dblCross X.reweightedTau (X.weightedTau 1) =
      actRightBy X.bimodule.actRight D.psi.hom ▷ (D.T ⊗ D.T) ≫
        dblCross (X.tau 1 ≫ D.weightAt 1 ▷ X.X) (X.tau 1) ≫
          (D.T ⊗ D.T) ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    rw [reweightedTau, weightedTau, ← Category.assoc (actRightBy _ D.psi.hom ▷ D.T) (X.tau 1),
      dblCross_weights, ← comp_whiskerRight_assoc, psi_inv_psi, id_whiskerRight,
      Category.id_comp]
  rw [e, Category.assoc, Category.assoc, whisker_exchange, reassoc_of% X.slide_third_dbl,
    ← whisker_exchange_assoc]
  congr 1
  rw [dblCross_whiskerLeft, ← braiding_naturality_left, ← dblCross_mid, whiskerRight_dblCross]
  simp [weightedTau]

/-- The weighted crossings undo each other from below. -/
theorem weightedTau_weightedTauBar (i : Fin 2) :
    X.weightedTau i ≫ D.weightAt i ▷ X.X ≫ X.weightedTauBar i =
      contraction X.bimodule.actRight D.bimodule.actLeft ≫ X.X ◁ D.weightAt i := by
  have hc : actRightBy X.bimodule.actRight D.psi.hom ▷ D.T ≫
      contraction X.bimodule.actRight D.bimodule.actLeft =
      contraction X.bimodule.actRight D.bimodule.actLeft ≫
        actRightBy X.bimodule.actRight D.psi.hom ▷ D.T := by
    simpa using contraction_natural (g := 𝟙 D.T) (l' := D.bimodule.actLeft)
      (whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right) (by simp)
  simp only [weightedTau, weightedTauBar, Category.assoc]
  rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc D.T, psi_psi,
    reassoc_of% (X.actRightBy_tauBar i (D.psi.hom ≫ D.psi.hom)), ← weightAt_eq,
    reassoc_of% (X.tau_tauBar i), reassoc_of% hc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight, psi_psi, whisker_exchange,
    whisker_exchange_assoc]
  rw [reassoc_of% (contraction_actRightBy X.bimodule.actRight_mul D.bimodule.mul_actLeft
    (D.isCentralEnd_psi.comp D.isCentralEnd_psi)), ← weightLeft_eq,
    ← whiskerLeft_comp_assoc, weightLeft_weightLeftInv]
  simp

/-- The weighted crossings undo each other from above. -/
theorem weightedTauBar_weightedTau (i : Fin 2) :
    X.weightedTauBar i ≫ X.X ◁ D.weightAtInv i ≫ X.weightedTau i =
      contraction (D.actAt i) X.bimodule.actLeft ≫ D.weightAtInv i ▷ X.X := by
  have hc : D.T ◁ actRightBy X.bimodule.actRight D.psi.hom ≫
      contraction (D.actAt i) X.bimodule.actLeft =
      contraction (D.actAt i) X.bimodule.actLeft ≫
        D.T ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
      (actRightBy_actLeft X.bimodule.actLeft_actRight D.psi.hom)
  have hp : actRightBy X.bimodule.actRight D.psi.hom ≫
      actRightBy X.bimodule.actRight (D.psi.inv ≫ D.psi.inv) ≫
        actRightBy X.bimodule.actRight D.psi.hom = 𝟙 X.X := by
    rw [← actRightBy_comp X.bimodule.actRight_mul _ D.isCentralEnd_psi_inv.mul_left,
      Category.assoc, psi_inv_psi, Category.comp_id, psi_psi_inv]
  simp only [weightedTau, weightedTauBar, Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, psi_psi,
    reassoc_of% (X.tauBar_actRightBy i (D.isCentralEnd_psi.comp D.isCentralEnd_psi)),
    ← weightLeft_eq, weightAtInv_eq, reassoc_of% (X.actAtBy_tau i (D.psi.inv ≫ D.psi.inv)),
    reassoc_of% (X.tauBar_tau i), reassoc_of% hc, ← whiskerLeft_comp D.T]
  conv_lhs => rw [whisker_exchange_assoc, ← whiskerLeft_comp D.T, hp]
  simp [weightAtInv_eq]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
