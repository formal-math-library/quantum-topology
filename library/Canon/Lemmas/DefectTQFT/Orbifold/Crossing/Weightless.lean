/-
Objects of `C_A` from weightless crossings.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Renormalised
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Strands

/-!
# Weightless crossings of a bimodule

Crossings with a weight on each middle region are inverse to each other without weights and
slide past the weighted vertex without weights.  Conversely such maps give crossings that satisfy
the laws of an object of `C_A`; the laws with the line reversed are derived separately.

* `DefectTQFT.SpecialOrbifoldDatum.IsWeightlessCrossing`: the weightless laws.
* `IsWeightlessCrossing.tau`, `tauBar`: the crossings.
* `IsWeightlessCrossing.toObject`: the object, given the two laws with the line reversed.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- Inverse linear crossings of a bimodule with the three slides past the weighted vertex. -/
structure IsWeightlessCrossing {X : C} (P : BimoduleStructure D.A D.A X)
    (σ : Fin 2 → (X ⊗ D.T ⟶ D.T ⊗ X)) (σ' : Fin 2 → (D.T ⊗ X ⟶ X ⊗ D.T)) : Prop where
  /-- The crossings are linear. -/
  crossing (i : Fin 2) : D.IsCrossing P i (σ i)
  /-- The crossings back are linear. -/
  crossingBar (i : Fin 2) : D.IsCrossingBar P i (σ' i)
  /-- Crossing and crossing back is the contraction below. -/
  comp_bar (i : Fin 2) : σ i ≫ σ' i = contraction P.actRight D.bimodule.actLeft
  /-- Crossing back and crossing is the contraction above. -/
  bar_comp (i : Fin 2) : σ' i ≫ σ i = contraction (D.actAt i) P.actLeft
  /-- The slide onto the first sheet. -/
  slide_fst : dblCross (σ 0) (β_ D.T X).inv ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross (σ 0) (σ 0)
  /-- The slide between the two sheets. -/
  slide_snd : dblCross (σ 1) (σ 0) ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross (σ 0) (σ 1)
  /-- The slide onto the second sheet. -/
  slide_third :
    dblCross (σ 1) (σ 1) ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross (σ 1) (β_ X D.T).hom

namespace IsWeightlessCrossing

variable {D} {X : C} {P : BimoduleStructure D.A D.A X} {σ : Fin 2 → (X ⊗ D.T ⟶ D.T ⊗ X)}
  {σ' : Fin 2 → (D.T ⊗ X ⟶ X ⊗ D.T)}

/-- The crossing of a weightless one. -/
def tau (_ : D.IsWeightlessCrossing P σ σ') (i : Fin 2) : X ⊗ D.T ⟶ D.T ⊗ X :=
  X ◁ D.leftWeight.inv ≫ σ i ≫ (D.sheetWeight i).inv ▷ X

/-- The crossing back of a weightless one. -/
def tauBar (_ : D.IsWeightlessCrossing P σ σ') (i : Fin 2) : D.T ⊗ X ⟶ X ⊗ D.T :=
  (D.sheetWeight i).inv ▷ X ≫ σ' i ≫ X ◁ D.leftWeight.inv

variable (h : D.IsWeightlessCrossing P σ σ')

/-- The crossings with their weights are the weightless ones. -/
theorem weighted_tau (i : Fin 2) : D.weighted i (h.tau i) = σ i := by
  simp [tau, SpecialOrbifoldDatum.weighted]

/-- The crossing is linear. -/
theorem isCrossing_tau (i : Fin 2) : D.IsCrossing P i (h.tau i) :=
  (h.crossing i).weight D.isLineMap_leftWeight.inv (D.isLineMap_sheetWeight i).inv

/-- The crossing back is linear. -/
theorem isCrossingBar_tauBar (i : Fin 2) : D.IsCrossingBar P i (h.tauBar i) :=
  (h.crossingBar i).weight D.isLineMap_leftWeight.inv (D.isLineMap_sheetWeight i).inv

/-- The crossing back undoes the crossing. -/
theorem tau_tauBar (i : Fin 2) : h.tau i ≫ D.weightAt i ▷ X ≫ h.tauBar i =
    contraction P.actRight D.bimodule.actLeft ≫ X ◁ D.weightLeftInv := by
  have e : (D.sheetWeight i).inv ≫ D.weightAt i ≫ (D.sheetWeight i).inv = 𝟙 D.T := by
    change (D.sheetWeight i).inv ≫ ((D.sheetWeight i).hom ≫ (D.sheetWeight i).hom) ≫ _ = _
    simp
  simp only [tau, tauBar, Category.assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e, id_whiskerRight,
    Category.id_comp, reassoc_of% h.comp_bar i,
    reassoc_of% whiskerLeft_comp_contraction D
      (IsLineMap.inv D D.isLineMap_leftWeight).left,
    ← MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The crossing undoes the crossing back. -/
theorem tauBar_tau (i : Fin 2) : h.tauBar i ≫ X ◁ D.weightLeft ≫ h.tau i =
    contraction (D.actAt i) P.actLeft ≫ D.weightAtInv i ▷ X := by
  have e : D.leftWeight.inv ≫ D.weightLeft ≫ D.leftWeight.inv = 𝟙 D.T := by
    change D.leftWeight.inv ≫ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ _ = _
    simp
  simp only [tau, tauBar, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, e, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    reassoc_of% h.bar_comp i,
    reassoc_of% whiskerRight_comp_contraction D
      ((IsLineMap.inv D (D.isLineMap_sheetWeight i)).sheet i),
    ← comp_whiskerRight]
  rfl

/-- The object of `C_A` of weightless crossings that obey the laws with the line reversed. -/
def toObject
    (h₁ : ∀ i : Fin 2,
      let p := actRightBy P.actRight D.psi.hom
      let q := actLeftBy P.actLeft D.psi.inv
      D.bendCrossing (h.tau i) ≫ (p ≫ p) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (h.tauBar i) =
        contraction (dualActLeft D.bimodule.actLeft) P.actLeft ≫ (D.Tᘁ : C) ◁ (q ≫ q))
    (h₂ : ∀ i : Fin 2,
      let p := actLeftBy P.actLeft D.psi.hom
      let q := actRightBy P.actRight D.psi.inv
      D.bendCrossingBar (h.tauBar i) ≫ (D.Tᘁ : C) ◁ (p ≫ p) ≫ D.bendCrossing (h.tau i) =
        contraction P.actRight (dualActRight θ (D.actAt i)) ≫ (q ≫ q) ▷ (D.Tᘁ : C)) :
    D.CrossingObject where
  X := X
  bimodule := P
  tau := h.tau
  tauBar := h.tauBar
  contraction_tau i := (h.isCrossing_tau i).below_comp
  tau_contraction i := (h.isCrossing_tau i).comp_above
  contraction_tauBar i := (h.isCrossingBar_tauBar i).above_comp
  tauBar_contraction i := (h.isCrossingBar_tauBar i).comp_below
  tau_left i := (h.isCrossing_tau i).left
  tau_right i := (h.isCrossing_tau i).right
  tau_right_other i := (h.isCrossing_tau i).rightOther
  tauBar_left i := (h.isCrossingBar_tauBar i).left
  tauBar_right i := (h.isCrossingBar_tauBar i).right
  tauBar_right_other i := (h.isCrossingBar_tauBar i).rightOther
  slide_fst := (h.isCrossing_tau 0).slide_fst_iff.1 (by
    rw [h.weighted_tau, ← cancel_mono (α_ D.T D.T X).inv]
    simpa [dblCross] using h.slide_fst)
  slide_snd := ((h.isCrossing_tau 0).slide_snd_iff (h.isCrossing_tau 1)).1 (by
    rw [h.weighted_tau, h.weighted_tau, ← cancel_mono (α_ D.T D.T X).inv]
    simpa [dblCross] using h.slide_snd)
  slide_third := (h.isCrossing_tau 1).slide_third_iff.1 (by
    rw [h.weighted_tau, ← cancel_mono (α_ D.T D.T X).inv]
    simpa [dblCross] using h.slide_third)
  tau_tauBar := h.tau_tauBar
  tauBar_tau := h.tauBar_tau
  bend_tau_tauBar := h₁
  bend_tauBar_tau := h₂

end IsWeightlessCrossing

end DefectTQFT.SpecialOrbifoldDatum

end
