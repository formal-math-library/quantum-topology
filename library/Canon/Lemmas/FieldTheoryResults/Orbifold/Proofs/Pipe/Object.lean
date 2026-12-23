/-
Objects of `C_A` from weightless crossings alone.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.ReversedInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Conjugate
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Retract

/-!
# Weightless crossings give objects

Weightless crossings slide past both weighted vertices where a braiding stands for the crossing
of the strand that stays on its sheet.  So the laws with the line reversed hold for them and
they give an object of `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.weightlessObject`: the object of weightless crossings.

## Main results

* `FieldTheoryResults.Orbifold.slide_vertexAt`, `FieldTheoryResults.Orbifold.slideBar_vertexAt`: the slides.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {X : C} {P : BimoduleStructure D.A D.A X} {i : Fin 2} {t : X ⊗ D.T ⟶ D.T ⊗ X}
  {t' : D.T ⊗ X ⟶ X ⊗ D.T}

/-- Squares of two commuting automorphisms lose one square between two copies of a factor. -/
theorem conj_sq_sq {C : Type*} [Category C] {X : C} {l l' r r' : X ⟶ X} (ll' : l ≫ l' = 𝟙 X)
    (l'l : l' ≫ l = 𝟙 X) (rr' : r ≫ r' = 𝟙 X) (r'r : r' ≫ r = 𝟙 X) (rl : r ≫ l = l ≫ r) :
    l ≫ (l' ≫ l' ≫ r ≫ r) ≫ l = r ≫ r ∧ r' ≫ (l' ≫ l' ≫ r ≫ r) ≫ r' = l' ≫ l' := by
  have p : r' ≫ l = l ≫ r' := by
    calc r' ≫ l = r' ≫ (l ≫ r) ≫ r' := by simp [rr']
      _ = _ := by rw [← rl]; simp [reassoc_of% r'r]
  have q : r' ≫ l' = l' ≫ r' := by
    calc r' ≫ l' = l' ≫ (l ≫ r') ≫ l' := by simp [reassoc_of% l'l]
      _ = _ := by rw [← p]; simp [ll']
  constructor
  · simp only [Category.assoc]
    rw [reassoc_of% ll', rl, reassoc_of% rl, reassoc_of% l'l]
  · simp only [Category.assoc]
    rw [reassoc_of% q, reassoc_of% q, reassoc_of% r'r, rr', Category.comp_id]

/-- The contraction of the sheet of a double crossing is absorbed from below. -/
theorem contraction_dblCross_self (h : D.IsCrossing P i t) :
    X ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ dblCross t t = dblCross t t := by
  simp only [dblCross]
  rw [reassoc_of% below_crossing_pass D h, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h.below_comp]

/-- The contraction of the sheet of a double crossing is absorbed from above. -/
theorem dblCross_self_contraction (h : D.IsCrossing P i t) :
    dblCross t t ≫ contraction (D.actAt i) D.bimodule.actLeft ▷ X = dblCross t t := by
  have e := above_crossing_pass D h
  rw [← cancel_mono (α_ D.T D.T X).inv] at e
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at e
  simp only [dblCross, Category.assoc]
  rw [← e, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h.comp_above]

/-- The contraction of the other sheet passes a crossing beside a braiding. -/
theorem contraction_dblCross_rev (h : D.IsCrossing P i t) :
    X ◁ contraction (D.actAt i.rev) D.bimodule.actLeft ≫
        dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom =
      dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫
        contraction (D.actAt i.rev) D.bimodule.actLeft ▷ X := by
  simp only [dblCross]
  rw [reassoc_of% crossing_contraction_rev h, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
  simp

/-- The slide past one vertex gives that past the other. -/
theorem slideBar_of_slide (h : D.IsCrossing P i t)
    (hS : dblCross t t ≫ vertexAt D i ▷ X =
      X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom) :
    dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
      X ◁ vertexAt D i.rev ≫ dblCross t t := by
  have hc : vertexAt D i.rev ≫ vertexAt D i =
      contraction (D.actAt i.rev) D.bimodule.actLeft := by
    simpa using vertexAt_comp D i.rev
  conv_lhs => rw [← contraction_vertexAt D i.rev, comp_whiskerRight,
    ← reassoc_of% contraction_dblCross_rev h, ← hc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← reassoc_of% hS, ← comp_whiskerRight, vertexAt_comp,
    dblCross_self_contraction h]

/-- The slide past the other vertex gives that past the first. -/
theorem slide_of_slideBar (h : D.IsCrossing P i t)
    (hS' : dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
      X ◁ vertexAt D i.rev ≫ dblCross t t) :
    dblCross t t ≫ vertexAt D i ▷ X =
      X ◁ vertexAt D i ≫ dblCross t (crossLeftwards (decide (i = 0)) D.T X).hom := by
  have hc : vertexAt D i.rev ≫ vertexAt D i =
      contraction (D.actAt i.rev) D.bimodule.actLeft := by
    simpa using vertexAt_comp D i.rev
  have hv : vertexAt D i ≫ contraction (D.actAt i.rev) D.bimodule.actLeft = vertexAt D i := by
    simpa using vertexAt_contraction D i.rev
  symm
  conv_lhs => rw [← hv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    contraction_dblCross_rev h, ← hc, comp_whiskerRight, reassoc_of% hS',
    ← MonoidalCategory.whiskerLeft_comp_assoc, vertexAt_comp,
    reassoc_of% contraction_dblCross_self h]

section Weightless

variable {σ : Fin 2 → (X ⊗ D.T ⟶ D.T ⊗ X)} {σ' : Fin 2 → (D.T ⊗ X ⟶ X ⊗ D.T)}
  (h : D.IsWeightlessCrossing P σ σ')

include h

/-- A weightless crossing slides past the vertex of its sheet. -/
theorem slide_vertexAt (i : Fin 2) : dblCross (σ i) (σ i) ≫ vertexAt D i ▷ X =
    X ◁ vertexAt D i ≫ dblCross (σ i) (crossLeftwards (decide (i = 0)) D.T X).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · refine slide_of_slideBar (h.crossing 0) ?_
    simpa [crossLeftwards, vertexAt] using h.slide_fst
  · simpa [crossLeftwards, vertexAt] using h.slide_third

/-- A weightless crossing slides past the other vertex. -/
theorem slideBar_vertexAt (i : Fin 2) :
    dblCross (σ i) (crossLeftwards (decide (i = 0)) D.T X).hom ≫ vertexAt D i.rev ▷ X =
      X ◁ vertexAt D i.rev ≫ dblCross (σ i) (σ i) :=
  slideBar_of_slide (h.crossing i) (slide_vertexAt h i)

/-- The bend of a weightless crossing, through that of the crossing. -/
theorem bendCrossing_weightless (i : Fin 2) :
    D.bendCrossing (σ i) = (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.hom ≫
      D.bendCrossing (h.tau i) ≫ actLeftBy P.actLeft D.psi.hom ▷ (D.Tᘁ : C) := by
  rw [← D.bendCrossing_conj, crossing_actLeftBy (h.isCrossing_tau i) D.isCentralEnd_psi,
    reassoc_of% (h.isCrossing_tau i).actRightBy_comp_self D.psi.hom]
  exact congrArg _ (h.weighted_tau i).symm

/-- The bend of a weightless crossing back, through that of the crossing back. -/
theorem bendCrossingBar_weightless (i : Fin 2) :
    D.bendCrossingBar (σ' i) = actLeftBy P.actLeft D.psi.hom ▷ (D.Tᘁ : C) ≫
      D.bendCrossingBar (h.tauBar i) ≫ (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.hom := by
  have hb := h.isCrossingBar_tauBar i
  have e₁ : D.T ◁ actLeftBy P.actLeft D.psi.hom ≫ h.tauBar i =
      (D.sheetWeight i).hom ▷ X ≫ h.tauBar i := by
    rw [← hb.above_comp]
    exact (((contraction_isBalanced (D.actAt_mul i) P.mul_actLeft).comp _).actRightBy_eq _).symm
  have e₂ : h.tauBar i ≫ actRightBy P.actRight D.psi.hom ▷ D.T =
      h.tauBar i ≫ X ◁ D.leftWeight.hom := by
    rw [← hb.comp_below, Category.assoc, Category.assoc,
      contraction_actRightBy P.actRight_mul D.bimodule.mul_actLeft D.isCentralEnd_psi]
    rfl
  rw [← D.bendCrossingBar_conj, reassoc_of% e₁, e₂]
  simp [IsWeightlessCrossing.tauBar]

omit h in
/-- The elements of `ψ` on the two sides of a bimodule, with their relations. -/
theorem psi_sides (P : BimoduleStructure D.A D.A X) :
    (actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.inv = 𝟙 X) ∧
      (actLeftBy P.actLeft D.psi.inv ≫ actLeftBy P.actLeft D.psi.hom = 𝟙 X) ∧
      (actRightBy P.actRight D.psi.hom ≫ actRightBy P.actRight D.psi.inv = 𝟙 X) ∧
      (actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.hom = 𝟙 X) ∧
      ∀ f g : D.A ⟶ D.A, actRightBy P.actRight f ≫ actLeftBy P.actLeft g =
        actLeftBy P.actLeft g ≫ actRightBy P.actRight f := by
  refine ⟨?_, ?_, ?_, ?_, fun f g =>
    (actLeftBy_naturality (actRightBy_actLeft P.actLeft_actRight f) g).symm⟩
  all_goals
    simp only [actLeftBy_comp P.mul_actLeft _ D.psi_mul_right,
      actLeftBy_comp P.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right,
      actRightBy_comp P.actRight_mul _ D.psi_mul_left,
      actRightBy_comp P.actRight_mul _ D.isCentralEnd_psi_inv.mul_left, Iso.inv_hom_id,
      Iso.hom_inv_id, actLeftBy_id P.one_actLeft, actRightBy_id P.actRight_one]

/-- The first law with the line reversed. -/
theorem bend_tau_tauBar_of_slides (i : Fin 2) :
    D.bendCrossing (h.tau i) ≫ (actRightBy P.actRight D.psi.hom ≫
        actRightBy P.actRight D.psi.hom) ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (h.tauBar i) =
      contraction (dualActLeft D.bimodule.actLeft) P.actLeft ≫
        (D.Tᘁ : C) ◁ (actLeftBy P.actLeft D.psi.inv ≫ actLeftBy P.actLeft D.psi.inv) := by
  have e := bend_bendBar (h.crossing i) (h.crossingBar i) (h.comp_bar i) (h.bar_comp i)
    (slide_vertexAt h i) (slideBar_vertexAt h i)
  obtain ⟨ll', l'l, rr', r'r, rl⟩ := psi_sides P
  obtain ⟨hm, hn⟩ := conj_sq_sq ll' l'l rr' r'r (rl _ _)
  simp only [← actRightBy_comp P.actRight_mul _ D.psi_mul_left,
    ← actLeftBy_comp P.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right, Category.assoc,
    bendCrossing_weightless h i, bendCrossingBar_weightless h i] at e
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hm] at e
  have hc : (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.inv ≫
      contraction (dualActLeft D.bimodule.actLeft) P.actLeft =
      contraction (dualActLeft D.bimodule.actLeft) P.actLeft ≫
        (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.inv := by
    simpa using contraction_natural (f := 𝟙 (D.Tᘁ : C)) (r := dualActLeft D.bimodule.actLeft)
      (r' := dualActLeft D.bimodule.actLeft) (by simp)
      (actRightBy_actLeft P.actLeft_actRight D.psi.inv)
  have e' := congrArg (fun z => (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.inv ≫ z ≫
    (D.Tᘁ : C) ◁ actRightBy P.actRight D.psi.inv) e
  simp only [Category.assoc] at e'
  rwa [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, r'r, rr',
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id, reassoc_of% hc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hn] at e'

/-- The second law with the line reversed. -/
theorem bend_tauBar_tau_of_slides (i : Fin 2) :
    D.bendCrossingBar (h.tauBar i) ≫ (D.Tᘁ : C) ◁ (actLeftBy P.actLeft D.psi.hom ≫
        actLeftBy P.actLeft D.psi.hom) ≫ D.bendCrossing (h.tau i) =
      contraction P.actRight (dualActRight θ (D.actAt i)) ≫
        (actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv) ▷ (D.Tᘁ : C) := by
  have e := bendBar_bend (h.crossing i) (h.crossingBar i) (h.comp_bar i) (h.bar_comp i)
    (slide_vertexAt h i) (slideBar_vertexAt h i)
  obtain ⟨ll', l'l, rr', r'r, rl⟩ := psi_sides P
  obtain ⟨hm, hn⟩ := conj_sq_sq rr' r'r ll' l'l (rl _ _).symm
  have hz : actLeftBy P.actLeft (D.psi.hom ≫ D.psi.hom) ≫
      actRightBy P.actRight (D.psi.inv ≫ D.psi.inv) =
      actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv ≫
        actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.hom := by
    rw [← rl, ← actRightBy_comp P.actRight_mul _ D.isCentralEnd_psi_inv.mul_left,
      ← actLeftBy_comp P.mul_actLeft _ D.psi_mul_right, Category.assoc]
  simp only [hz, bendCrossing_weightless h i, bendCrossingBar_weightless h i, Category.assoc] at e
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc, hm] at e
  have hc : actLeftBy P.actLeft D.psi.inv ▷ (D.Tᘁ : C) ≫
      contraction P.actRight (dualActRight θ (D.actAt i)) =
      contraction P.actRight (dualActRight θ (D.actAt i)) ≫
        actLeftBy P.actLeft D.psi.inv ▷ (D.Tᘁ : C) := by
    simpa using contraction_natural (g := 𝟙 (D.Tᘁ : C)) (l := dualActRight θ (D.actAt i))
      (l' := dualActRight θ (D.actAt i))
      (actLeftBy_actRight P.actLeft_actRight D.psi.inv) (by simp)
  have e' := congrArg (fun z => actLeftBy P.actLeft D.psi.inv ▷ (D.Tᘁ : C) ≫ z ≫
    actLeftBy P.actLeft D.psi.inv ▷ (D.Tᘁ : C)) e
  simp only [Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight_assoc] at e'
  simp only [ll', l'l, id_whiskerRight, Category.id_comp, Category.comp_id] at e'
  refine e'.trans ?_
  have hy : (actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv ≫
        actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.hom) ▷ (D.Tᘁ : C) ≫
      contraction P.actRight (dualActRight θ (D.actAt i)) =
      contraction P.actRight (dualActRight θ (D.actAt i)) ≫
        (actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv ≫
          actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.hom) ▷ (D.Tᘁ : C) := by
    have q : ∀ {f : D.A ⟶ D.A}, IsCentralEnd f → actRightBy P.actRight f ▷ D.A ≫ P.actRight =
        P.actRight ≫ actRightBy P.actRight f := fun hf =>
      whiskerRight_actRightBy P.actRight_mul hf.mul_left hf.mul_right
    have hf : (actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv ≫
          actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.hom) ▷ D.A ≫ P.actRight =
        P.actRight ≫ actRightBy P.actRight D.psi.inv ≫ actRightBy P.actRight D.psi.inv ≫
          actLeftBy P.actLeft D.psi.hom ≫ actLeftBy P.actLeft D.psi.hom := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [actLeftBy_actRight P.actLeft_actRight,
        reassoc_of% actLeftBy_actRight P.actLeft_actRight D.psi.hom,
        reassoc_of% q D.isCentralEnd_psi_inv, reassoc_of% q D.isCentralEnd_psi_inv]
    simpa using contraction_natural (g := 𝟙 (D.Tᘁ : C))
      (l := dualActRight θ (D.actAt i)) (l' := dualActRight θ (D.actAt i)) hf (by simp)
  rw [MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% hy, reassoc_of% hc,
    ← comp_whiskerRight, ← comp_whiskerRight, hn]

end Weightless

/-- The object of `C_A` of weightless crossings of a bimodule. -/
def weightlessObject {σ : Fin 2 → (X ⊗ D.T ⟶ D.T ⊗ X)} {σ' : Fin 2 → (D.T ⊗ X ⟶ X ⊗ D.T)}
    (h : D.IsWeightlessCrossing P σ σ') : D.CrossingObject :=
  h.toObject (bend_tau_tauBar_of_slides h) (bend_tauBar_tau_of_slides h)

end FieldTheoryResults.Orbifold

end
