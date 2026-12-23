/-
Crossings with their weights, which obey the weightless laws.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Linear

/-!
# Weightless crossings

The crossing of an object of `C_A` with one weight `ψ` on each of its two middle regions slides
past the weighted vertex without weights and is inverse to the same version of the crossing
back, up to the contraction.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.sigma`, `sigmaBar`: these crossings.
* `sigma_sigmaBar`, `sigmaBar_sigma`: they are inverse.
* `sigma_slide_fst`, `sigma_slide_snd`, `sigma_slide_third`: the slides.
* `DefectTQFT.SpecialOrbifoldDatum.IsCrossing.slide_fst_iff` and its two partners: for any linear
  crossings the weightless slides are the slides with weights.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

section Crossing

variable {X : C} {P : BimoduleStructure D.A D.A X} {i : Fin 2}

/-- The sheet crossed onto carries an element to the right action. -/
theorem IsCrossing.whiskerLeft_actRightBy {t : X ⊗ D.T ⟶ D.T ⊗ X} (h : D.IsCrossing P i t)
    (g : D.A ⟶ D.A) :
    X ◁ actRightBy (D.actAt i) g ≫ t = t ≫ D.T ◁ actRightBy P.actRight g := by
  have e := actRightBy_naturality h.right.symm g
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at e

/-- An element of the other sheet stays on the line. -/
theorem IsCrossing.whiskerLeft_actRightBy_rev {t : X ⊗ D.T ⟶ D.T ⊗ X} (h : D.IsCrossing P i t)
    (g : D.A ⟶ D.A) :
    X ◁ actRightBy (D.actAt i.rev) g ≫ t = t ≫ actRightBy (D.actAt i.rev) g ▷ X := by
  have e := actRightBy_naturality h.rightOther.symm g
  rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at e

/-- An element below a crossing moves between the object and the line. -/
theorem IsCrossing.actRightBy_comp_self {t : X ⊗ D.T ⟶ D.T ⊗ X} (h : D.IsCrossing P i t)
    (g : D.A ⟶ D.A) :
    actRightBy P.actRight g ▷ D.T ≫ t = X ◁ actLeftBy D.bimodule.actLeft g ≫ t := by
  refine actRightBy_whiskerRight_comp ?_ g
  rw [← h.below_comp,
    reassoc_of% contraction_balanced P.actRight_mul D.bimodule.mul_actLeft]

/-- A crossing onto the sheet `i` with a weight on each of its middle regions. -/
def weighted (D : SpecialOrbifoldDatum k θ) {X : C} (i : Fin 2) (t : X ⊗ D.T ⟶ D.T ⊗ X) :
    X ⊗ D.T ⟶ D.T ⊗ X :=
  X ◁ D.leftWeight.hom ≫ t ≫ (D.sheetWeight i).hom ▷ X

/-- The weightless slide of a crossing onto the first sheet is the slide with weights. -/
theorem IsCrossing.slide_fst_iff {t₀ : X ⊗ D.T ⟶ D.T ⊗ X} (h₀ : D.IsCrossing P 0 t₀) :
    ((α_ X D.T D.T).inv ≫ D.weighted 0 t₀ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ (β_ D.T X).inv ≫ (α_ D.T D.T X).inv ≫ D.vertex ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.vertex ≫ (α_ X D.T D.T).inv ≫ D.weighted 0 t₀ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ D.weighted 0 t₀) ↔
    (α_ X D.T D.T).inv ≫ t₀ ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ (β_ D.T X).inv ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ (t₀ ⊗ₘ D.weightLeft) ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ t₀ := by
  let p := D.leftWeight.hom
  let u := (D.sheetWeight 1).hom
  let s := (D.sheetWeight 0).hom
  let r := actRightBy P.actRight D.psi.hom
  have hu : X ◁ u ≫ t₀ = t₀ ≫ u ▷ X := h₀.whiskerLeft_actRightBy_rev _
  have hs : X ◁ s ≫ t₀ = t₀ ≫ D.T ◁ r := h₀.whiskerLeft_actRightBy _
  have hb : r ▷ D.T ≫ t₀ = X ◁ p ≫ t₀ := h₀.actRightBy_comp_self _
  let fr : X ⊗ (D.T ⊗ D.T) ≅ X ⊗ (D.T ⊗ D.T) := whiskerLeftIso X
    (whiskerRightIso (D.leftWeight ≪≫ D.sheetWeight 1) D.T)
  let bk : D.T ⊗ (D.T ⊗ X) ≅ D.T ⊗ (D.T ⊗ X) :=
    whiskerLeftIso D.T (whiskerRightIso (D.sheetWeight 0) X) ≪≫
      whiskerRightIso (D.sheetWeight 0) (D.T ⊗ X)
  refine Iff.trans ?_ ((cancel_epi fr.hom).trans (cancel_mono bk.hom))
  refine iff_of_eq (congrArg₂ Eq ?_ (Eq.symm ?_))
  · calc
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₀ ▷ D.T) ⊗≫
          (s ▷ (X ⊗ D.T) ≫ D.T ◁ (β_ D.T X).inv) ⊗≫ (u ▷ D.T ≫ D.alpha) ▷ X ⊗≫
            s ▷ (D.T ⊗ X) := by
        simp only [weighted, vertex, p, u, s]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₀ ▷ D.T) ⊗≫
          (D.T ◁ (β_ D.T X).inv ≫ s ▷ (D.T ⊗ X)) ⊗≫ (u ▷ D.T ≫ D.alpha) ▷ X ⊗≫
            s ▷ (D.T ⊗ X) := by rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₀ ▷ D.T) ⊗≫ D.T ◁ (β_ D.T X).inv ⊗≫
          ((s ≫ u) ▷ D.T ≫ D.alpha) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₀ ▷ D.T) ⊗≫
          (D.T ◁ (β_ D.T X).inv ≫ u ▷ (D.T ⊗ X)) ⊗≫
            (s ▷ D.T ≫ D.alpha) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [show s ≫ u = u ≫ s from actRightBy_naturality (D.actAt_sheetWeight 1 0) _]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ ((t₀ ≫ u ▷ X) ▷ D.T) ⊗≫
          D.T ◁ (β_ D.T X).inv ⊗≫ D.alpha ▷ X ⊗≫ (D.T ◁ s ≫ s ▷ D.T) ▷ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, D.alpha_sheetWeight_first]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (p ≫ u)) ▷ D.T ⊗≫ ((α_ X D.T D.T).inv ≫ t₀ ▷ D.T ≫
          (α_ D.T X D.T).hom ≫ D.T ◁ (β_ D.T X).inv ≫ (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫
            (α_ D.T D.T X).hom) ⊗≫ (D.T ◁ s ≫ s ▷ D.T) ▷ X ⊗≫ 𝟙 _ := by
        rw [← hu]
        monoidal
      _ = _ := by simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ (X ◁ ((p ≫ u) ▷ D.T ≫ D.alpha)) ⊗≫ t₀ ▷ D.T ⊗≫
          D.T ◁ X ◁ (p ≫ p) ⊗≫ D.T ◁ t₀ ⊗≫ D.T ◁ (s ▷ X) ⊗≫
            s ▷ (D.T ⊗ X) := by
        simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, MonoidalCategory.tensorHom_def, weightLeft, p,
          SpecialOrbifoldDatum.leftWeight]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ ((u ≫ p) ▷ D.T ≫ D.alpha)) ⊗≫ t₀ ▷ D.T ⊗≫
          D.T ◁ (X ◁ p ≫ (X ◁ p ≫ t₀) ≫ s ▷ X) ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [show p ≫ u = u ≫ p from D.leftWeight_sheetWeight 1]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (u ▷ D.T ≫ (p ▷ D.T ≫ D.alpha))) ⊗≫ t₀ ▷ D.T ⊗≫
          D.T ◁ (r ▷ D.T ≫ X ◁ p ≫ t₀ ≫ s ▷ X) ⊗≫
            s ▷ (D.T ⊗ X) := by
        rw [← hb, Category.assoc, whisker_exchange_assoc]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (u ▷ D.T ≫ D.alpha ≫ p ▷ D.T)) ⊗≫
          (t₀ ≫ D.T ◁ r) ▷ D.T ⊗≫
          (D.T ◁ (X ◁ p ≫ t₀ ≫ s ▷ X) ≫ s ▷ (D.T ⊗ X)) ⊗≫ 𝟙 _ := by
        rw [D.alpha_leftWeight]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (u ▷ D.T ≫ D.alpha ≫ (p ≫ s) ▷ D.T)) ⊗≫ t₀ ▷ D.T ⊗≫
          (s ▷ (X ⊗ D.T) ≫ D.T ◁ (X ◁ p ≫ t₀ ≫ s ▷ X)) ⊗≫ 𝟙 _ := by
        rw [← hs, whisker_exchange]
        monoidal
      _ = _ := by
        rw [show p ≫ s = s ≫ p from D.leftWeight_sheetWeight 0]
        simp only [weighted, vertex, p, u, s]
        monoidal

/-- The weightless slide from the second sheet onto the first is the slide with weights. -/
theorem IsCrossing.slide_snd_iff {t₀ t₁ : X ⊗ D.T ⟶ D.T ⊗ X} (h₀ : D.IsCrossing P 0 t₀)
    (h₁ : D.IsCrossing P 1 t₁) :
    ((α_ X D.T D.T).inv ≫ D.weighted 1 t₁ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ D.weighted 0 t₀ ≫ (α_ D.T D.T X).inv ≫ D.vertex ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.vertex ≫ (α_ X D.T D.T).inv ≫ D.weighted 0 t₀ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ D.weighted 1 t₁) ↔
    (α_ X D.T D.T).inv ≫ (t₁ ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ t₀ ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ (t₀ ⊗ₘ D.weightLeft) ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ t₁ := by
  let p := D.leftWeight.hom
  let u := (D.sheetWeight 1).hom
  let s := (D.sheetWeight 0).hom
  let r := actRightBy P.actRight D.psi.hom
  have hs : X ◁ s ≫ t₀ = t₀ ≫ D.T ◁ r := h₀.whiskerLeft_actRightBy _
  have hb : r ▷ D.T ≫ t₁ = X ◁ p ≫ t₁ := h₁.actRightBy_comp_self _
  have ha : u ▷ D.T ≫ D.alpha = D.T ◁ p ≫ D.alpha := D.sheetWeight_comp 1 D.contraction_alpha
  have h2 : D.T ◁ s ≫ D.alpha = D.alpha ≫ D.T ◁ u := D.alpha_sheetWeight_second
  let fr : X ⊗ (D.T ⊗ D.T) ≅ X ⊗ (D.T ⊗ D.T) := whiskerLeftIso X
    (whiskerRightIso D.leftWeight D.T ≪≫ whiskerLeftIso D.T D.leftWeight)
  let bk : D.T ⊗ (D.T ⊗ X) ≅ D.T ⊗ (D.T ⊗ X) :=
    whiskerLeftIso D.T (whiskerRightIso (D.sheetWeight 1) X) ≪≫
      whiskerRightIso (D.sheetWeight 0) (D.T ⊗ X)
  refine Iff.trans ?_ ((cancel_epi fr.hom).trans (cancel_mono bk.hom))
  refine iff_of_eq (congrArg₂ Eq ?_ (Eq.symm ?_))
  · calc
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          D.T ◁ (X ◁ p ≫ t₀) ⊗≫ ((D.T ◁ s ≫ u ▷ D.T) ≫ D.alpha) ▷ X ⊗≫
            s ▷ (D.T ⊗ X) := by
        simp only [weighted, vertex, p, u, s]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          D.T ◁ (X ◁ p) ⊗≫ (D.T ◁ t₀ ≫ u ▷ (D.T ⊗ X)) ⊗≫
            (D.T ◁ s ≫ D.alpha) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          (D.T ◁ (X ◁ p) ≫ u ▷ (X ⊗ D.T)) ⊗≫ D.T ◁ t₀ ⊗≫
            (D.alpha ≫ D.T ◁ u) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange, h2]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (((t₁ ≫ u ▷ X) ≫ u ▷ X) ▷ D.T ≫
          (D.T ⊗ X) ◁ p) ⊗≫ D.T ◁ t₀ ⊗≫
            (D.alpha ≫ D.T ◁ u) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (p ▷ D.T ≫ D.T ◁ p) ⊗≫ ((α_ X D.T D.T).inv ≫
          (t₁ ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ t₀ ≫
            (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom) ⊗≫
          (D.T ◁ u ≫ s ▷ D.T) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [weightAt, u, SpecialOrbifoldDatum.sheetWeight]
        monoidal
      _ = _ := by
        simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ X ◁ (D.T ◁ p ≫ p ▷ D.T ≫ D.alpha) ⊗≫ t₀ ▷ D.T ⊗≫
          D.T ◁ (X ◁ p ≫ X ◁ p ≫ t₁) ⊗≫ (s ▷ D.T ≫ D.T ◁ u) ▷ X ⊗≫ 𝟙 _ := by
        simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          MonoidalCategory.tensorHom_def, weightLeft]
        rw [← whisker_exchange p p, whisker_exchange s (u ▷ X)]
        simp only [p, SpecialOrbifoldDatum.leftWeight]
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (u ▷ D.T ≫ D.alpha ≫ p ▷ D.T) ⊗≫ t₀ ▷ D.T ⊗≫
          D.T ◁ (r ▷ D.T ≫ X ◁ p ≫ t₁) ⊗≫ (s ▷ (D.T ⊗ X)) ⊗≫
            D.T ◁ (u ▷ X) := by
        rw [← whisker_exchange_assoc r p, hb, D.alpha_leftWeight,
          ← reassoc_of% ha]
        monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (u ▷ D.T ≫ D.alpha ≫ p ▷ D.T)) ⊗≫
          (t₀ ≫ D.T ◁ r) ▷ D.T ⊗≫
          (D.T ◁ (X ◁ p ≫ t₁) ≫ s ▷ (D.T ⊗ X)) ⊗≫ D.T ◁ (u ▷ X) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ (u ▷ D.T ≫ D.alpha ≫ (p ≫ s) ▷ D.T)) ⊗≫ t₀ ▷ D.T ⊗≫
          (s ▷ (X ⊗ D.T) ≫ D.T ◁ (X ◁ p ≫ t₁)) ⊗≫ D.T ◁ (u ▷ X) := by
        rw [← hs, whisker_exchange]
        monoidal
      _ = _ := by
        rw [show p ≫ s = s ≫ p from D.leftWeight_sheetWeight 0]
        simp only [weighted, vertex, p, u, s]
        monoidal

/-- The weightless slide onto the second sheet, passing under the line beside it, is the slide
with weights. -/
theorem IsCrossing.slide_third_iff {t₁ : X ⊗ D.T ⟶ D.T ⊗ X} (h₁ : D.IsCrossing P 1 t₁) :
    ((α_ X D.T D.T).inv ≫ D.weighted 1 t₁ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ D.weighted 1 t₁ ≫ (α_ D.T D.T X).inv ≫ D.vertex ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.vertex ≫ (α_ X D.T D.T).inv ≫ D.weighted 1 t₁ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ (β_ X D.T).hom) ↔
    (α_ X D.T D.T).inv ≫ (t₁ ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ t₁ ≫
        (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom =
      X ◁ D.alpha ≫ (α_ X D.T D.T).inv ≫ t₁ ▷ D.T ≫ (α_ D.T X D.T).hom ≫
        D.T ◁ (β_ X D.T).hom := by
  let p := D.leftWeight.hom
  let u := (D.sheetWeight 1).hom
  let s := (D.sheetWeight 0).hom
  have hs : X ◁ s ≫ t₁ = t₁ ≫ s ▷ X := h₁.whiskerLeft_actRightBy_rev _
  have ha : u ▷ D.T ≫ D.alpha = D.T ◁ p ≫ D.alpha := D.sheetWeight_comp 1 D.contraction_alpha
  have h3 : D.T ◁ u ≫ D.alpha = D.alpha ≫ u ▷ D.T := D.alpha_sheetWeight_third
  let fr : X ⊗ (D.T ⊗ D.T) ≅ X ⊗ (D.T ⊗ D.T) := whiskerLeftIso X
    (whiskerRightIso D.leftWeight D.T ≪≫ whiskerLeftIso D.T D.leftWeight)
  let bk : D.T ⊗ (D.T ⊗ X) ≅ D.T ⊗ (D.T ⊗ X) :=
    whiskerRightIso (D.sheetWeight 1 ≪≫ D.sheetWeight 0) (D.T ⊗ X)
  refine Iff.trans ?_ ((cancel_epi fr.hom).trans (cancel_mono bk.hom))
  refine iff_of_eq (congrArg₂ Eq ?_ (Eq.symm ?_))
  · calc
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          D.T ◁ (X ◁ p ≫ t₁) ⊗≫ ((D.T ◁ u ≫ u ▷ D.T) ≫ D.alpha) ▷ X ⊗≫
            s ▷ (D.T ⊗ X) := by
        simp only [weighted, vertex, p, u, s]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          D.T ◁ (X ◁ p) ⊗≫ (D.T ◁ t₁ ≫ u ▷ (D.T ⊗ X)) ⊗≫
            (D.T ◁ u ≫ D.alpha) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          (D.T ◁ (X ◁ p) ≫ u ▷ (X ⊗ D.T)) ⊗≫ D.T ◁ t₁ ⊗≫
            (D.alpha ≫ u ▷ D.T) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange, h3]; monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ p) ▷ D.T ⊗≫ (((t₁ ≫ u ▷ X) ≫ u ▷ X) ▷ D.T ≫
          (D.T ⊗ X) ◁ p) ⊗≫ D.T ◁ t₁ ⊗≫
            (D.alpha ≫ u ▷ D.T) ▷ X ⊗≫ s ▷ (D.T ⊗ X) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (p ▷ D.T ≫ D.T ◁ p) ⊗≫ ((α_ X D.T D.T).inv ≫
          (t₁ ≫ D.weightAt 1 ▷ X) ▷ D.T ≫ (α_ D.T X D.T).hom ≫ D.T ◁ t₁ ≫
            (α_ D.T D.T X).inv ≫ D.alpha ▷ X ≫ (α_ D.T D.T X).hom) ⊗≫
          (u ≫ s) ▷ (D.T ⊗ X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [weightAt, u, SpecialOrbifoldDatum.sheetWeight]
        monoidal
      _ = _ := by
        simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]; monoidal
  · calc
      _ = 𝟙 _ ⊗≫ X ◁ (D.T ◁ p ≫ p ▷ D.T ≫ D.alpha) ⊗≫ t₁ ▷ D.T ⊗≫
          (D.T ◁ (β_ X D.T).hom ≫ (u ≫ s) ▷ (D.T ⊗ X)) ⊗≫ 𝟙 _ := by
        simp only [fr, bk, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        rw [← whisker_exchange p p]
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (u ▷ D.T ≫ D.alpha ≫ p ▷ D.T) ⊗≫ (t₁ ≫ (s ≫ u) ▷ X) ▷ D.T ⊗≫
          D.T ◁ (β_ X D.T).hom := by
        rw [whisker_exchange, D.alpha_leftWeight, ← reassoc_of% ha,
          show u ≫ s = s ≫ u from actRightBy_naturality (D.actAt_sheetWeight 0 1) _]
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (u ▷ D.T ≫ D.alpha ≫ (p ≫ s) ▷ D.T) ⊗≫ (t₁ ≫ u ▷ X) ▷ D.T ⊗≫
          D.T ◁ (β_ X D.T).hom := by
        rw [comp_whiskerRight (g := u), ← reassoc_of% hs]
        monoidal
      _ = _ := by
        rw [show p ≫ s = s ≫ p from D.leftWeight_sheetWeight 0]
        simp only [weighted, vertex, p, u, s]
        monoidal

end Crossing

namespace CrossingObject

variable (X : D.CrossingObject)

/-- The weight on the region left of an object. -/
def leftWeight : X.X ≅ X.X where
  hom := actLeftBy X.bimodule.actLeft D.psi.hom
  inv := actLeftBy X.bimodule.actLeft D.psi.inv
  hom_inv_id := by
    rw [actLeftBy_comp X.bimodule.mul_actLeft _ psi_inv_mul_right, Iso.hom_inv_id,
      actLeftBy_id X.bimodule.one_actLeft]
  inv_hom_id := by
    rw [actLeftBy_comp X.bimodule.mul_actLeft _ D.psi_mul_right, Iso.inv_hom_id,
      actLeftBy_id X.bimodule.one_actLeft]

/-- The weight on the region right of an object. -/
def rightWeight : X.X ≅ X.X where
  hom := actRightBy X.bimodule.actRight D.psi.hom
  inv := actRightBy X.bimodule.actRight D.psi.inv
  hom_inv_id := by
    rw [actRightBy_comp X.bimodule.actRight_mul _ psi_inv_mul_left, Iso.hom_inv_id,
      actRightBy_id X.bimodule.actRight_one]
  inv_hom_id := by
    rw [actRightBy_comp X.bimodule.actRight_mul _ D.psi_mul_left, Iso.inv_hom_id,
      actRightBy_id X.bimodule.actRight_one]

/-- The contraction below a crossing. -/
abbrev below : X.X ⊗ D.T ⟶ X.X ⊗ D.T :=
  contraction X.bimodule.actRight D.bimodule.actLeft

/-- The contraction above a crossing onto the sheet `i`. -/
abbrev above (i : Fin 2) : D.T ⊗ X.X ⟶ D.T ⊗ X.X :=
  contraction (D.actAt i) X.bimodule.actLeft

/-- The contraction below a crossing is balanced. -/
theorem below_balanced : X.bimodule.actRight ▷ D.T ≫ X.below =
    (α_ _ _ _).hom ≫ X.X ◁ D.bimodule.actLeft ≫ X.below :=
  contraction_balanced X.bimodule.actRight_mul D.bimodule.mul_actLeft

/-- The contraction below a crossing is idempotent. -/
theorem below_below : X.below ≫ X.below = X.below :=
  contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul X.below_balanced

/-- The contraction above a crossing is idempotent. -/
theorem above_above (i : Fin 2) : X.above i ≫ X.above i = X.above i :=
  contraction_comp D.comul_mul (D.actAt_one i) (D.actAt_mul i)
    (D.contraction_actAt_balanced i X.bimodule.mul_actLeft)

/-- A weight below a crossing moves between the object and the line. -/
theorem rightWeight_comp {Z : C} {h : X.X ⊗ D.T ⟶ Z} (hh : X.below ≫ h = h) :
    X.rightWeight.hom ▷ D.T ≫ h = X.X ◁ D.leftWeight.hom ≫ h := by
  refine actRightBy_whiskerRight_comp ?_ _
  rw [← hh, reassoc_of% X.below_balanced]

/-- A weight above a crossing moves between the line and the object. -/
theorem sheetWeight_whiskerRight_comp (i : Fin 2) {Z : C} {h : D.T ⊗ X.X ⟶ Z}
    (hh : X.above i ≫ h = h) :
    (D.sheetWeight i).hom ▷ X.X ≫ h = D.T ◁ X.leftWeight.hom ≫ h := by
  refine actRightBy_whiskerRight_comp ?_ _
  rw [← hh, reassoc_of% D.contraction_actAt_balanced i X.bimodule.mul_actLeft]

/-- The crossing onto the sheet `i` with a weight on each of its middle regions. -/
def sigma (i : Fin 2) : X.X ⊗ D.T ⟶ D.T ⊗ X.X :=
  D.weighted i (X.tau i)

/-- The crossing back from the sheet `i` with a weight on each of its middle regions. -/
def sigmaBar (i : Fin 2) : D.T ⊗ X.X ⟶ X.X ⊗ D.T :=
  (D.sheetWeight i).hom ▷ X.X ≫ X.tauBar i ≫ X.X ◁ D.leftWeight.hom

/-- The weighted crossing absorbs the contraction below. -/
@[reassoc]
theorem below_sigma (i : Fin 2) : X.below ≫ X.sigma i = X.sigma i := by
  rw [sigma, weighted, ← reassoc_of% whiskerLeft_comp_contraction D D.actLeft_leftWeight,
    reassoc_of% X.contraction_tau i]

/-- The weighted crossing absorbs the contraction above. -/
@[reassoc]
theorem sigma_above (i : Fin 2) : X.sigma i ≫ X.above i = X.sigma i := by
  simp only [sigma, weighted, Category.assoc]
  rw [whiskerRight_comp_contraction D (D.actAt_sheetWeight i i),
    reassoc_of% X.tau_contraction i]

/-- The weighted crossing back absorbs the contraction above. -/
@[reassoc]
theorem above_sigmaBar (i : Fin 2) : X.above i ≫ X.sigmaBar i = X.sigmaBar i := by
  rw [sigmaBar, ← reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight i i),
    reassoc_of% X.contraction_tauBar i]

/-- The weighted crossing back absorbs the contraction below. -/
@[reassoc]
theorem sigmaBar_below (i : Fin 2) : X.sigmaBar i ≫ X.below = X.sigmaBar i := by
  simp only [sigmaBar, Category.assoc]
  rw [whiskerLeft_comp_contraction D D.actLeft_leftWeight, reassoc_of% X.tauBar_contraction i]

/-- The weighted crossings are inverse on the contraction below. -/
theorem sigma_sigmaBar (i : Fin 2) : X.sigma i ≫ X.sigmaBar i = X.below := by
  have e : X.tau i ≫ ((D.sheetWeight i).hom ≫ (D.sheetWeight i).hom) ▷ X.X ≫ X.tauBar i =
      X.below ≫ X.X ◁ (D.leftWeight.inv ≫ D.leftWeight.inv) := X.tau_tauBar i
  simp only [sigma, weighted, sigmaBar, Category.assoc]
  rw [← comp_whiskerRight_assoc, reassoc_of% e,
    reassoc_of% whiskerLeft_comp_contraction D D.actLeft_leftWeight]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  simp

/-- The weighted crossings are inverse on the contraction above. -/
theorem sigmaBar_sigma (i : Fin 2) : X.sigmaBar i ≫ X.sigma i = X.above i := by
  have e : X.tauBar i ≫ X.X ◁ (D.leftWeight.hom ≫ D.leftWeight.hom) ≫ X.tau i =
      X.above i ≫ ((D.sheetWeight i).inv ≫ (D.sheetWeight i).inv) ▷ X.X := X.tauBar_tau i
  simp only [sigma, weighted, sigmaBar, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% e,
    reassoc_of% whiskerRight_comp_contraction D (D.actAt_sheetWeight i i)]
  simp only [← comp_whiskerRight]
  simp

/-- A morphism of `C_A` commutes with the weighted crossings. -/
theorem sigma_naturality {X Y : D.CrossingObject} (f : X ⟶ Y) (i : Fin 2) :
    f.1 ▷ D.T ≫ Y.sigma i = X.sigma i ≫ D.T ◁ f.1 := by
  simp only [sigma, weighted, Category.assoc]
  rw [← whisker_exchange_assoc, reassoc_of% f.2.2.2 i, ← whisker_exchange]

/-- The weighted crossing is linear. -/
theorem isCrossing_sigma (i : Fin 2) : D.IsCrossing X.bimodule i (X.sigma i) :=
  (X.isCrossing_tau i).weight D.isLineMap_leftWeight (D.isLineMap_sheetWeight i)

/-- The weighted crossing back is linear. -/
theorem isCrossingBar_sigmaBar (i : Fin 2) : D.IsCrossingBar X.bimodule i (X.sigmaBar i) :=
  (X.isCrossingBar_tauBar i).weight D.isLineMap_leftWeight (D.isLineMap_sheetWeight i)

/-- The weighted crossing onto the first sheet slides past the vertex, passing over the line
beside it. -/
theorem sigma_slide_fst :
    (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ (β_ D.T X.X).inv ≫
        (α_ D.T D.T X.X).inv ≫ D.vertex ▷ X.X ≫ (α_ D.T D.T X.X).hom =
      X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
        D.T ◁ X.sigma 0 :=
  (X.isCrossing_tau 0).slide_fst_iff.2 X.slide_fst

/-- The weighted crossing slides past the vertex from the second sheet onto the first. -/
theorem sigma_slide_snd :
    (α_ X.X D.T D.T).inv ≫ X.sigma 1 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma 0 ≫
        (α_ D.T D.T X.X).inv ≫ D.vertex ▷ X.X ≫ (α_ D.T D.T X.X).hom =
      X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 0 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
        D.T ◁ X.sigma 1 :=
  ((X.isCrossing_tau 0).slide_snd_iff (X.isCrossing_tau 1)).2 X.slide_snd

/-- The weighted crossing onto the second sheet slides past the vertex, passing under the line
beside it. -/
theorem sigma_slide_third :
    (α_ X.X D.T D.T).inv ≫ X.sigma 1 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫ D.T ◁ X.sigma 1 ≫
        (α_ D.T D.T X.X).inv ≫ D.vertex ▷ X.X ≫ (α_ D.T D.T X.X).hom =
      X.X ◁ D.vertex ≫ (α_ X.X D.T D.T).inv ≫ X.sigma 1 ▷ D.T ≫ (α_ D.T X.X D.T).hom ≫
        D.T ◁ (β_ X.X D.T).hom :=
  (X.isCrossing_tau 1).slide_third_iff.2 X.slide_third

end CrossingObject

end DefectTQFT.SpecialOrbifoldDatum
