/-
Parts onto both sheets give weightless crossings on the image of their idempotents.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.PartCommute

/-!
# Splitting two parts

When parts onto both sheets of one bimodule slide past the vertices, the image of the product of
their idempotents carries weightless crossings, hence is an object of `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.retractBimodule`: the bimodule on a retract.

## Main results

* `FieldTheoryResults.Orbifold.PartSlide.isWeightlessCrossing`: the crossings of the image.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Retract

variable {A X Z : C} [MonObj A] (P : BimoduleStructure A A X) {incl : Z ⟶ X} {proj : X ⟶ Z}
  (hip : incl ≫ proj = 𝟙 Z) (hl : A ◁ (proj ≫ incl) ≫ P.actLeft = P.actLeft ≫ proj ≫ incl)
  (hr : (proj ≫ incl) ▷ A ≫ P.actRight = P.actRight ≫ proj ≫ incl)

include hip hl in
/-- The inclusion of a retract by bimodule maps respects the left action. -/
theorem retract_incl_left :
    A ◁ incl ≫ P.actLeft = (A ◁ incl ≫ P.actLeft ≫ proj) ≫ incl := by
  simp only [Category.assoc]
  rw [← hl, ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hip]

include hip hr in
/-- The inclusion of a retract by bimodule maps respects the right action. -/
theorem retract_incl_right :
    incl ▷ A ≫ P.actRight = (incl ▷ A ≫ P.actRight ≫ proj) ≫ incl := by
  simp only [Category.assoc]
  rw [← hr, ← comp_whiskerRight_assoc, reassoc_of% hip]

/-- A retract of a bimodule by bimodule maps is a bimodule. -/
def retractBimodule : BimoduleStructure A A Z where
  actLeft := A ◁ incl ≫ P.actLeft ≫ proj
  actRight := incl ▷ A ≫ P.actRight ≫ proj
  one_actLeft := by
    rw [← whisker_exchange_assoc, reassoc_of% P.one_actLeft, leftUnitor_naturality_assoc, hip,
      Category.comp_id]
  mul_actLeft := by
    rw [← whisker_exchange_assoc, reassoc_of% P.mul_actLeft, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc A (A ◁ incl), retract_incl_left P hip hl]
    simp
  actRight_one := by
    rw [whisker_exchange_assoc, reassoc_of% P.actRight_one, rightUnitor_naturality_assoc, hip,
      Category.comp_id]
  actRight_mul := by
    rw [whisker_exchange_assoc, reassoc_of% P.actRight_mul,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (incl ▷ A),
      retract_incl_right P hip hr]
    simp
  actLeft_actRight := by
    rw [← comp_whiskerRight_assoc, ← retract_incl_left P hip hl, comp_whiskerRight_assoc,
      reassoc_of% P.actLeft_actRight, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, retract_incl_right P hip hr]
    simp

end Retract

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Z : C} {P : BimoduleStructure D.A D.A X}

namespace PartSlide

variable {e₀ e₁ : X ⟶ X} {t₀ t₁ : X ⊗ D.T ⟶ D.T ⊗ X} {t₀' t₁' : D.T ⊗ X ⟶ X ⊗ D.T}
  (h : PartSlide D P e₀ t₀ t₀' e₁ t₁ t₁') {incl : Z ⟶ X} {proj : X ⟶ Z}
  (hip : incl ≫ proj = 𝟙 Z) (hpi : proj ≫ incl = e₀ ≫ e₁)

include h hpi in
/-- The product of the idempotents is linear on the left. -/
theorem product_left : D.A ◁ (proj ≫ incl) ≫ P.actLeft = P.actLeft ≫ proj ≫ incl := by
  rw [hpi, MonoidalCategory.whiskerLeft_comp, Category.assoc, h.snd.left,
    reassoc_of% h.fst.left]

include h hpi in
/-- The product of the idempotents is linear on the right. -/
theorem product_right : (proj ≫ incl) ▷ D.A ≫ P.actRight = P.actRight ≫ proj ≫ incl := by
  rw [hpi, comp_whiskerRight, Category.assoc, h.snd.right, reassoc_of% h.fst.right]

include h hip hpi in
/-- The inclusion absorbs both idempotents. -/
theorem incl_idem : incl ≫ e₀ = incl ∧ incl ≫ e₁ = incl := by
  have e : incl ≫ e₀ ≫ e₁ = incl := by rw [← hpi, reassoc_of% hip]
  constructor
  · conv_lhs => rw [← e]
    simp only [Category.assoc]
    rw [← h.idem_comm, reassoc_of% h.fst.idem, e]
  · conv_lhs => rw [← e]
    simp only [Category.assoc]
    rw [h.snd.idem, e]

include hip in
/-- Passing the image is passing the bimodule between inclusion and projection. -/
theorem cross_retract (ov : Bool) :
    (crossLeftwards ov D.T Z).hom =
      incl ▷ D.T ≫ (crossLeftwards ov D.T X).hom ≫ D.T ◁ proj := by
  rw [reassoc_of% crossLeftwards_natural_snd ov D.T incl, ← MonoidalCategory.whiskerLeft_comp,
    hip, MonoidalCategory.whiskerLeft_id, Category.comp_id]

include h hip hpi in
/-- Double crossings of the image are those of the bimodule. -/
theorem dblCross_retract (b : X ⊗ D.T ⟶ D.T ⊗ X) :
    dblCross (incl ▷ D.T ≫ t₀ ≫ D.T ◁ proj) (incl ▷ D.T ≫ b ≫ D.T ◁ proj) =
        incl ▷ (D.T ⊗ D.T) ≫ dblCross t₀ b ≫ (D.T ⊗ D.T) ◁ proj ∧
      dblCross (incl ▷ D.T ≫ t₁ ≫ D.T ◁ proj) (incl ▷ D.T ≫ b ≫ D.T ◁ proj) =
        incl ▷ (D.T ⊗ D.T) ≫ dblCross t₁ b ≫ (D.T ⊗ D.T) ◁ proj := by
  obtain ⟨i₀, i₁⟩ := h.incl_idem hip hpi
  have key : ∀ {e f : X ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X}, a ≫ D.T ◁ e = a →
      f ▷ D.T ≫ a = a ≫ D.T ◁ f → proj ≫ incl = f ≫ e → incl ≫ f = incl →
      dblCross (incl ▷ D.T ≫ a ≫ D.T ◁ proj) (incl ▷ D.T ≫ b ≫ D.T ◁ proj) =
        incl ▷ (D.T ⊗ D.T) ≫ dblCross a b ≫ (D.T ⊗ D.T) ◁ proj := by
    intro e f a ha hc hE hi
    calc
      _ = incl ▷ (D.T ⊗ D.T) ≫ dblCross (a ≫ D.T ◁ (proj ≫ incl)) b ≫
          (D.T ⊗ D.T) ◁ proj := by simp [dblCross]
      _ = _ := by
        rw [hE, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% hc, ha,
          ← whiskerRight_dblCross, Category.assoc, ← comp_whiskerRight_assoc, hi]
  exact ⟨key h.fst.above h.commute_crossing.2 (hpi.trans h.idem_comm) i₁,
    key h.snd.above h.commute_crossing.1 hpi i₀⟩

include h in
/-- The image of two parts that slide past the vertices has weightless crossings. -/
theorem isWeightlessCrossing
    (hfst : dblCross t₀ (β_ D.T X).inv ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross t₀ t₀)
    (hthird : dblCross t₁ t₁ ≫ D.vertex ▷ X = X ◁ D.vertex ≫ dblCross t₁ (β_ X D.T).hom) :
    D.IsWeightlessCrossing
      (retractBimodule P hip (h.product_left hpi) (h.product_right hpi))
      ![incl ▷ D.T ≫ t₀ ≫ D.T ◁ proj, incl ▷ D.T ≫ t₁ ≫ D.T ◁ proj]
      ![D.T ◁ incl ≫ t₀' ≫ proj ▷ D.T, D.T ◁ incl ≫ t₁' ≫ proj ▷ D.T] := by
  let P' := retractBimodule P hip (h.product_left hpi) (h.product_right hpi)
  obtain ⟨i₀, i₁⟩ := h.incl_idem hip hpi
  have hl : D.A ◁ incl ≫ P.actLeft = P'.actLeft ≫ incl :=
    retract_incl_left P hip (h.product_left hpi)
  have hr : incl ▷ D.A ≫ P.actRight = P'.actRight ≫ incl :=
    retract_incl_right P hip (h.product_right hpi)
  have hl' : D.A ◁ proj ≫ P'.actLeft = P.actLeft ≫ proj := by
    simp only [P', retractBimodule]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h.product_left hpi, hip,
      Category.comp_id]
  have hr' : proj ▷ D.A ≫ P'.actRight = P.actRight ≫ proj := by
    simp only [P', retractBimodule]
    rw [← comp_whiskerRight_assoc, reassoc_of% h.product_right hpi, hip, Category.comp_id]
  have below : incl ▷ D.T ≫ contraction P.actRight D.bimodule.actLeft ≫ proj ▷ D.T =
      contraction P'.actRight D.bimodule.actLeft := by
    have q := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
      (l' := D.bimodule.actLeft) hr (by simp)
    simp only [tensorHom_id] at q
    rw [reassoc_of% q, ← comp_whiskerRight, hip, id_whiskerRight, Category.comp_id]
  have above : ∀ i : Fin 2, D.T ◁ incl ≫ contraction (D.actAt i) P.actLeft ≫ D.T ◁ proj =
      contraction (D.actAt i) P'.actLeft := fun i => by
    have q := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hl
    simp only [id_tensorHom] at q
    rw [reassoc_of% q, ← MonoidalCategory.whiskerLeft_comp, hip, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have comp : ∀ {i : Fin 2} {e f : X ⟶ X} {t : X ⊗ D.T ⟶ D.T ⊗ X} {t' : D.T ⊗ X ⟶ X ⊗ D.T},
      IsPartCrossing D P i e t t' → f ▷ D.T ≫ t = t ≫ D.T ◁ f →
      D.T ◁ f ≫ t' = t' ≫ f ▷ D.T → proj ≫ incl = f ≫ e → incl ≫ e = incl → incl ≫ f = incl →
      (incl ▷ D.T ≫ t ≫ D.T ◁ proj) ≫ D.T ◁ incl ≫ t' ≫ proj ▷ D.T =
          contraction P'.actRight D.bimodule.actLeft ∧
        (D.T ◁ incl ≫ t' ≫ proj ▷ D.T) ≫ incl ▷ D.T ≫ t ≫ D.T ◁ proj =
          contraction (D.actAt i) P'.actLeft := by
    intro i e f t t' hp hc hc' hE he hf
    constructor
    · simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hE, MonoidalCategory.whiskerLeft_comp_assoc,
        ← reassoc_of% hc, reassoc_of% hp.aboveBar, reassoc_of% hp.comp_bar,
        ← comp_whiskerRight_assoc, hf, ← comp_whiskerRight_assoc, he, below]
    · simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, hE, comp_whiskerRight_assoc, ← reassoc_of% hc',
        reassoc_of% hp.below, reassoc_of% hp.bar_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, hf,
        ← MonoidalCategory.whiskerLeft_comp_assoc, he, above]
  obtain ⟨ts₀, st₀⟩ := comp h.fst h.commute_crossing.2 h.commute_crossingBar.2
    (hpi.trans h.idem_comm) i₀ i₁
  obtain ⟨ts₁, st₁⟩ := comp h.snd h.commute_crossing.1 h.commute_crossingBar.1 hpi i₁ i₀
  have push : ∀ W : D.T ⊗ D.T ⟶ D.T ⊗ D.T, (D.T ⊗ D.T) ◁ proj ≫ W ▷ Z =
      W ▷ X ≫ (D.T ⊗ D.T) ◁ proj := fun W => whisker_exchange W proj
  refine
    { crossing := Fin.forall_fin_two.2 ⟨h.fst.crossing.conj hl hr hl' hr',
        h.snd.crossing.conj hl hr hl' hr'⟩
      crossingBar := Fin.forall_fin_two.2 ⟨h.fst.crossingBar.conj hl hr hl' hr',
        h.snd.crossingBar.conj hl hr hl' hr'⟩
      comp_bar := Fin.forall_fin_two.2 ⟨ts₀, ts₁⟩
      bar_comp := Fin.forall_fin_two.2 ⟨st₀, st₁⟩
      slide_fst := ?_
      slide_snd := ?_
      slide_third := ?_ }
  · have c : (β_ D.T Z).inv = incl ▷ D.T ≫ (β_ D.T X).inv ≫ D.T ◁ proj :=
      cross_retract hip true
    simp only [Matrix.cons_val_zero, c, (h.dblCross_retract hip hpi _).1, Category.assoc, push]
    rw [reassoc_of% hfst, whisker_exchange_assoc]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (h.dblCross_retract hip hpi _).1,
      (h.dblCross_retract hip hpi _).2, Category.assoc, push]
    rw [reassoc_of% h.slide, whisker_exchange_assoc]
  · have c : (β_ Z D.T).hom = incl ▷ D.T ≫ (β_ X D.T).hom ≫ D.T ◁ proj :=
      cross_retract hip false
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, c, (h.dblCross_retract hip hpi _).2, Category.assoc, push]
    rw [reassoc_of% hthird, whisker_exchange_assoc]

end PartSlide

end FieldTheoryResults.Orbifold

end
