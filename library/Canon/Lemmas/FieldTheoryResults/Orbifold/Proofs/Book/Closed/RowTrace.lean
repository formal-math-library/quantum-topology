/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.EarTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.CornerClose
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.WeightsClose

/-!
# The trace of a closed row

An operator on a row at rest that absorbs its opening and closing and closes to a morphism of the
product of the pipes, the excursions at the corners and the weights at the ends has as trace
`φ⁻⁸` times the weighted trace of that morphism.

## Main results

* `FieldTheoryResults.Orbifold.ribbonTrace_rowEnds`: the trace between two dual lines and two lines.
* `FieldTheoryResults.Orbifold.ribbonTrace_of_rowClose`: the trace of an operator on the row.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The lines at the right end of a row, bracketed from the left. -/
def endsIso (N : C) : (N ⊗ D.T) ⊗ D.T ≅ N ⊗ (D.T ⊗ (D.T ⊗ 𝟙_ C)) :=
  α_ N D.T D.T ≪≫ whiskerLeftIso N (whiskerLeftIso D.T (ρ_ D.T).symm)

/-- The contractions at the right end, bracketed from the left. -/
theorem endsIso_right (N : C) (r : N ⊗ D.A ⟶ N) :
    (endsIso D N).hom ≫ contraction r (actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)) =
        contraction r D.bimodule.actLeft ▷ D.T ≫ (endsIso D N).hom ∧
      (endsIso D N).hom ≫ N ◁ contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (𝟙_ C)) =
        contraction (actSecondRight (D.actAt 0) N) D.bimodule.actLeft ≫ (endsIso D N).hom := by
  constructor
  · simp only [endsIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, contraction_actFirstLeft]
    monoidal
  · simp only [endsIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, contraction_actFirstLeft,
      contraction_actSecondRight]
    monoidal

/-- The actions on the lines at the right end, bracketed from the left. -/
theorem endsIso_left (N : C) (l : D.A ⊗ N ⟶ N) :
    D.A ◁ (endsIso D N).hom ≫ actFirstLeft l (D.T ⊗ (D.T ⊗ 𝟙_ C)) =
      actFirstLeft (actFirstLeft l D.T) D.T ≫ (endsIso D N).hom := by
  simp only [endsIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, actFirstLeft]
  monoidal

/-- **The trace between the two dual lines and the two lines at the ends**: `φ⁻⁸` and the weights
of the regions beside the object. -/
theorem ribbonTrace_rowEnds (P : D.CrossingObject) (g : P ⟶ P) :
    TensorCat.ribbonTrace θ ((D.Tᘁ : C) ◁ ((D.Tᘁ : C) ◁ endRight D P ≫ endLeft D P) ≫
        (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D P ≫ outerLeft D P ≫ endsWeight D g.1) =
      ((D.phi ^ (-8 : ℤ) : kˣ) : k) • TensorCat.ribbonTrace θ (g.1 ≫ P.weightSq) := by
  let T' : C := (D.Tᘁ : C)
  let R : C := D.T ⊗ (D.T ⊗ 𝟙_ C)
  let a₁ := D.weightAt 1
  let a₀ : T' ⟶ T' := (D.weightAt 0)ᘁ
  let c := cornerWeights D
  let c' : T' ⟶ T' := cᘁ
  let pre : P.X ⊗ R ⟶ P.X ⊗ R := P.X ◁ a₁ ▷ (D.T ⊗ 𝟙_ C)
  let back : P.X ⊗ R ⟶ P.X ⊗ R := P.X ◁ D.T ◁ c ▷ 𝟙_ C
  let eR := endRight D P
  let eL := endLeft D P
  let oR := outerRight D P
  let oL := outerLeft D P
  obtain ⟨hl₁, hr₁⟩ := weightAt_linear D 1
  obtain ⟨hl₀, hr₀⟩ := weightAt_linear D 0
  have hc : D.A ◁ c ≫ D.bimodule.actLeft = D.bimodule.actLeft ≫ c := by
    simp only [c, MonoidalCategory.whiskerLeft_comp, Category.assoc, hl₀, reassoc_of% hl₁]
  let lR := actFirstLeft D.bimodule.actLeft (D.T ⊗ 𝟙_ C)
  have hgR : ∀ x : P ⟶ P, x.1 ▷ R ≫ eR = eR ≫ x.1 ▷ R := fun x =>
    whiskerRight_comp_contraction D x.2.2.1
  have hpR : pre ≫ eR = eR ≫ pre :=
    whiskerLeft_comp_contraction D (l := lR) (actFirstLeft_natural_fst hl₁ _)
  have hbR : back ≫ eR = eR ≫ back :=
    whiskerLeft_comp_contraction D (l := lR) (actFirstLeft_natural_snd _ _)
  have hgO : ∀ x : P.X ⟶ P.X, x ▷ R ≫ oR = oR ≫ x ▷ R := fun x => (whisker_exchange x _).symm
  have hlin : ∀ x : P.X ⊗ R ⟶ P.X ⊗ R,
      D.A ◁ x ≫ actFirstLeft P.bimodule.actLeft R = actFirstLeft P.bimodule.actLeft R ≫ x →
      T' ◁ x ≫ eL = eL ≫ T' ◁ x := fun x hx => whiskerLeft_comp_contraction D hx
  have hLf : ∀ x : P ⟶ P, T' ◁ x.1 ▷ R ≫ eL = eL ≫ T' ◁ x.1 ▷ R := fun x =>
    hlin _ (actFirstLeft_natural_fst x.2.1 R)
  have hLs : ∀ y : R ⟶ R, T' ◁ P.X ◁ y ≫ eL = eL ≫ T' ◁ P.X ◁ y := fun y =>
    hlin _ (actFirstLeft_natural_snd _ y)
  have hLa : a₀ ▷ (P.X ⊗ R) ≫ eL = eL ≫ a₀ ▷ (P.X ⊗ R) :=
    whiskerRight_comp_contraction D (dualActLeft_mate hl₀)
  have hO₂ : ∀ x : P.X ⊗ R ⟶ P.X ⊗ R, T' ◁ T' ◁ x ≫ oL = oL ≫ T' ◁ T' ◁ x := fun x =>
    whiskerLeft_comp_contraction D (actFirstLeft_natural_snd _ x)
  have hO₁ : T' ◁ a₀ ▷ (P.X ⊗ R) ≫ oL = oL ≫ T' ◁ a₀ ▷ (P.X ⊗ R) :=
    whiskerLeft_comp_contraction D
      (actFirstLeft_natural_fst (dualActRight_mate D.isRibbon (hr₀ 1)) _)
  have hO₀ : c' ▷ (T' ⊗ (P.X ⊗ R)) ≫ oL = oL ≫ c' ▷ (T' ⊗ (P.X ⊗ R)) :=
    whiskerRight_comp_contraction D (dualActLeft_mate hc)
  -- the order in which the ears are read off
  let inner : P.X ⊗ R ⟶ P.X ⊗ R := g.1 ▷ R ≫ pre ≫ eR ≫ back ≫ oR
  have hfg : T' ◁ inner ≫ a₀ ▷ (P.X ⊗ R) ≫ eL =
      T' ◁ eR ≫ eL ≫ T' ◁ (oR ≫ g.1 ▷ R ≫ pre ≫ back) ≫ a₀ ▷ (P.X ⊗ R) := by
    have hoR : oR = P.X ◁ contraction (D.actAt 0) (actFirstLeft D.bimodule.actLeft (𝟙_ C)) := rfl
    have hpo : pre ≫ back ≫ oR = oR ≫ pre ≫ back := by
      simp only [pre, back, hoR, ← MonoidalCategory.whiskerLeft_comp]
      rw [whiskerLeft_comp_contraction D
        (actFirstLeft_natural_fst hc (𝟙_ C)), ← Category.assoc (a₁ ▷ _),
        whiskerRight_comp_contraction D (hr₁ 0), Category.assoc]
    have e : inner = eR ≫ oR ≫ g.1 ▷ R ≫ pre ≫ back := by
      simp only [inner]
      rw [reassoc_of% hpR, hpo, reassoc_of% hgR g, reassoc_of% hgO g.1]
    rw [e, hLa, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine congrArg (T' ◁ eR ≫ ·) ?_
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have ho : T' ◁ oR ≫ eL = eL ≫ T' ◁ oR := hLs _
    rw [reassoc_of% hLs (D.T ◁ c ▷ 𝟙_ C), reassoc_of% hLs (a₁ ▷ (D.T ⊗ 𝟙_ C)),
      reassoc_of% hLf g, reassoc_of% ho]
  have order : T' ◁ (T' ◁ eR ≫ eL) ≫ T' ◁ T' ◁ oR ≫ oL ≫ endsWeight D g.1 =
      T' ◁ (T' ◁ inner ≫ a₀ ▷ (P.X ⊗ R) ≫ eL) ≫ c' ▷ (T' ⊗ (P.X ⊗ R)) ≫ oL := by
    have hw : endsWeight D g.1 = T' ◁ T' ◁ (g.1 ▷ R ≫ pre ≫ back) ≫
        T' ◁ a₀ ▷ (P.X ⊗ R) ≫ c' ▷ (T' ⊗ (P.X ⊗ R)) := by
      have gen : ∀ {A B X Y Z : C} (u : A ⟶ A) (v : B ⟶ B) (x : X ⟶ X) (y : Y ⟶ Y) (z : Z ⟶ Z),
          u ⊗ₘ v ⊗ₘ x ⊗ₘ y ⊗ₘ z = A ◁ B ◁ (x ▷ (Y ⊗ Z) ≫ X ◁ y ▷ Z ≫ X ◁ Y ◁ z) ≫
            A ◁ v ▷ _ ≫ u ▷ _ := fun {A B X Y Z} u v x y z => by
        rw [MonoidalCategory.tensorHom_def' u, MonoidalCategory.tensorHom_def' v,
          MonoidalCategory.tensorHom_def x, MonoidalCategory.tensorHom_def y]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      simp only [endsWeight, tensorHom_id]
      exact gen _ _ _ _ _
    rw [hfg, hw, ← reassoc_of% hO₂, ← reassoc_of% hO₁, ← hO₀]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg (TensorCat.ribbonTrace θ) order).trans ?_
  -- bracketed from the left
  let κ := endsIso D P.X
  let inner' : (P.X ⊗ D.T) ⊗ D.T ⟶ (P.X ⊗ D.T) ⊗ D.T :=
    (g.1 ▷ D.T ≫ P.X ◁ a₁ ≫ contraction P.bimodule.actRight D.bimodule.actLeft) ▷ D.T ≫
      (P.X ⊗ D.T) ◁ c ≫ contraction (actSecondRight (D.actAt 0) P.X) D.bimodule.actLeft
  let l₂ := actFirstLeft (actFirstLeft P.bimodule.actLeft D.T) D.T
  let M' := T' ◁ (T' ◁ inner' ≫ a₀ ▷ _ ≫ contraction (dualActLeft D.bimodule.actLeft) l₂) ≫
    c' ▷ _ ≫ contraction (dualActLeft D.bimodule.actLeft)
      (actFirstLeft (dualActRight θ (D.actAt 1)) _)
  have k₁ : κ.hom ≫ eR = contraction P.bimodule.actRight D.bimodule.actLeft ▷ D.T ≫ κ.hom :=
    (endsIso_right D P.X P.bimodule.actRight).1
  have k₂ : κ.hom ≫ oR =
      contraction (actSecondRight (D.actAt 0) P.X) D.bimodule.actLeft ≫ κ.hom :=
    (endsIso_right D P.X P.bimodule.actRight).2
  have kin : κ.hom ≫ inner = inner' ≫ κ.hom := by
    have e₁ : κ.hom ≫ g.1 ▷ R = (g.1 ▷ D.T) ▷ D.T ≫ κ.hom := by
      simp only [κ, endsIso, Iso.trans_hom, whiskerLeftIso_hom, R, Category.assoc]
      rw [whisker_exchange, associator_naturality_left_assoc]
    have e₂ : κ.hom ≫ pre = (P.X ◁ a₁) ▷ D.T ≫ κ.hom := by
      simp only [κ, endsIso, Iso.trans_hom, whiskerLeftIso_hom, pre, Category.assoc]
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
    have e₃ : κ.hom ≫ back = (P.X ⊗ D.T) ◁ c ≫ κ.hom := by
      simp only [κ, endsIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, back]
      monoidal
    simp only [inner, inner', comp_whiskerRight, Category.assoc]
    rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% k₁, reassoc_of% e₃, k₂]
  have conj : (T' ◁ T' ◁ κ.hom) ≫ (T' ◁ (T' ◁ inner ≫ a₀ ▷ _ ≫ eL) ≫ c' ▷ _ ≫ oL) =
      M' ≫ T' ◁ T' ◁ κ.hom := by
    have nat : ∀ {N N' : C} {l : D.A ⊗ N ⟶ N} {l' : D.A ⊗ N' ⟶ N'} {x : N ⟶ N'},
        D.A ◁ x ≫ l' = l ≫ x →
        (D.Tᘁ : C) ◁ x ≫ contraction (dualActLeft D.bimodule.actLeft) l' =
          contraction (dualActLeft D.bimodule.actLeft) l ≫ (D.Tᘁ : C) ◁ x := fun hx => by
      have h := contraction_natural (f := 𝟙 (D.Tᘁ : C)) (r := dualActLeft D.bimodule.actLeft)
        (r' := dualActLeft D.bimodule.actLeft)
        (by rw [id_whiskerRight, Category.id_comp, Category.comp_id]) hx
      simpa only [id_tensorHom] using h
    have h₁ := nat (endsIso_left D P.X P.bimodule.actLeft)
    have h₂ := nat (actFirstLeft_natural_snd (dualActRight θ (D.actAt 1)) κ.hom)
    have sq : ∀ {U U' V : C} {i : U ⟶ U'} {a : U' ⟶ U'} {a' : U ⟶ U} {b : U' ⟶ V} {b' : U ⟶ U}
        {i' : U ⟶ V}, i ≫ a = a' ≫ i → i ≫ b = b' ≫ i' → i ≫ a ≫ b = (a' ≫ b') ≫ i' :=
      fun ha hb => by rw [reassoc_of% ha, hb, Category.assoc]
    have wl : ∀ {U V W : C} {i : U ⟶ V} {a : V ⟶ V} {b : U ⟶ U}, i ≫ a = b ≫ i →
        W ◁ i ≫ W ◁ a = W ◁ b ≫ W ◁ i := fun h => by
      rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
    exact sq (wl (sq (wl kin) (sq (whisker_exchange a₀ κ.hom) h₁)))
      (sq (whisker_exchange c' (T' ◁ κ.hom)) h₂)
  let K := whiskerLeftIso T' (whiskerLeftIso T' κ)
  have htr : ∀ {U V : C} (i : U ≅ V) (a : V ⟶ V) (b : U ⟶ U), i.hom ≫ a = b ≫ i.hom →
      TensorCat.ribbonTrace θ a = TensorCat.ribbonTrace θ b := fun i a b h => by
    rw [← i.inv_hom_id_assoc a, h, TensorCat.ribbonTrace_comm]
    simp
  rw [htr K _ M' conj]
  refine (ribbonTrace_ears D P.bimodule.actLeft P.bimodule.actRight g.1 0 1).trans ?_
  have hphi : ((D.phi ^ (-2 : ℤ) : kˣ) : k) ^ 4 = ((D.phi ^ (-8 : ℤ) : kˣ) : k) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    norm_num
  rw [hphi, CrossingObject.weightSq]
  congr 2
  rw [actLeftBy_naturality (actRightBy_actLeft P.bimodule.actLeft_actRight _)]

/-- A morphism of the object behind the weights at the ends. -/
theorem endsWeight_comp {X : C} (x y : X ⟶ X) :
    endsWeight D x ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ y ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) =
      endsWeight D (x ≫ y) := by
  simp only [endsWeight, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id]

/-- A morphism of the object passes the excursions at the corners. -/
theorem comp_corners (P : D.CrossingObject) (y x : P ⟶ P) :
    (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫
        (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D P ≫ outerLeft D P ≫ endsWeight D x.1 =
      (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D P ≫ outerLeft D P ≫ endsWeight D (y ≫ x).1 := by
  have h₁ : (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫ outerLeft D P =
      outerLeft D P ≫ (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) :=
    whiskerLeft_comp_contraction D (actFirstLeft_natural_snd _ _)
  have h₂ : y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫ outerRight D P =
      outerRight D P ≫ y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) := (whisker_exchange y.1 _).symm
  have h₃ : (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ y.1 ▷ (D.T ⊗ (D.T ⊗ 𝟙_ C)) ≫ endsWeight D x.1 =
      endsWeight D (y ≫ x).1 := by
    simp only [endsWeight, CrossingObject.comp_fst, ← id_tensorHom, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, h₂,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% h₁, h₃]

variable [IsIdempotentComplete C] {n : ℕ} (sl : Fin n → C)

/-- **The trace of an operator on the row** that absorbs its opening and closing. -/
theorem ribbonTrace_of_rowClose
    {B E : listObj signedObj (rowWord D.T sl) ⟶ listObj signedObj (rowWord D.T sl)}
    (g : (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)) ⟶
      slotsObj fun s => pipeObject D ((sl s)ᘁ : C))
    (hB : rowClose D sl ≫ rowOpen D sl ≫ B = B)
    (h : (B ≫ E) ≫ rowClose D sl = rowClose D sl ≫
      (D.Tᘁ : C) ◁ (D.Tᘁ : C) ◁ outerRight D _ ≫ outerLeft D _ ≫ endsWeight D g.1) :
    TensorCat.ribbonTrace θ (B ≫ E) =
      ((D.phi ^ (-8 : ℤ) : kˣ) : k) •
        TensorCat.ribbonTrace θ (g.1 ≫
          (slotsObj fun s => pipeObject D ((sl s)ᘁ : C)).weightSq) := by
  have e : TensorCat.ribbonTrace θ (B ≫ E) =
      TensorCat.ribbonTrace θ (rowOpen D sl ≫ (B ≫ E) ≫ rowClose D sl) := by
    conv_lhs => rw [← hB]
    rw [Category.assoc, Category.assoc, TensorCat.ribbonTrace_comm]
    simp only [Category.assoc]
  rw [e, h, ← Category.assoc, rowOpen_close]
  exact ribbonTrace_rowEnds D _ g

end FieldTheoryResults.Orbifold

end
