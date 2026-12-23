/-
The Hopf algebra structure of the coend, read on `X* ⊗ X`.
-/
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.Checks.TensorCat.CoendHopfPairing
import Canon.Lemmas.TensorCat.AntipodeIntegral
import Canon.Lemmas.TensorCat.DualCoendStructure
import Canon.TensorCat.CoendHopfPairing.HopfCoend

/-!
# The Hopf algebra structure of the coend of `X* ⊗ X`

The coend `F = ∫ X* ⊗ X` of a braided category with duals is a Hopf algebra, by operations that are
given on its legs `i_X : X* ⊗ X ⟶ F`.  `TensorCat.IsHopfCoend` describes the same structure on the
legs `Y ⊗ ᘁY ⟶ F`, those of the objects `X = ᘁY`.

* `isHopfCoend_iff`: the two descriptions agree.
-/

open CategoryTheory MonoidalCategory BraidedCategory TensorCat Checks.CoendHopfPairing

universe v u

namespace Checks.HopfCoend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- The isomorphism `X ≅ ᘁ(X*)` carries one coevaluation to the other. -/
theorem coevaluation_comp_leftDualOfRightDualIso_inv (X : C) :
    η_ X (Xᘁ : C) ≫ (leftDualOfRightDualIso X).inv ▷ (Xᘁ : C) =
      η_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C) := by
  have h := @coevaluation_comp_leftAdjointMate C _ _ (Xᘁ : C) (Xᘁ : C)
    ⟨(ᘁ(Xᘁ : C) : C)⟩ ⟨X⟩ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- The isomorphisms `X ≅ ᘁ(X*)` respect tensor products. -/
theorem leftDualOfRightDualIso_tensor_inv (X Y : C) :
    (leftDualOfRightDualIso (X ⊗ Y)).inv ≫ (ᘁ(rightDualTensorIso X Y).inv) =
      ((leftDualOfRightDualIso X).inv ⊗ₘ (leftDualOfRightDualIso Y).inv) ≫
        (leftDualTensorIso (Yᘁ : C) (Xᘁ : C)).inv := by
  have h (Z : C) : ExactPairing.AreMates (leftDualOfRightDualIso Z).inv (𝟙 (Zᘁ : C)) :=
    ExactPairing.areMates_leftDualIso_inv _ _
  have h0 : ExactPairing.AreMates (X₁ := X ⊗ Y) (Y₁ := ((X ⊗ Y)ᘁ : C)) (X₂ := X ⊗ Y)
      (Y₂ := (Yᘁ : C) ⊗ (Xᘁ : C)) (𝟙 _) (rightDualTensorIso X Y).inv := by
    have := @rightAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y) _
      ⟨(Yᘁ : C) ⊗ (Xᘁ : C)⟩ (𝟙 _)
    exact this.symm
  refine ((h (X ⊗ Y)).comp (ExactPairing.areMates_leftAdjointMate _)).ext
    (h0.comp ((h X).whiskerRight.comp ((h Y).whiskerLeft.comp
      (areMates_leftDualTensorIso_inv (Yᘁ : C) (Xᘁ : C))))) ?_ |>.trans ?_
  · simp
  · simp [MonoidalCategory.tensorHom_def]

section Braided

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- The braid of the product of the coend of `Y ⊗ ᘁY`. -/
theorem dualCoendBraidML_eq (L M : C) :
    dualCoendBraidML L M = coendBraid L (ᘁL : C) M (ᘁM : C) ≫
      (M ⊗ L) ◁ (leftDualTensorIso M L).inv := by
  simp only [dualCoendBraidML, coendBraid]
  monoidal

omit [RightRigidCategory C] [LeftRigidCategory C] in
/-- The braid of four strands is natural in the second and the fourth. -/
theorem tensorHom_comp_coendBraid (L M : C) {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B') :
    (L ◁ f ⊗ₘ M ◁ g) ≫ coendBraid L A' M B' = coendBraid L A M B ≫ (M ⊗ L) ◁ (f ⊗ₘ g) := by
  calc (L ◁ f ⊗ₘ M ◁ g) ≫ coendBraid L A' M B'
      = 𝟙 _ ⊗≫ (L ◁ f) ▷ M ▷ B ⊗≫
          (((L ⊗ A') ⊗ M) ◁ g ≫ (β_ (L ⊗ A') M).hom ▷ B') ⊗≫ 𝟙 _ := by
        simp only [coendBraid, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ ((L ◁ f) ▷ M ≫ (β_ (L ⊗ A') M).hom) ▷ B ⊗≫ M ◁ L ◁ A' ◁ g ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [BraidedCategory.braiding_naturality_left]
        simp only [coendBraid, MonoidalCategory.tensorHom_def]
        monoidal

variable {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- The product of the coend, read on the legs `X* ⊗ X`. -/
theorem legs_comp_mul (h : IsRightDualCoend F i) {m : F ⊗ F ⟶ F}
    (hm : IsDualCoendMul (𝟭 C) h.isDualCoend_toLeftCoendLeg m) (X Y : C) :
    (i X ⊗ₘ i Y) ≫ m = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫
      (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ i (X ⊗ Y) := by
  have e (Z : C) : (Zᘁ : C) ◁ (leftDualOfRightDualIso Z).inv ≫ toLeftCoendLeg i (Zᘁ : C) = i Z :=
    congrFun (toRightCoendLeg_toLeftCoendLeg h.dinatural) Z
  have hm' : (toLeftCoendLeg i (Xᘁ : C) ⊗ₘ toLeftCoendLeg i (Yᘁ : C)) ≫ m =
      dualCoendBraidML (Xᘁ : C) (Yᘁ : C) ≫ toLeftCoendLeg i ((Yᘁ : C) ⊗ (Xᘁ : C)) := by
    simpa using (hm (Xᘁ : C) (Yᘁ : C)).2
  have hd : (rightDualTensorIso X Y).inv ▷ (ᘁ((X ⊗ Y)ᘁ : C) : C) ≫
      toLeftCoendLeg i ((X ⊗ Y)ᘁ : C) = ((Yᘁ : C) ⊗ (Xᘁ : C)) ◁ (ᘁ(rightDualTensorIso X Y).inv) ≫
        toLeftCoendLeg i ((Yᘁ : C) ⊗ (Xᘁ : C)) :=
    isDinaturalDual_toLeftCoendLeg h.dinatural (rightDualTensorIso X Y).inv
  rw [← e X, ← e Y, ← e (X ⊗ Y), ← tensorHom_comp_tensorHom, Category.assoc, hm',
    dualCoendBraidML_eq, Category.assoc, reassoc_of% tensorHom_comp_coendBraid,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← leftDualOfRightDualIso_tensor_inv,
    MonoidalCategory.whiskerLeft_comp_assoc, ← hd, whisker_exchange_assoc]

omit [BraidedCategory C] in
/-- The coproduct before the legs `X* ⊗ X` and before the legs `Y ⊗ ᘁY`. -/
theorem comulLeg_comp (X : C) :
    comulLeg X ≫ ((Xᘁ : C) ◁ (leftDualOfRightDualIso X).inv ⊗ₘ
        (Xᘁ : C) ◁ (leftDualOfRightDualIso X).inv) =
      (Xᘁ : C) ◁ (leftDualOfRightDualIso X).inv ≫ coendComulLeg (Xᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ (Xᘁ : C) ◁ (η_ X (Xᘁ : C) ≫ (leftDualOfRightDualIso X).inv ▷ (Xᘁ : C)) ▷ X ⊗≫
          ((Xᘁ : C) ⊗ ((ᘁ(Xᘁ : C) : C) ⊗ (Xᘁ : C))) ◁ (leftDualOfRightDualIso X).inv ⊗≫ 𝟙 _ := by
        simp only [comulLeg, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (((Xᘁ : C) ◁ η_ (ᘁ(Xᘁ : C) : C) (Xᘁ : C)) ▷ X ≫
          ((Xᘁ : C) ⊗ ((ᘁ(Xᘁ : C) : C) ⊗ (Xᘁ : C))) ◁ (leftDualOfRightDualIso X).inv) ⊗≫ 𝟙 _ := by
        rw [coevaluation_comp_leftDualOfRightDualIso_inv]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [coendComulLeg]
        monoidal

/-- **The Hopf algebra structure of the coend, read on `X* ⊗ X`.**  A Hopf algebra `F` is the coend
of a braided category with its Hopf algebra structure exactly when, on the legs
`i_X : X* ⊗ X ⟶ F`, its coproduct inserts the coevaluation of `X`, its counit is the evaluation of
`X`, and its product is `i_{X ⊗ Y}` after the braid that carries `X* ⊗ X` across `Y*`, where
`(X ⊗ Y)* = Y* ⊗ X*`. -/
theorem isHopfCoend_iff [HopfObj F] (h : IsRightDualCoend F i) :
    IsHopfCoend F (toLeftCoendLeg i) ↔
      (∀ X : C, i X ≫ ComonObj.comul = comulLeg X ≫ (i X ⊗ₘ i X)) ∧
      (∀ X : C, i X ≫ ComonObj.counit = ε_ X (Xᘁ : C)) ∧
      ∀ X Y : C, (i X ⊗ₘ i Y) ≫ MonObj.mul = coendBraid (Xᘁ : C) X (Yᘁ : C) Y ≫
        (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ i (X ⊗ Y) := by
  have hj := h.isDualCoend_toLeftCoendLeg
  have e (Z : C) : (Zᘁ : C) ◁ (leftDualOfRightDualIso Z).inv ≫ toLeftCoendLeg i (Zᘁ : C) = i Z :=
    congrFun (toRightCoendLeg_toLeftCoendLeg h.dinatural) Z
  -- the operations of the legs `Y ⊗ ᘁY` are those of the legs `X* ⊗ X`
  have hΔ {Δ : F ⟶ F ⊗ F} (hΔ : ∀ Y : C, toLeftCoendLeg i Y ≫ Δ =
      coendComulLeg Y ≫ (toLeftCoendLeg i Y ⊗ₘ toLeftCoendLeg i Y)) (X : C) :
      i X ≫ Δ = comulLeg X ≫ (i X ⊗ₘ i X) := by
    rw [← e X, Category.assoc, hΔ, ← tensorHom_comp_tensorHom, reassoc_of% comulLeg_comp]
  have hε {c : F ⟶ 𝟙_ C} (hc : ∀ Y : C, toLeftCoendLeg i Y ≫ c = ε_ (ᘁY : C) Y) (X : C) :
      i X ≫ c = ε_ X (Xᘁ : C) := by
    rw [← e X, Category.assoc, hc, ← whiskerLeft_leftDualOfRightDualIso_hom_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have hext {Z : C} {a b : F ⟶ Z} (hab : ∀ X : C, i X ≫ a = i X ≫ b) : a = b := by
    refine hj.hom_ext fun Y => ?_
    simp only [toLeftCoendLeg, Category.assoc, hab]
  constructor
  · intro H
    exact ⟨hΔ fun Y => by simpa using H.isCoendComul.2 Y,
      hε fun Y => by simpa using H.isCoendCounit.2 Y, legs_comp_mul h H.isDualCoendMul⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨Δ, hΔ'⟩ := hj.exists_coendComul
    obtain ⟨c, hc⟩ := hj.exists_isCoendCounit
    obtain ⟨m, hm⟩ := hj.exists_isDualCoendMul
    have e1 : ComonObj.comul = Δ := hext fun X => (h1 X).trans (hΔ hΔ' X).symm
    have e2 : ComonObj.counit = c :=
      hext fun X => (h2 X).trans (hε (fun Y => by simpa using hc.2 Y) X).symm
    have e3 : MonObj.mul = m := by
      refine hj.pair_hom_ext fun X Y => ?_
      simp only [toLeftCoendLeg, ← tensorHom_comp_tensorHom, Category.assoc, h3,
        legs_comp_mul h hm]
    exact ⟨⟨hj, fun Y => by simpa [e1] using hΔ' Y⟩, e2 ▸ hc, e3 ▸ hm⟩

end Braided

end Checks.HopfCoend
