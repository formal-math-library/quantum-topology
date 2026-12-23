import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Canon.Lemmas.BordismPresentation.StringNet.Words.Relabel
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# Signed colours replaced by their duals

A strand coloured `X` in one direction is a strand coloured by the dual of `X` in the other one.  So
every signed colour may be replaced by the dual colour with the other sign, and rotation and
composition of values are compatible with this.

## Main definitions and results

* `BordismPresentation.StringNets.dualLetter`, `dualLetterIso`: the new letters and their objects.
* `BordismPresentation.StringNets.relabelled_rotateLine`, `relabelled_glueLines`: rotated and composed
  values.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The signed colour of a strand seen in the other direction, with the colours `D X` for the duals
of the colours `X`. -/
abbrev dualLetter (D : C → C) (a : C × Bool) : C × Bool :=
  (D a.1, !a.2)

variable [PivotalCategoryB C] {D : C → C} (θ : ∀ X : C, (Xᘁ : C) ≅ D X)

/-- An object is the dual of its dual. -/
def dualDualIso (X : C) : X ≅ ((D X)ᘁ : C) where
  hom := (PivotalCategoryB.pivotalIso X).hom ≫ ((θ X).inv)ᘁ
  inv := ((θ X).hom)ᘁ ≫ (PivotalCategoryB.pivotalIso X).inv
  hom_inv_id := by
    rw [Category.assoc, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id, rightAdjointMate_id,
      Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id]

/-- The dual of the isomorphism with the double dual. -/
theorem dualDualIso_mate (X : C) : ((dualDualIso θ X).hom)ᘁ ≫ (θ X).hom =
    (PivotalCategoryB.pivotalIso (D X)).inv := by
  rw [← cancel_epi (PivotalCategoryB.pivotalIso (D X)).hom, dualDualIso, comp_rightAdjointMate,
    Category.assoc, ← reassoc_of% (PivotalCategoryB.pivotalIso_naturality (θ X).inv),
    reassoc_of% (PivotalCategoryB.pivotalIso_rightDual_hom_comp X), Iso.inv_hom_id,
    Iso.hom_inv_id]

/-- The coevaluation of a positive letter. -/
theorem coevaluation_dual_true (X : C) : η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
    (Xᘁ : C) ◁ (PivotalCategoryB.pivotalIso X).inv ≫ ((θ X).hom ⊗ₘ (dualDualIso θ X).hom) =
      η_ (D X) ((D X)ᘁ : C) := by
  rw [tensorHom_def', ← whiskerLeft_comp_assoc, dualDualIso, Iso.inv_hom_id_assoc,
    coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, Category.comp_id]

/-- The coevaluation of a negative letter. -/
theorem coevaluation_dual_false (X : C) : η_ X (Xᘁ : C) ≫
    ((dualDualIso θ X).hom ⊗ₘ (θ X).hom) = η_ ((D X)ᘁ : C) (((D X)ᘁ : C)ᘁ : C) ≫
      ((D X)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso (D X)).inv := by
  rw [tensorHom_def, ← coevaluation_comp_rightAdjointMate_assoc, ← whiskerLeft_comp,
    dualDualIso_mate]

/-- The evaluation of a positive letter. -/
theorem evaluation_dual_true (X : C) : ((dualDualIso θ X).hom ⊗ₘ (θ X).hom) ≫
    ε_ (D X) ((D X)ᘁ : C) = (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
  rw [tensorHom_def, Category.assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    dualDualIso, Category.assoc, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
    Category.comp_id]

/-- The evaluation of a negative letter. -/
theorem evaluation_dual_false (X : C) : ((θ X).hom ⊗ₘ (dualDualIso θ X).hom) ≫
    (PivotalCategoryB.pivotalIso (D X)).hom ▷ ((D X)ᘁ : C) ≫
      ε_ ((D X)ᘁ : C) (((D X)ᘁ : C)ᘁ : C) = ε_ X (Xᘁ : C) := by
  have h : (θ X).hom ≫ (PivotalCategoryB.pivotalIso (D X)).hom = ((dualDualIso θ X).inv)ᘁ := by
    rw [← Iso.eq_comp_inv, ← dualDualIso_mate θ X, ← comp_rightAdjointMate_assoc, Iso.hom_inv_id,
      rightAdjointMate_id, Category.id_comp]
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, h,
    rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

/-- A signed colour and the dual colour with the other sign have isomorphic objects. -/
def dualLetterIso : ∀ a : C × Bool, lineLetter a ≅ lineLetter (dualLetter D a)
  | (X, true) => dualDualIso θ X
  | (X, false) => θ X

/-- The coevaluations correspond. -/
theorem letterCoeval_dual : ∀ a : C × Bool, letterCoeval a ≫
    ((dualLetterIso θ (opposite a)).hom ⊗ₘ (dualLetterIso θ a).hom) = letterCoeval (dualLetter D a)
  | (X, true) => (Category.assoc _ _ _).trans (coevaluation_dual_true θ X)
  | (X, false) => coevaluation_dual_false θ X

/-- The evaluations correspond. -/
theorem letterEval_dual : ∀ a : C × Bool, ((dualLetterIso θ a).hom ⊗ₘ
    (dualLetterIso θ (opposite a)).hom) ≫ letterEval (dualLetter D a) = letterEval a
  | (X, true) => evaluation_dual_true θ X
  | (X, false) => evaluation_dual_false θ X

/-- The coevaluations of lines correspond. -/
theorem relabelled_unit (a : C × Bool) : Relabelled (dualLetterIso θ) (K := [])
    (K' := [opposite (dualLetter D a), dualLetter D a]) rfl rfl (linePairing.unit a)
      (linePairing.unit (dualLetter D a)) := by
  have h : ∀ a : C × Bool, linePairing.unit a =
      letterCoeval a ≫ lineLetter (opposite a) ◁ (ρ_ (lineLetter a)).inv := fun a =>
    turnOn_opposite a _
  rw [Relabelled, h, h, ← letterCoeval_dual θ a]
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp, Category.assoc]
  change _ = 𝟙 _ ≫ _
  rw [Category.id_comp]
  congr 1
  change _ ◁ _ ≫ (_ ⊗ₘ ((dualLetterIso θ a).hom ⊗ₘ 𝟙 _)) = _
  rw [tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, rightUnitor_inv_naturality]

/-- The evaluations of lines correspond. -/
theorem relabelled_counit (a : C × Bool) : Relabelled (dualLetterIso θ)
    (K := [dualLetter D a, opposite (dualLetter D a)]) (K' := []) rfl rfl (linePairing.counit a)
      (linePairing.counit (dualLetter D a)) := by
  have h : ∀ a : C × Bool, linePairing.counit a =
      lineLetter a ◁ (ρ_ (lineLetter (opposite a))).hom ≫ letterEval a := turnOff_eq
  rw [Relabelled, h, h, ← letterEval_dual θ a]
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp, Category.assoc]
  change _ ≫ _ ≫ _ ≫ 𝟙 _ = (_ ⊗ₘ ((dualLetterIso θ (opposite a)).hom ⊗ₘ 𝟙 _)) ≫ _
  rw [Category.comp_id, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, rightUnitor_naturality]

/-- **A rotated value** with the dual letters. -/
theorem relabelled_rotateLine (a : C × Bool) {L L' M : List (C × Bool)}
    (hL : L.map (dualLetter D) = L') (hM : (L ++ [a]).map (dualLetter D) = M)
    (hM' : L' ++ [dualLetter D a] = M) {K : List (C × Bool)}
    (hK : (a :: L).map (dualLetter D) = K) (hK' : K = dualLetter D a :: L')
    {f : 𝟙_ C ⟶ lineObj (a :: L)} {f' : 𝟙_ C ⟶ lineObj K}
    (hf : Relabelled (dualLetterIso θ) (L := []) (K := []) rfl hK f f') :
    Relabelled (dualLetterIso θ) (L := []) (K := []) rfl hM (rotateLine a L f)
      (rotateLine (dualLetter D a) L' (f' ≫ castLine hK') ≫ castLine hM') := by
  subst hL hK' hM'
  rw [rotateLine_eq a L f rfl rfl, rotateLine_eq _ _ _ rfl rfl]
  simp only [castLine, eqToHom_refl, Category.comp_id]
  exact LetterPairing.relabelled_turn (e := dualLetterIso θ) (m := dualLetter D) (flip := opposite)
    (flip' := opposite) (fun _ => rfl) (relabelled_unit θ) (relabelled_counit θ) (U := [a])
    (U' := [dualLetter D a]) rfl rfl rfl _ rfl rfl rfl rfl hf

/-- **A composed value** with the dual letters. -/
theorem relabelled_glueLines {U X W U' X' W' M : List (C × Bool)}
    (hU : U.map (dualLetter D) = U') (hX : X.map (dualLetter D) = X')
    (hW : W.map (dualLetter D) = W') (hM : (U ++ W).map (dualLetter D) = M) (hM' : U' ++ W' = M)
    {K₁ K₂ : List (C × Bool)} (h₁ : (U ++ X).map (dualLetter D) = K₁) (h₁' : K₁ = U' ++ X')
    (h₂ : (oppositeLine X ++ W).map (dualLetter D) = K₂) (h₂' : K₂ = oppositeLine X' ++ W')
    {f : 𝟙_ C ⟶ lineObj (U ++ X)} {f' : 𝟙_ C ⟶ lineObj K₁}
    {g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)} {g' : 𝟙_ C ⟶ lineObj K₂}
    (hf : Relabelled (dualLetterIso θ) (L := []) (K := []) rfl h₁ f f')
    (hg : Relabelled (dualLetterIso θ) (L := []) (K := []) rfl h₂ g g') :
    Relabelled (dualLetterIso θ) (L := []) (K := []) rfl hM (glueLines U X W f g)
      (glueLines U' X' W' (f' ≫ castLine h₁') (g' ≫ castLine h₂') ≫ castLine hM') := by
  subst hU hX hW h₁' h₂' hM'
  have e : ∀ X : List (C × Bool), oppositeLine X = revFlip opposite X := fun X => by
    simp [revFlip, oppositeLine]
  rw [glueLines_eq U X W f g (by rw [e]) (by simp) (by simp),
    glueLines_eq _ _ _ _ _ (by rw [e]) (by simp) (by simp)]
  simp only [castLine, eqToHom_refl, Category.comp_id]
  have key := LetterPairing.relabelled_bend (e := dualLetterIso θ) (m := dualLetter D)
    (flip := opposite) (flip' := opposite) (fun _ => rfl) (relabelled_counit θ) (X := X) (V := W)
    rfl rfl h₂ (by rw [e]) (by rw [e]) hg
  exact hf.comp (key.inWord rfl rfl)

end BordismPresentation.StringNets
