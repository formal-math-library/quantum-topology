import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.Props

noncomputable section

namespace CategoryTheory.PivotalIsotopy

open MonoidalCategory PivotalCategory AutonomousSignature AutonomousObjTerm

universe w v u

section Mates

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left dual of `X` given by an exact pairing `(A, X)`. -/
@[instance_reducible]
def hld {A X : C} (P : ExactPairing A X) : HasLeftDual X := ⟨A⟩

/-- The mate of `f` for the left duals `A'`, `B'` is the mate for `A`, `B` conjugated by the
comparisons of left duals (mates of identities). -/
theorem mate_conj {X Y : C} (A A' : HasLeftDual X) (B B' : HasLeftDual Y) (f : X ⟶ Y) :
    @leftAdjointMate C _ _ X Y A' B' f =
      @leftAdjointMate C _ _ Y Y B B' (𝟙 Y) ≫ @leftAdjointMate C _ _ X Y A B f ≫
        @leftAdjointMate C _ _ X X A' A (𝟙 X) := by
  rw [← @comp_leftAdjointMate C _ _ X X Y A' A B, ← @comp_leftAdjointMate C _ _ X Y Y A' B B',
    Category.id_comp, Category.comp_id]

/-- The mate of `f ≫ g ≫ h` for the left duals of the ends, through given left duals of the two
middle objects. -/
theorem mate_comp₃ {X Y Z T : C} (A : HasLeftDual X) (B : HasLeftDual Y) (Cz : HasLeftDual Z)
    (D : HasLeftDual T) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T) :
    @leftAdjointMate C _ _ X T A D (f ≫ g ≫ h) =
      @leftAdjointMate C _ _ Z T Cz D h ≫ @leftAdjointMate C _ _ Y Z B Cz g ≫
        @leftAdjointMate C _ _ X Y A B f := by
  rw [@comp_leftAdjointMate C _ _ X Y T A B D, @comp_leftAdjointMate C _ _ Y Z T B Cz D,
    Category.assoc]

/-- The mate of `i⁻¹`, from a left dual `A` of `Y'` to its transport to `Y` along `i : Y ≅ Y'`
(`exactPairingCongrRight`), is the identity of `ᘁY'`. -/
theorem mate_congrRight_inv {Y Y' : C} (A : HasLeftDual Y') (i : Y ≅ Y') :
    @leftAdjointMate C _ _ Y' Y A
      (@hld C _ _ A.leftDual Y (@exactPairingCongrRight C _ _ A.leftDual Y Y' A.exact i))
      i.inv = 𝟙 A.leftDual := by
  change (λ_ A.leftDual).inv ≫ (η_ A.leftDual Y') ▷ A.leftDual ≫ (A.leftDual ◁ i.inv) ▷ _ ≫
      (α_ A.leftDual Y A.leftDual).hom ≫ A.leftDual ◁ (i.hom ▷ A.leftDual ≫ ε_ A.leftDual Y') ≫
        (ρ_ A.leftDual).hom = 𝟙 A.leftDual
  rw [associator_naturality_middle_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ExactPairing.evaluation_coevaluation_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

end Mates

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C]

/-- `ψ_w : wordObj (bar w) ≅ ᘁ(wordObj w)`, the comparison of the word pairing with the rigid
left dual (the `ψ` inside `jW`). -/
abbrev psiW {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    wordObj c (bar w) ≅ (ᘁ(wordObj c w) : C) :=
  leftDualIso (wordPairing c w) inferInstance

/-- `mateW` is Mathlib's `leftAdjointMate` for the word pairings as left duals. -/
theorem mateW_eq {S : AutonomousSignature.{w}} (c : S.Obj → C) {D E : Word S}
    (f : wordObj c D ⟶ wordObj c E) :
    mateW c f = @leftAdjointMate C _ _ _ _ (hld (wordPairing c D)) (hld (wordPairing c E)) f :=
  rfl

/-- The mate of `ψ_w⁻¹` from the rigid left dual of `ᘁ(wordObj w)` to the word pairing of
`bar w`: with the transport `eqToHom`, the comparison `jW w`. -/
theorem jW_hom_eq {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    (jW c w).hom = eqToHom (congrArg (wordObj c) (bar_bar w).symm) ≫
      @leftAdjointMate C _ _ _ _ inferInstance (hld (wordPairing c (bar w))) (psiW c w).inv := by
  rw [mate_conj inferInstance inferInstance
    (hld (exactPairingCongrRight (X := (ᘁ(ᘁ(wordObj c w)) : C)) (psiW c w))) _ (psiW c w).inv,
    mate_congrRight_inv inferInstance (psiW c w), leftAdjointMate_id]
  erw [Category.comp_id, Category.comp_id]
  rfl

/-- The mates of `ψ_w⁻¹` and `ψ_w` (between the rigid left dual of `ᘁ(wordObj w)` and the word
pairing of `bar w`) are inverse. -/
theorem mate_psiW_inv_hom {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    @leftAdjointMate C _ _ _ _ inferInstance (hld (wordPairing c (bar w))) (psiW c w).inv ≫
      @leftAdjointMate C _ _ _ _ (hld (wordPairing c (bar w))) inferInstance (psiW c w).hom =
      𝟙 _ := by
  rw [← @comp_leftAdjointMate C _ _ _ _ _ (hld (wordPairing c (bar w))) inferInstance
    (hld (wordPairing c (bar w))) (psiW c w).hom (psiW c w).inv, Iso.hom_inv_id,
    @leftAdjointMate_id C _ _ _ (hld (wordPairing c (bar w)))]

/-- The inverse of `jW w`: the mate of `ψ_w`, then the transport. -/
theorem jW_inv_eq {S : AutonomousSignature.{w}} (c : S.Obj → C) (w : Word S) :
    (jW c w).inv =
      @leftAdjointMate C _ _ _ _ (hld (wordPairing c (bar w))) inferInstance (psiW c w).hom ≫
        eqToHom (congrArg (wordObj c) (bar_bar w)) := by
  symm
  rw [← Iso.hom_comp_eq_id, jW_hom_eq, Category.assoc, reassoc_of% (mate_psiW_inv_hom c w),
    eqToHom_trans, eqToHom_refl]

/-- The double mate through the word pairings: `mateW (mateW F)` is the mate of `ψ_D⁻¹`, then
`ᘁᘁF`, then the mate of `ψ_E`. -/
theorem mateW_mateW {S : AutonomousSignature.{w}} (c : S.Obj → C) {D E : Word S}
    (F : wordObj c D ⟶ wordObj c E) :
    mateW c (mateW c F) =
      @leftAdjointMate C _ _ _ _ inferInstance (hld (wordPairing c (bar D))) (psiW c D).inv ≫
        (ᘁ(ᘁF)) ≫
          @leftAdjointMate C _ _ _ _ (hld (wordPairing c (bar E))) inferInstance
            (psiW c E).hom := by
  have h1 : mateW c F = (psiW c E).hom ≫ (ᘁF) ≫ (psiW c D).inv := by
    rw [mateW_eq, mate_conj inferInstance _ inferInstance _ F]
    rfl
  rw [h1, mateW_eq, mate_comp₃ _ inferInstance inferInstance _]

/-- The full turn of a box through W4 and W5: `eqToHom ≫ mateW (mateW F) ≫ eqToHom = F` for
every `F : wordObj D ⟶ wordObj E` (`pivot_naturality` at `F`). -/
theorem eqToHom_mateW_mateW (h₅ : WordPivotProp.{w} C) {S : AutonomousSignature.{w}}
    (c : S.Obj → C) {D E : Word S} (F : wordObj c D ⟶ wordObj c E) :
    eqToHom (congrArg (wordObj c) (bar_bar D).symm) ≫ mateW c (mateW c F) ≫
      eqToHom (congrArg (wordObj c) (bar_bar E)) = F := by
  have hD := jW_hom_eq c D
  have hE := jW_inv_eq c E
  rw [h₅] at hD
  rw [show (jW c E).inv = (pivot (wordObj c E)).inv from Iso.inv_eq_inv _ _ |>.2 (h₅ S c E)]
    at hE
  rw [mateW_mateW, Category.assoc, Category.assoc, ← hE, ← Category.assoc, ← hD,
    ← Category.assoc, ← pivot_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- H5 from W4 and W5: the full turn of a box evaluates to the box. -/
theorem rotation_of (h₄ : RotMateProp.{w} C) (h₅ : WordPivotProp.{w} C) : RotationProp.{w} C := by
  intro S c β f
  unfold fullRot
  rw [h₄, h₄]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eqToHom_mateW_mateW h₅ c _

end Words

end CategoryTheory.PivotalIsotopy
