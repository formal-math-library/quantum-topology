/-
Indecomposable labels and idempotents.
-/
import Canon.DefectTQFT.Walls.IndecomposableWall
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.LabelQuotient
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.RegularEndo
import Canon.Lemmas.DefectTQFT.Walls.Indecomposable.Splitting

/-!
# Indecomposable labels

* `DefectTQFT.Walls.wallLabel_isIndecomposable_iff`: a label is indecomposable exactly when its
  algebra is nonzero and has no bimodule idempotents but zero and the identity.
* `DefectTQFT.Walls.not_isZero_of_wallLabel_equivalence`: a label equivalent to a nonzero one is
  nonzero.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj
open TensorCat (FrobeniusAlgebraOver)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [MonObj A] [MonObj B]
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Preadditive E] [MonoidalPreadditive E]

/-- An endomorphism of the identity of a label. -/
noncomputable def labelEndo (F : WallLabel A B) {e : F.algebra.obj ⟶ F.algebra.obj}
    (he : IsBimoduleEndo F.algebra.obj e) : 𝟙 F ⟶ 𝟙 F :=
  ObjectProperty.homMk (regularEndo F.mon he)

/-- Equivalent labels both have or both lack nontrivial bimodule idempotents. -/
theorem forall_idempotent_of_wallLabel_equivalence {F G : WallLabel A B}
    (h : Nonempty (Bicategory.Equivalence F G))
    (hF : ∀ e : F.algebra.obj ⟶ F.algebra.obj, IsBimoduleEndo F.algebra.obj e → e ≫ e = e →
      e = 0 ∨ e = 𝟙 _) :
    ∀ e : G.algebra.obj ⟶ G.algebra.obj, IsBimoduleEndo G.algebra.obj e → e ≫ e = e →
      e = 0 ∨ e = 𝟙 _ := by
  obtain ⟨i⟩ := h
  intro e he hee
  have hza : ∀ x : 𝟙 F ⟶ 𝟙 F,
      labelEndo F (isBimoduleEndo_zero _) ≫ x = labelEndo F (isBimoduleEndo_zero _) ∧
        x ≫ labelEndo F (isBimoduleEndo_zero _) = labelEndo F (isBimoduleEndo_zero _) :=
    fun x => ⟨ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ zero_comp),
      ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ comp_zero)⟩
  have hzb : ∀ x : 𝟙 G ⟶ 𝟙 G,
      labelEndo G (isBimoduleEndo_zero _) ≫ x = labelEndo G (isBimoduleEndo_zero _) :=
    fun x => ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ zero_comp)
  have key : ∀ x : 𝟙 F ⟶ 𝟙 F, x ≫ x = x →
      x = labelEndo F (isBimoduleEndo_zero _) ∨ x = 𝟙 (𝟙 F) := fun x hx => by
    rcases hF x.hom.hom (isBimoduleEndo_hom _ x.hom)
      (congrArg (fun t => t.hom.hom) hx) with h | h
    · exact Or.inl (ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ h))
    · exact Or.inr (ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ h))
  exact (forall_idempotent_of_equivalence i hza hzb key (labelEndo G he)
    (ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ hee))).imp
      (fun h => congrArg (fun t => t.hom.hom) h) (fun h => congrArg (fun t => t.hom.hom) h)

/-- A label equivalent to a nonzero one is nonzero. -/
theorem not_isZero_of_wallLabel_equivalence {F G : WallLabel A B}
    (h : Nonempty (Bicategory.Equivalence F G)) (hF : ¬ IsZero F.algebra.obj) :
    ¬ IsZero G.algebra.obj := fun hG => by
  obtain ⟨i⟩ := h
  let j : Bicategory.Equivalence G F :=
    Bicategory.Equivalence.mkOfAdjointifyCounit i.counit.symm i.unit.symm
  have hx : labelEndo F (isBimoduleEndo_zero _) = 𝟙 (𝟙 F) := transportEnd_injective j
    (ObjectProperty.hom_ext _ (Bimod.hom_ext _ _ (hG.eq_of_src _ _)))
  exact hF ((IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.hom.hom) hx).symm)

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- A label is indecomposable exactly when its algebra is nonzero and has no bimodule idempotents
but zero and the identity. -/
theorem wallLabel_isIndecomposable_iff [IsIdempotentComplete E] (F : WallLabel A B) :
    WallLabel.IsIndecomposable F ↔ ¬ IsZero F.algebra.obj ∧
      ∀ e : F.algebra.obj ⟶ F.algebra.obj, IsBimoduleEndo F.algebra.obj e → e ≫ e = e →
        e = 0 ∨ e = 𝟙 _ := by
  constructor
  · refine fun hind => ⟨hind.1, fun e he hee => ?_⟩
    by_contra hne
    obtain ⟨he0, he1⟩ := not_or.1 hne
    obtain ⟨Y₁, Y₂, F₁, F₂, p₁, p₂, hF₁, hF₂, h₁, h₂, hp₁, hp₂, ⟨hl⟩⟩ :=
      exists_product_of_idempotent F.isDeltaSeparableSymmetric he hee he0 he1
    obtain ⟨s₁, hs₁, -⟩ := BinaryFan.IsLimit.lift' hl (𝟙 Y₁) (0 : Y₁ ⟶ Y₂)
    obtain ⟨s₂, -, hs₂⟩ := BinaryFan.IsLimit.lift' hl (0 : Y₂ ⟶ Y₁) (𝟙 Y₂)
    have : IsSplitEpi p₁ := ⟨⟨⟨s₁, hs₁⟩⟩⟩
    have : IsSplitEpi p₂ := ⟨⟨⟨s₂, hs₂⟩⟩⟩
    obtain ⟨P₁, a₁, b₁, c₁, d₁, hl₁, hr₁⟩ :=
      exists_frobeniusAlgebraOver_quotient F.algebra Y₁ p₁
    obtain ⟨P₂, a₂, b₂, c₂, d₂, hl₂, hr₂⟩ :=
      exists_frobeniusAlgebraOver_quotient F.algebra Y₂ p₂
    exact (hind.2
      { algebra :=
          { obj := Y₁, frobenius := F₁, bimodule := P₁, actLeft_mul := a₁
            actLeft_mul_braiding := b₁, actRight_mul := c₁, actRight_mul_braiding := d₁ }
        isDeltaSeparableSymmetric := hF₁ }
      { algebra :=
          { obj := Y₂, frobenius := F₂, bimodule := P₂, actLeft_mul := a₂
            actLeft_mul_braiding := b₂, actRight_mul := c₂, actRight_mul_braiding := d₂ }
        isDeltaSeparableSymmetric := hF₂ }
      ⟨p₁, p₂, hp₁, hp₂, hl₁, hl₂, hr₁, hr₂, ⟨hl⟩⟩).elim h₁ h₂
  · refine fun ⟨h0, h⟩ => ⟨h0, fun G₁ G₂ ⟨p₁, p₂, _, _, _, _, _, _, ⟨hl⟩⟩ => ?_⟩
    by_contra hne
    obtain ⟨hn₁, hn₂⟩ := not_or.1 hne
    obtain ⟨e, he, hee, he0, he1⟩ := exists_idempotent_of_product p₁ p₂ hl hn₁ hn₂
    exact (h e he hee).elim he0 he1

end DefectTQFT.Walls
