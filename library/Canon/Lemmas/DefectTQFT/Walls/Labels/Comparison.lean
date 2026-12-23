/-
The product of bimodules between labels, in both categories.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.TensorUnderlying

/-!
# Products of bimodules between labels

* `DefectTQFT.Walls.labelComparison`: the product over the middle label is the product over its
  algebra of bimodules over the pair.
* `DefectTQFT.Walls.tensorπ_labelComparison`: it carries the quotient morphism to the quotient
  morphism.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj ComonObj BraidedCategory

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  [RightRigidCategory E] [PivotalCategoryB E] {F G H : WallLabel A B}
  [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P : Bimod F.mon G.mon} {Q : Bimod G.mon H.mon}
  (hP : WallLabel.isBimoduleOver F G P) (hQ : WallLabel.isBimoduleOver G H Q)

include hP hQ in
omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The quotient morphism of the product over a label is balanced over the pair. -/
theorem tensorπ_balanced :
    IsBalancedOverPair (pairBimod P) (pairBimod Q) (Bimod.tensorπ P Q) := by
  constructor
  · change ((α_ A P.X Q.X).inv ≫ (leftElement F.algebra ▷ P.X ≫ P.actLeft) ▷ Q.X) ≫ _ =
      ((α_ A P.X Q.X).inv ≫ (β_ A P.X).hom ▷ Q.X ≫ (α_ P.X A Q.X).hom ≫
        P.X ◁ (leftElement G.algebra ▷ Q.X ≫ Q.actLeft)) ≫ _
    rw [show leftElement F.algebra ▷ P.X ≫ P.actLeft =
      (β_ A P.X).hom ≫ P.X ◁ leftElement G.algebra ≫ P.actRight from hP.1]
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [Bimod.tensorπ_condition P Q, associator_naturality_middle_assoc]
  · change ((α_ P.X Q.X B).hom ≫ P.X ◁ (β_ Q.X B).hom ≫ (α_ P.X B Q.X).inv ≫
        (P.X ◁ rightElement G.algebra ≫ P.actRight) ▷ Q.X) ≫ _ =
      ((α_ P.X Q.X B).hom ≫ P.X ◁ (Q.X ◁ rightElement H.algebra ≫ Q.actRight)) ≫ _
    rw [show Q.X ◁ rightElement H.algebra ≫ Q.actRight =
      (β_ Q.X B).hom ≫ rightElement G.algebra ▷ Q.X ≫ Q.actLeft from hQ.2]
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [Bimod.tensorπ_condition P Q, associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The quotient morphism respects the action of `A`. -/
theorem tensorπ_pairLeftFst (P : Bimod F.mon G.mon) (Q : Bimod G.mon H.mon) :
    A ◁ Bimod.tensorπ P Q ≫ (pairBimod (P.tensorBimod Q)).actLeft =
      pairLeftFst (pairBimod P) (pairBimod Q) ≫ Bimod.tensorπ P Q := by
  change A ◁ Bimod.tensorπ P Q ≫ leftElement F.algebra ▷ _ ≫ (P.tensorBimod Q).actLeft =
    ((α_ A P.X Q.X).inv ≫ (leftElement F.algebra ▷ P.X ≫ P.actLeft) ▷ Q.X) ≫ _
  rw [whisker_exchange_assoc, comp_whiskerRight, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (Bimod.whiskerLeft_tensorπ_actLeft P Q)).trans ?_
  rw [associator_inv_naturality_left_assoc]

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The quotient morphism respects the action of `B`. -/
theorem tensorπ_pairRightSnd (P : Bimod F.mon G.mon) (Q : Bimod G.mon H.mon) :
    Bimod.tensorπ P Q ▷ B ≫ (pairBimod (P.tensorBimod Q)).actRight =
      pairRightSnd (pairBimod P) (pairBimod Q) ≫ Bimod.tensorπ P Q := by
  change Bimod.tensorπ P Q ▷ B ≫ _ ◁ rightElement H.algebra ≫ (P.tensorBimod Q).actRight =
    ((α_ P.X Q.X B).hom ≫ P.X ◁ (Q.X ◁ rightElement H.algebra ≫ Q.actRight)) ≫ _
  rw [← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) (Bimod.tensorπ_whiskerRight_actRight P Q)).trans ?_
  rw [associator_naturality_right_assoc]

/-- The quotient morphism as a morphism out of the product over the pair. -/
noncomputable def pairTensorπ :
    tensor hA hB (pairBimod P) (pairBimod Q) ⟶ pairBimod (P.tensorBimod Q) :=
  BimodulesOverPair.lift hA hB (pairBimod P) (pairBimod Q) (Z := pairBimod (P.tensorBimod Q))
    (Bimod.tensorπ P Q) (tensorπ_balanced hP hQ) (tensorπ_pairLeftFst P Q)
    (tensorπ_pairRightSnd P Q)

/-- It restricts to the quotient morphism. -/
@[reassoc]
theorem proj_pairTensorπ :
    proj hA hB (pairBimod P) (pairBimod Q) ≫ (pairTensorπ hA hB hP hQ).hom =
      Bimod.tensorπ P Q :=
  proj_lift hA hB _ _ _ (tensorπ_balanced hP hQ) _ _

/-- It coequalizes the actions of the middle label. -/
theorem pairTensorπ_condition :
    tensorMap hA hB (labelActRight hA hB P hP) (𝟙 (pairBimod Q)) ≫ pairTensorπ hA hB hP hQ =
      (assocIso hA hB (pairBimod P) (labelBimod G.algebra) (pairBimod Q)).hom ≫
        tensorMap hA hB (𝟙 (pairBimod P)) (labelActLeft hA hB Q hQ) ≫
          pairTensorπ hA hB hP hQ := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (tensor hA hB (pairBimod P) (labelBimod G.algebra)) (pairBimod Q)),
    ← cancel_epi (proj hA hB (pairBimod P) (labelBimod G.algebra) ▷ (pairBimod Q).X)]
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
    proj_tensorMap_assoc, proj_tensorMap_assoc, proj_pairTensorπ, Bimod.id_hom', Bimod.id_hom',
    tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    proj_labelActRight, proj_labelActLeft]
  exact Bimod.tensorπ_condition P Q

variable [HasCoequalizers (BimodulesOverPair hA hB)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : BimodulesOverPair hA hB, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The product of the bimodules between label algebras. -/
noncomputable abbrev labelProduct : Bimod (labelMon hA hB F) (labelMon hA hB H) :=
  (labelBimodule hA hB P hP).tensorBimod (labelBimodule hA hB Q hQ)

/-- The quotient morphism of the product over the label algebras. -/
noncomputable def productπ : P.X ⊗ Q.X ⟶ (carrier (labelProduct hA hB hP hQ)).X :=
  labelπ (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)

/-- From the product over the label algebra to the product over the label, on objects. -/
noncomputable def comparisonInv :
    carrier (labelProduct hA hB hP hQ) ⟶ pairBimod (P.tensorBimod Q) :=
  Bimod.tensorDesc (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)
    (pairTensorπ hA hB hP hQ) (pairTensorπ_condition hA hB hP hQ)

/-- On the quotient morphism it is the quotient morphism. -/
@[reassoc]
theorem labelπ_comparisonInv :
    productπ hA hB hP hQ ≫
        (comparisonInv hA hB hP hQ).hom = Bimod.tensorπ P Q := by
  have h : (carrierπ (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ) ≫
      comparisonInv hA hB hP hQ).hom = (pairTensorπ hA hB hP hQ).hom :=
    congrArg Bimod.Hom.hom (Bimod.tensorπ_tensorDesc (labelBimodule hA hB P hP)
      (labelBimodule hA hB Q hQ) (pairTensorπ hA hB hP hQ) (pairTensorπ_condition hA hB hP hQ))
  exact (Category.assoc _ _ _).trans ((congrArg (proj hA hB _ _ ≫ ·) h).trans
    (proj_pairTensorπ hA hB hP hQ))

omit [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The quotient morphism of the label algebras coequalizes the actions of the middle label. -/
theorem labelπ_labelBimodule_condition :
    P.actRight ▷ Q.X ≫ productπ hA hB hP hQ =
      (α_ P.X G.mon.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫
        productπ hA hB hP hQ := by
  have h := labelπ_condition (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)
  rw [show underlyingActRight (labelBimodule hA hB P hP) = P.actRight from
      proj_labelActRight hA hB P hP,
    show underlyingActLeft (labelBimodule hA hB Q hQ) = Q.actLeft from
      proj_labelActLeft hA hB Q hQ] at h
  exact h

/-- From the product over the label to the product over the label algebra, on objects. -/
noncomputable def productDesc : (P.tensorBimod Q).X ⟶ (carrier (labelProduct hA hB hP hQ)).X :=
  Bimod.tensorDesc P Q (productπ hA hB hP hQ) (labelπ_labelBimodule_condition hA hB hP hQ)

/-- On the quotient morphism it is the quotient morphism. -/
@[reassoc]
theorem tensorπ_productDesc :
    Bimod.tensorπ P Q ≫ productDesc hA hB hP hQ = productπ hA hB hP hQ :=
  Bimod.tensorπ_tensorDesc _ _ _ _

/-- From the product over the label to the underlying bimodule of the product over the label
algebra. -/
noncomputable def comparisonUnderlying :
    P.tensorBimod Q ⟶ underlyingBimodule (labelProduct hA hB hP hQ) where
  hom := productDesc hA hB hP hQ
  left_act_hom := by
    refine (cancel_epi (F.mon.X ◁ Bimod.tensorπ P Q)).1 ?_
    change F.mon.X ◁ Bimod.tensorπ P Q ≫ (P.tensorBimod Q).actLeft ≫ productDesc hA hB hP hQ =
      F.mon.X ◁ Bimod.tensorπ P Q ≫ F.mon.X ◁ productDesc hA hB hP hQ ≫
        underlyingActLeft (labelProduct hA hB hP hQ)
    rw [Bimod.whiskerLeft_tensorπ_actLeft_assoc, ← whiskerLeft_comp_assoc, tensorπ_productDesc]
    refine Eq.trans ?_ (labelπ_actLeft (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)).symm
    rw [show underlyingActLeft (labelBimodule hA hB P hP) = P.actLeft from
      proj_labelActLeft hA hB P hP]
    rfl
  right_act_hom := by
    refine (cancel_epi (Bimod.tensorπ P Q ▷ H.mon.X)).1 ?_
    change Bimod.tensorπ P Q ▷ H.mon.X ≫ (P.tensorBimod Q).actRight ≫ productDesc hA hB hP hQ =
      Bimod.tensorπ P Q ▷ H.mon.X ≫ productDesc hA hB hP hQ ▷ H.mon.X ≫
        underlyingActRight (labelProduct hA hB hP hQ)
    rw [Bimod.tensorπ_whiskerRight_actRight_assoc, ← comp_whiskerRight_assoc, tensorπ_productDesc]
    refine Eq.trans ?_ (labelπ_actRight (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ)).symm
    rw [show underlyingActRight (labelBimodule hA hB Q hQ) = Q.actRight from
      proj_labelActRight hA hB Q hQ]
    rfl

/-- The product over a label as the product over its algebra of bimodules. -/
noncomputable def comparisonHom :
    labelBimodule hA hB (P.tensorBimod Q) (WallLabel.isBimoduleOver_tensor hP hQ) ⟶
      labelProduct hA hB hP hQ :=
  labelBimoduleMap hA hB (WallLabel.isBimoduleOver_tensor hP hQ)
      (isBimoduleOver_underlyingBimodule _) (comparisonUnderlying hA hB hP hQ) ≫
    (underlyingIso _).hom

/-- The product over a label as the product over its algebra of bimodules, on objects. -/
noncomputable def comparisonMap :
    pairBimod (P.tensorBimod Q) ⟶ carrier (labelProduct hA hB hP hQ) :=
  carrierMap (comparisonHom hA hB hP hQ)

/-- On the quotient morphism it is the quotient morphism. -/
@[reassoc]
theorem tensorπ_comparisonMap :
    Bimod.tensorπ P Q ≫ (comparisonMap hA hB hP hQ).hom = productπ hA hB hP hQ := by
  change Bimod.tensorπ P Q ≫ productDesc hA hB hP hQ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact tensorπ_productDesc hA hB hP hQ

/-- The two maps between the objects of the products are inverse. -/
theorem comparisonMap_comparisonInv :
    comparisonMap hA hB hP hQ ≫ comparisonInv hA hB hP hQ = 𝟙 _ := by
  apply Bimod.hom_ext
  refine (cancel_epi (Bimod.tensorπ P Q)).1 ?_
  rw [Bimod.comp_hom', tensorπ_comparisonMap_assoc, labelπ_comparisonInv]
  exact (Category.comp_id _).symm

/-- The two maps between the objects of the products are inverse, in the other order. -/
theorem comparisonInv_comparisonMap :
    comparisonInv hA hB hP hQ ≫ comparisonMap hA hB hP hQ = 𝟙 _ := by
  refine (cancel_epi (Bimod.tensorπ (labelBimodule hA hB P hP) (labelBimodule hA hB Q hQ))).1 ?_
  refine Bimod.hom_ext _ _ ((cancel_epi (proj hA hB (pairBimod P) (pairBimod Q))).1 ?_)
  have h : (productπ hA hB hP hQ ≫ (comparisonInv hA hB hP hQ).hom) ≫
      (comparisonMap hA hB hP hQ).hom = productπ hA hB hP hQ ≫ 𝟙 _ := by
    rw [labelπ_comparisonInv, tensorπ_comparisonMap, Category.comp_id]
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- The product over a label is the product over its algebra of bimodules over the pair. -/
noncomputable def labelComparison :
    labelBimodule hA hB (P.tensorBimod Q) (WallLabel.isBimoduleOver_tensor hP hQ) ≅
      labelProduct hA hB hP hQ :=
  Bimod.isoOfIso
    { hom := comparisonMap hA hB hP hQ
      inv := comparisonInv hA hB hP hQ
      hom_inv_id := comparisonMap_comparisonInv hA hB hP hQ
      inv_hom_id := comparisonInv_comparisonMap hA hB hP hQ }
    (comparisonHom hA hB hP hQ).left_act_hom (comparisonHom hA hB hP hQ).right_act_hom

/-- The comparison carries the quotient morphism to the quotient morphism. -/
theorem tensorπ_labelComparison :
    Bimod.tensorπ P Q ≫ (carrierMap (labelComparison hA hB hP hQ).hom).hom =
      productπ hA hB hP hQ :=
  tensorπ_comparisonMap hA hB hP hQ

/-- The inverse comparison carries the quotient morphism to the quotient morphism. -/
theorem labelπ_labelComparison_inv :
    productπ hA hB hP hQ ≫ (carrierMap (labelComparison hA hB hP hQ).inv).hom =
      Bimod.tensorπ P Q :=
  labelπ_comparisonInv hA hB hP hQ

end DefectTQFT.Walls
