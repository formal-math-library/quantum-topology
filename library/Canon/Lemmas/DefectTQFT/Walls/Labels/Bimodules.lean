/-
Bimodules over a pair between labels as bimodules in the category of bimodules over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Algebra
import Canon.DefectTQFT.Walls.WallBicategory

/-!
# Bimodules between labels

A bimodule over `(A, B)` between two labels is a bimodule over `(A, B)` through the images of `A`
and `B` in the labels, and the two actions are balanced, so it is a bimodule between the algebras
of the labels in bimodules over the pair.

* `DefectTQFT.Walls.pairBimod`: the `A`–`B`-bimodule of a bimodule between labels.
* `DefectTQFT.Walls.labelBimodule`: the bimodule between the algebras of the labels.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}

section

variable [MonObj A] [MonObj B]

/-- The image of `A` is multiplicative. -/
theorem mul_leftElement (F : FrobeniusAlgebraOver A B) :
    μ[A] ≫ leftElement F = A ◁ leftElement F ≫ leftElement F ▷ F.obj ≫ μ[F.obj] := by
  rw [leftElement_mul]
  simp only [leftElement, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, F.bimodule.mul_actLeft,
    associator_naturality_right_assoc]
  simp

/-- The image of `B` is multiplicative. -/
theorem mul_rightElement_eq (F : FrobeniusAlgebraOver A B) :
    μ[B] ≫ rightElement F = rightElement F ▷ B ≫ F.obj ◁ rightElement F ≫ μ[F.obj] := by
  rw [mul_rightElement]
  simp only [rightElement, comp_whiskerRight, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, F.bimodule.actRight_mul,
    associator_inv_naturality_left_assoc]
  monoidal

/-- The image of `A` is unital. -/
theorem one_leftElement (F : FrobeniusAlgebraOver A B) : η[A] ≫ leftElement F = η[F.obj] := by
  simp only [leftElement]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, F.bimodule.one_actLeft,
    leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- The image of `B` is unital. -/
theorem one_rightElement (F : FrobeniusAlgebraOver A B) : η[B] ≫ rightElement F = η[F.obj] := by
  simp only [rightElement]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, F.bimodule.actRight_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

variable {F G : FrobeniusAlgebraOver A B}

/-- A bimodule between two labels as an `A`–`B`-bimodule, through the images of `A` and `B`. -/
abbrev pairBimod (P : Bimod (Mon.mk F.obj) (Mon.mk G.obj)) : Bimod (Mon.mk A) (Mon.mk B) where
  X := P.X
  actLeft := leftElement F ▷ P.X ≫ P.actLeft
  actRight := P.X ◁ rightElement G ≫ P.actRight
  one_actLeft := by
    rw [← comp_whiskerRight_assoc, one_leftElement]
    exact P.one_actLeft
  left_assoc := by
    change μ[A] ▷ P.X ≫ _ = _
    rw [← comp_whiskerRight_assoc, mul_leftElement]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [P.left_assoc, associator_naturality_left_assoc, whisker_exchange_assoc,
      associator_naturality_middle_assoc]
  actRight_one := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, one_rightElement]
    exact P.actRight_one
  right_assoc := by
    change P.X ◁ μ[B] ≫ _ = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, mul_rightElement_eq]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [P.right_assoc, associator_inv_naturality_right_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc]
  middle_assoc := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, P.middle_assoc, ← whisker_exchange_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_right_assoc, whisker_exchange_assoc]

variable (P : Bimod (Mon.mk F.obj) (Mon.mk G.obj))

/-- The left action respects the outer action of `A`. -/
theorem actLeft_pairLeftFst :
    A ◁ P.actLeft ≫ (pairBimod P).actLeft =
      pairLeftFst (labelBimod F) (pairBimod P) ≫ P.actLeft := by
  change A ◁ P.actLeft ≫ leftElement F ▷ P.X ≫ P.actLeft =
    ((α_ A F.obj P.X).inv ≫ F.bimodule.actLeft ▷ P.X) ≫ P.actLeft
  rw [← leftElement_mul, comp_whiskerRight, Category.assoc, Category.assoc, P.left_assoc,
    whisker_exchange_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- The left action respects the outer action of `B`. -/
theorem actLeft_pairRightSnd :
    P.actLeft ▷ B ≫ (pairBimod P).actRight =
      pairRightSnd (labelBimod F) (pairBimod P) ≫ P.actLeft := by
  change P.actLeft ▷ B ≫ P.X ◁ rightElement G ≫ P.actRight =
    ((α_ F.obj P.X B).hom ≫ F.obj ◁ (P.X ◁ rightElement G ≫ P.actRight)) ≫ P.actLeft
  rw [← whisker_exchange_assoc, P.middle_assoc, associator_naturality_right_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

/-- The right action respects the outer action of `A`. -/
theorem actRight_pairLeftFst :
    A ◁ P.actRight ≫ (pairBimod P).actLeft =
      pairLeftFst (pairBimod P) (labelBimod G) ≫ P.actRight := by
  change A ◁ P.actRight ≫ leftElement F ▷ P.X ≫ P.actLeft =
    ((α_ A P.X G.obj).inv ≫ (leftElement F ▷ P.X ≫ P.actLeft) ▷ G.obj) ≫ P.actRight
  rw [comp_whiskerRight, Category.assoc, Category.assoc, P.middle_assoc,
    whisker_exchange_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc]

/-- The right action respects the outer action of `B`. -/
theorem actRight_pairRightSnd :
    P.actRight ▷ B ≫ (pairBimod P).actRight =
      pairRightSnd (pairBimod P) (labelBimod G) ≫ P.actRight := by
  change P.actRight ▷ B ≫ P.X ◁ rightElement G ≫ P.actRight =
    ((α_ P.X G.obj B).hom ≫ P.X ◁ G.bimodule.actRight) ≫ P.actRight
  rw [← mul_rightElement, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    P.right_assoc, ← whisker_exchange_assoc, associator_inv_naturality_right_assoc,
    Iso.hom_inv_id_assoc]

variable {P}

/-- The left action of a bimodule over `(A, B)` is balanced. -/
theorem actLeft_balanced
    (hB : P.X ◁ rightElement G ≫ P.actRight =
      (β_ P.X B).hom ≫ rightElement F ▷ P.X ≫ P.actLeft) :
    IsBalancedOverPair (labelBimod F) (pairBimod P) P.actLeft := by
  constructor
  · change ((α_ A F.obj P.X).inv ≫ F.bimodule.actLeft ▷ P.X) ≫ P.actLeft =
      ((α_ A F.obj P.X).inv ≫ (β_ A F.obj).hom ▷ P.X ≫ (α_ F.obj A P.X).hom ≫
        F.obj ◁ (leftElement F ▷ P.X ≫ P.actLeft)) ≫ P.actLeft
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← braiding_leftElement_mul F, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      Category.assoc, P.left_assoc, associator_naturality_middle_assoc]
  · change ((α_ F.obj P.X B).hom ≫ F.obj ◁ (β_ P.X B).hom ≫ (α_ F.obj B P.X).inv ≫
        F.bimodule.actRight ▷ P.X) ≫ P.actLeft =
      ((α_ F.obj P.X B).hom ≫ F.obj ◁ (P.X ◁ rightElement G ≫ P.actRight)) ≫ P.actLeft
    rw [hB]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← mul_rightElement F, comp_whiskerRight, Category.assoc, P.left_assoc,
      associator_naturality_middle_assoc, Iso.inv_hom_id_assoc]

/-- The right action of a bimodule over `(A, B)` is balanced. -/
theorem actRight_balanced
    (hA : leftElement F ▷ P.X ≫ P.actLeft =
      (β_ A P.X).hom ≫ P.X ◁ leftElement G ≫ P.actRight) :
    IsBalancedOverPair (pairBimod P) (labelBimod G) P.actRight := by
  constructor
  · change ((α_ A P.X G.obj).inv ≫ (leftElement F ▷ P.X ≫ P.actLeft) ▷ G.obj) ≫ P.actRight =
      ((α_ A P.X G.obj).inv ≫ (β_ A P.X).hom ▷ G.obj ≫ (α_ P.X A G.obj).hom ≫
        P.X ◁ G.bimodule.actLeft) ≫ P.actRight
    rw [hA]
    simp only [Category.assoc, comp_whiskerRight]
    rw [← leftElement_mul G, MonoidalCategory.whiskerLeft_comp, Category.assoc, P.right_assoc,
      associator_inv_naturality_middle_assoc, Iso.hom_inv_id_assoc]
  · change ((α_ P.X G.obj B).hom ≫ P.X ◁ (β_ G.obj B).hom ≫ (α_ P.X B G.obj).inv ≫
        (P.X ◁ rightElement G ≫ P.actRight) ▷ G.obj) ≫ P.actRight =
      ((α_ P.X G.obj B).hom ≫ P.X ◁ G.bimodule.actRight) ≫ P.actRight
    simp only [Category.assoc, comp_whiskerRight]
    rw [← braiding_rightElement_mul G, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, P.right_assoc,
      associator_inv_naturality_middle_assoc]

end

open BimodulesOverPair

variable [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  [RightRigidCategory E] [PivotalCategoryB E]

/-- The algebra of bimodules over the pair of a label, as a monoid object. -/
noncomputable abbrev labelMon (F : WallLabel A B) : Mon (BimodulesOverPair hA hB) :=
  @Mon.mk (BimodulesOverPair hA hB) _ _ (labelObj hA hB F.algebra) (labelMonObj hA hB F.algebra)

variable {F G : WallLabel A B} (P : Bimod F.mon G.mon) (hP : WallLabel.isBimoduleOver F G P)

/-- The left action in bimodules over the pair. -/
noncomputable def labelActLeft :
    tensor hA hB (labelBimod F.algebra) (pairBimod P) ⟶ pairBimod P :=
  BimodulesOverPair.lift hA hB (labelBimod F.algebra) (pairBimod P) (Z := pairBimod P) P.actLeft
    (actLeft_balanced hP.2) (actLeft_pairLeftFst P) (actLeft_pairRightSnd P)

/-- The right action in bimodules over the pair. -/
noncomputable def labelActRight :
    tensor hA hB (pairBimod P) (labelBimod G.algebra) ⟶ pairBimod P :=
  BimodulesOverPair.lift hA hB (pairBimod P) (labelBimod G.algebra) (Z := pairBimod P) P.actRight
    (actRight_balanced hP.1) (actRight_pairLeftFst P) (actRight_pairRightSnd P)

/-- The left action restricts to that of the bimodule. -/
theorem proj_labelActLeft :
    proj hA hB (labelBimod F.algebra) (pairBimod P) ≫ (labelActLeft hA hB P hP).hom = P.actLeft :=
  proj_lift hA hB _ _ _ (actLeft_balanced hP.2) _ _

/-- The right action restricts to that of the bimodule. -/
theorem proj_labelActRight :
    proj hA hB (pairBimod P) (labelBimod G.algebra) ≫ (labelActRight hA hB P hP).hom =
      P.actRight :=
  proj_lift hA hB _ _ _ (actRight_balanced hP.1) _ _

/-- The unit of the first label acts as the identity. -/
theorem labelUnit_labelActLeft :
    tensorMap hA hB (labelUnit F.algebra) (𝟙 (pairBimod P)) ≫ labelActLeft hA hB P hP =
      (leftUnitIso hA hB (pairBimod P)).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (pairUnit A B) (pairBimod P)), Bimod.comp_hom',
    proj_tensorMap_assoc, proj_labelActLeft, proj_leftUnitIso, Bimod.id_hom', tensorHom_id]
  have hbal : IsBalancedOverPair (pairUnit A B) (pairBimod P)
      ((labelUnit F.algebra).hom ▷ P.X ≫ P.actLeft) := by
    obtain ⟨hl, hr⟩ :=
      tensorHom_proj_balanced hA hB (labelUnit F.algebra) (𝟙 (pairBimod P))
    constructor
    · have := congrArg (· ≫ (labelActLeft hA hB P hP).hom) hl
      simpa [proj_labelActLeft] using this
    · have := congrArg (· ≫ (labelActLeft hA hB P hP).hom) hr
      simpa [proj_labelActLeft] using this
  rw [← pairUnitAct_generates (pairBimod P) _ hbal, ← comp_whiskerRight_assoc,
    pairUnitElement_labelUnit]
  have h1 : η[F.algebra.obj] ▷ P.X ≫ P.actLeft = (λ_ P.X).hom := P.one_actLeft
  rw [h1, Iso.inv_hom_id, Category.comp_id]

/-- The unit of the second label acts as the identity. -/
theorem labelUnit_labelActRight :
    tensorMap hA hB (𝟙 (pairBimod P)) (labelUnit G.algebra) ≫ labelActRight hA hB P hP =
      (rightUnitIso hA hB (pairBimod P)).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (pairBimod P) (pairUnit A B)), Bimod.comp_hom',
    proj_tensorMap_assoc, proj_labelActRight, proj_rightUnitIso, Bimod.id_hom', id_tensorHom]
  have hbal : IsBalancedOverPair (pairBimod P) (pairUnit A B)
      (P.X ◁ (labelUnit G.algebra).hom ≫ P.actRight) := by
    obtain ⟨hl, hr⟩ :=
      tensorHom_proj_balanced hA hB (𝟙 (pairBimod P)) (labelUnit G.algebra)
    constructor
    · have := congrArg (· ≫ (labelActRight hA hB P hP).hom) hl
      simpa [proj_labelActRight] using this
    · have := congrArg (· ≫ (labelActRight hA hB P hP).hom) hr
      simpa [proj_labelActRight] using this
  rw [← actPairUnit_generates (pairBimod P) _ hbal, ← whiskerLeft_comp_assoc,
    pairUnitElement_labelUnit]
  have h1 : P.X ◁ η[G.algebra.obj] ≫ P.actRight = (ρ_ P.X).hom := P.actRight_one
  rw [h1, Iso.inv_hom_id, Category.comp_id]

/-- A bimodule over `(A, B)` between labels, as a bimodule between their algebras of bimodules
over the pair. -/
noncomputable def labelBimodule : Bimod (labelMon hA hB F) (labelMon hA hB G) where
  X := pairBimod P
  actLeft := labelActLeft hA hB P hP
  actRight := labelActRight hA hB P hP
  one_actLeft := labelUnit_labelActLeft hA hB P hP
  left_assoc := by
    change tensorMap hA hB (labelMul hA hB F.algebra) (𝟙 (pairBimod P)) ≫ _ =
      (assocIso hA hB (labelBimod F.algebra) (labelBimod F.algebra) (pairBimod P)).hom ≫
        tensorMap hA hB (𝟙 (labelBimod F.algebra)) (labelActLeft hA hB P hP) ≫ _
    apply Bimod.hom_ext
    rw [← cancel_epi (proj hA hB (tensor hA hB (labelBimod F.algebra) (labelBimod F.algebra))
        (pairBimod P)),
      ← cancel_epi (proj hA hB (labelBimod F.algebra) (labelBimod F.algebra) ▷ (pairBimod P).X)]
    rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, proj_labelActLeft, Bimod.id_hom', Bimod.id_hom',
      tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
      proj_labelMul, proj_labelActLeft]
    exact P.left_assoc
  actRight_one := labelUnit_labelActRight hA hB P hP
  right_assoc := by
    change tensorMap hA hB (𝟙 (pairBimod P)) (labelMul hA hB G.algebra) ≫ _ =
      (assocIso hA hB (pairBimod P) (labelBimod G.algebra) (labelBimod G.algebra)).inv ≫
        tensorMap hA hB (labelActRight hA hB P hP) (𝟙 (labelBimod G.algebra)) ≫ _
    rw [Iso.eq_inv_comp]
    apply Bimod.hom_ext
    rw [← cancel_epi (proj hA hB (tensor hA hB (pairBimod P) (labelBimod G.algebra))
        (labelBimod G.algebra)),
      ← cancel_epi (proj hA hB (pairBimod P) (labelBimod G.algebra) ▷ (labelBimod G.algebra).X)]
    rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, proj_labelActRight, Bimod.id_hom', Bimod.id_hom',
      tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
      proj_labelMul, proj_labelActRight]
    exact (Iso.eq_inv_comp _).1 P.right_assoc
  middle_assoc := by
    change tensorMap hA hB (labelActLeft hA hB P hP) (𝟙 (labelBimod G.algebra)) ≫ _ =
      (assocIso hA hB (labelBimod F.algebra) (pairBimod P) (labelBimod G.algebra)).hom ≫
        tensorMap hA hB (𝟙 (labelBimod F.algebra)) (labelActRight hA hB P hP) ≫ _
    apply Bimod.hom_ext
    rw [← cancel_epi (proj hA hB (tensor hA hB (labelBimod F.algebra) (pairBimod P))
        (labelBimod G.algebra)),
      ← cancel_epi (proj hA hB (labelBimod F.algebra) (pairBimod P) ▷ (labelBimod G.algebra).X)]
    rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc,
      proj_tensorMap_assoc, proj_tensorMap_assoc, proj_labelActLeft, proj_labelActRight,
      Bimod.id_hom', Bimod.id_hom', tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc,
      ← whiskerLeft_comp_assoc, proj_labelActLeft, proj_labelActRight]
    exact P.middle_assoc

end DefectTQFT.Walls
