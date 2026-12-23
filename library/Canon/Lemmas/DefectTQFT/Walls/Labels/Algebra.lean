/-
Algebras over a pair as algebras of bimodules over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bilinear
import Canon.TensorCat.SurfaceDefects.BimodulesOverPair

/-!
# The algebra of bimodules of a label

The multiplication of an algebra over `(A, B)` is balanced over `(A, B)`, so it factors through
the product of bimodules over the pair and makes the algebra a monoid object there.

* `DefectTQFT.Walls.labelMonObj`: this monoid object.
* `DefectTQFT.Walls.proj_labelMul`, `DefectTQFT.Walls.pairUnitElement_labelUnit`:
  product and unit are those of the label.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}

section

variable [MonObj A] [MonObj B] (F : FrobeniusAlgebraOver A B)

/-- The multiplication of a label is balanced. -/
theorem label_mul_balanced :
    IsBalancedOverPair (labelBimod F) (labelBimod F) (μ[F.obj]) := by
  simp only [IsBalancedOverPair, pairLeftFst, pairLeftSnd, pairRightFst, pairRightSnd,
    Category.assoc]
  constructor
  · rw [F.actLeft_mul_braiding]
  · rw [F.actRight_mul_braiding, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc F.obj (β_ F.obj B).hom, Iso.hom_inv_id, whiskerLeft_id,
      Category.id_comp]

/-- The map `a ⊗ b ↦ a · 1 · b`. -/
def labelOne : A ⊗ B ⟶ F.obj :=
  A ◁ rightElement F ≫ F.bimodule.actLeft

/-- The map `a ⊗ b ↦ a · 1 · b` sends the product of the units to the unit. -/
theorem pairUnitElement_labelOne : pairUnitElement A B ≫ labelOne F = η[F.obj] := by
  simp only [pairUnitElement, labelOne, rightElement, MonoidalCategory.tensorHom_def',
    Category.assoc]
  rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc (𝟙_ E) η[B]]
  have h : η[B] ≫ (λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight = η[F.obj] := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, F.bimodule.actRight_one,
      rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  rw [h, F.bimodule.one_actLeft, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The map `a ⊗ b ↦ a · 1 · b` respects the action of `A`. -/
theorem labelOne_actLeft :
    (pairUnit A B).actLeft ≫ labelOne F = A ◁ labelOne F ≫ F.bimodule.actLeft := by
  change ((α_ A A B).inv ≫ μ[A] ▷ B) ≫ _ = _
  simp only [labelOne, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc, F.bimodule.mul_actLeft, associator_naturality_right_assoc,
    Iso.inv_hom_id_assoc]

/-- The map `a ⊗ b ↦ a · 1 · b` respects the action of `B`. -/
theorem labelOne_actRight :
    (pairUnit A B).actRight ≫ labelOne F = labelOne F ▷ B ≫ F.bimodule.actRight := by
  change ((α_ A B B).hom ≫ A ◁ μ[B]) ≫ _ = _
  have h : μ[B] ≫ rightElement F = rightElement F ▷ B ≫ F.bimodule.actRight := by
    simp only [rightElement, comp_whiskerRight, Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, F.bimodule.actRight_mul,
      associator_inv_naturality_left_assoc]
    monoidal
  simp only [labelOne, comp_whiskerRight, Category.assoc]
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, F.bimodule.actLeft_actRight,
    associator_naturality_middle_assoc]

end

variable [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}
  (F : FrobeniusAlgebraOver A B)

variable (hA hB) in
/-- A label as an object of the category of bimodules over the pair. -/
abbrev labelObj : BimodulesOverPair hA hB := labelBimod F

/-- The unit of a label as a map of bimodules. -/
def labelUnit : pairUnit A B ⟶ labelBimod F where
  hom := labelOne F
  left_act_hom := labelOne_actLeft F
  right_act_hom := labelOne_actRight F

variable (hA hB) in
/-- The product of a label as a map of bimodules. -/
noncomputable def labelMul : tensor hA hB (labelBimod F) (labelBimod F) ⟶ labelBimod F :=
  BimodulesOverPair.lift hA hB (labelBimod F) (labelBimod F) (Z := labelBimod F) μ[F.obj]
    (label_mul_balanced F) (F.actLeft_mul.trans (Category.assoc _ _ _).symm)
    (F.actRight_mul.trans (Category.assoc _ _ _).symm)

/-- The product restricts to that of the label. -/
theorem proj_labelMul :
    proj hA hB (labelBimod F) (labelBimod F) ≫ (labelMul hA hB F).hom = μ[F.obj] :=
  proj_lift hA hB _ _ _ (label_mul_balanced F) _ _

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The unit restricts to that of the label. -/
theorem pairUnitElement_labelUnit :
    pairUnitElement A B ≫ (labelUnit F).hom = η[F.obj] :=
  pairUnitElement_labelOne F

variable (hA hB) in
/-- The left unit law. -/
theorem labelUnit_mul :
    tensorMap hA hB (labelUnit F) (𝟙 (labelBimod F)) ≫ labelMul hA hB F =
      (leftUnitIso hA hB (labelBimod F)).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (pairUnit A B) (labelBimod F)), Bimod.comp_hom',
    proj_tensorMap_assoc, proj_labelMul, proj_leftUnitIso, Bimod.id_hom', tensorHom_id]
  have hbal : IsBalancedOverPair (pairUnit A B) (labelBimod F)
      ((labelUnit F).hom ▷ F.obj ≫ μ[F.obj]) := by
    obtain ⟨hl, hr⟩ := tensorHom_proj_balanced hA hB (labelUnit F) (𝟙 (labelBimod F))
    constructor
    · have := congrArg (· ≫ (labelMul hA hB F).hom) hl
      simpa [proj_labelMul] using this
    · have := congrArg (· ≫ (labelMul hA hB F).hom) hr
      simpa [proj_labelMul] using this
  rw [← pairUnitAct_generates (labelBimod F) _ hbal, ← comp_whiskerRight_assoc,
    pairUnitElement_labelUnit, MonObj.one_mul, Iso.inv_hom_id, Category.comp_id]

variable (hA hB) in
/-- The right unit law. -/
theorem mul_labelUnit :
    tensorMap hA hB (𝟙 (labelBimod F)) (labelUnit F) ≫ labelMul hA hB F =
      (rightUnitIso hA hB (labelBimod F)).hom := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (labelBimod F) (pairUnit A B)), Bimod.comp_hom',
    proj_tensorMap_assoc, proj_labelMul, proj_rightUnitIso, Bimod.id_hom', id_tensorHom]
  have hbal : IsBalancedOverPair (labelBimod F) (pairUnit A B)
      (F.obj ◁ (labelUnit F).hom ≫ μ[F.obj]) := by
    obtain ⟨hl, hr⟩ := tensorHom_proj_balanced hA hB (𝟙 (labelBimod F)) (labelUnit F)
    constructor
    · have := congrArg (· ≫ (labelMul hA hB F).hom) hl
      simpa [proj_labelMul] using this
    · have := congrArg (· ≫ (labelMul hA hB F).hom) hr
      simpa [proj_labelMul] using this
  rw [← actPairUnit_generates (labelBimod F) _ hbal, ← whiskerLeft_comp_assoc,
    pairUnitElement_labelUnit, MonObj.mul_one, Iso.inv_hom_id, Category.comp_id]

variable (hA hB) in
/-- Associativity. -/
theorem labelMul_assoc :
    tensorMap hA hB (labelMul hA hB F) (𝟙 (labelBimod F)) ≫ labelMul hA hB F =
      (assocIso hA hB (labelBimod F) (labelBimod F) (labelBimod F)).hom ≫
        tensorMap hA hB (𝟙 (labelBimod F)) (labelMul hA hB F) ≫ labelMul hA hB F := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (tensor hA hB (labelBimod F) (labelBimod F)) (labelBimod F)),
    ← cancel_epi (proj hA hB (labelBimod F) (labelBimod F) ▷ (labelBimod F).X)]
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom', proj_assocIso_assoc, proj_tensorMap_assoc,
      proj_tensorMap_assoc, proj_labelMul,
    Bimod.id_hom', tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc, proj_labelMul, MonObj.mul_assoc]

variable (hA hB) in
/-- The algebra of bimodules over the pair of a label. -/
@[instance_reducible]
noncomputable def labelMonObj : MonObj (labelObj hA hB F) where
  one := labelUnit F
  mul := labelMul hA hB F
  one_mul := labelUnit_mul hA hB F
  mul_one := mul_labelUnit hA hB F
  mul_assoc := labelMul_assoc hA hB F

end DefectTQFT.Walls
