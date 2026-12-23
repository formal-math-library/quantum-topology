/-
The bicategory of labels of domain walls between the phases of two commutative algebras.
-/
import Canon.TensorCat.SurfaceDefects.AlgebraOver
import Canon.TensorCat.SymmetricFrobenius
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The bicategory of domain-wall labels

For commutative algebras `A` and `B` of a braided pivotal category, the labels of the walls
between their phases are Δ-separable symmetric Frobenius algebras over `(A, B)`, the
line labels between two of them are bimodules over `(A, B)`, and lines fuse by the tensor product
over the algebra between them.

* `DefectTQFT.WallLabel A B`: the labels.
* `DefectTQFT.WallLabel.bicategory`: their bicategory, with composition inherited from the
  bicategory of algebras and bimodules.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E]

/-- The label of a domain wall between the phases of `A` and `B`: a Δ-separable symmetric
Frobenius algebra over `(A, B)`.

See more: kmrs-domain-walls-between p.20
Convention: as among the objects of the source's bicategory, the algebra may be zero. -/
structure WallLabel (A B : E) [MonObj A] [MonObj B] where
  /-- The algebra over `(A, B)`. -/
  algebra : FrobeniusAlgebraOver A B
  isDeltaSeparableSymmetric : IsDeltaSeparableSymmetric algebra.obj

namespace WallLabel

variable {A B : E} [MonObj A] [MonObj B]

/-- The algebra of a label as a monoid object. -/
abbrev mon (F : WallLabel A B) : Mon E :=
  Mon.mk F.algebra.obj

/-- The bimodules of two labels that are bimodules over `(A, B)`. -/
def isBimoduleOver (F G : WallLabel A B) : ObjectProperty (Bimod F.mon G.mon) := fun P =>
  F.algebra.IsBimoduleOver G.algebra
    { actLeft := P.actLeft
      actRight := P.actRight
      one_actLeft := P.one_actLeft
      mul_actLeft := P.left_assoc
      actRight_one := P.actRight_one
      actRight_mul := P.right_assoc
      actLeft_actRight := P.middle_assoc }

/-- A label is a bimodule over `(A, B)` over itself. -/
theorem isBimoduleOver_regular (F : WallLabel A B) :
    isBimoduleOver F F (Bimod.regular F.mon) := by
  obtain ⟨F, -⟩ := F
  constructor
  · change ((ρ_ A).inv ≫ A ◁ η[F.obj] ≫ F.bimodule.actLeft) ▷ F.obj ≫ μ[F.obj] =
      (β_ A F.obj).hom ≫ F.obj ◁ ((ρ_ A).inv ≫ A ◁ η[F.obj] ≫ F.bimodule.actLeft) ≫ μ[F.obj]
    have h1 : ((ρ_ A).inv ≫ A ◁ η[F.obj] ≫ F.bimodule.actLeft) ▷ F.obj ≫ μ[F.obj] =
        F.bimodule.actLeft := by
      have h := F.actLeft_mul
      rw [Iso.eq_inv_comp] at h
      simp only [comp_whiskerRight, Category.assoc]
      rw [← h, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        MonObj.one_mul]
      simp
    have h2 : (ρ_ (A ⊗ F.obj)).inv ≫ (A ⊗ F.obj) ◁ η[F.obj] ≫ F.bimodule.actLeft ▷ F.obj ≫
        μ[F.obj] = F.bimodule.actLeft := by
      rw [whisker_exchange_assoc, MonObj.mul_one, ← rightUnitor_inv_naturality_assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [h1]
    conv_lhs => rw [← h2, F.actLeft_mul_braiding]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← rightUnitor_inv_naturality_assoc]
    simp
  · change F.obj ◁ ((λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight) ≫ μ[F.obj] =
      (β_ F.obj B).hom ≫ ((λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight) ▷ F.obj ≫ μ[F.obj]
    have h1 : F.obj ◁ ((λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight) ≫ μ[F.obj] =
        F.bimodule.actRight := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [← (Iso.inv_comp_eq _).2 F.actRight_mul, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight_assoc, MonObj.mul_one]
      simp
    rw [h1]
    simp only [comp_whiskerRight, Category.assoc]
    rw [F.actRight_mul_braiding, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      MonObj.one_mul, leftUnitor_naturality]
    simp

variable [HasCoequalizers E] [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Bimodules over `(A, B)` are closed under the tensor product over the algebra between them. -/
theorem isBimoduleOver_tensor {F G H : WallLabel A B} {M : Bimod F.mon G.mon}
    {N : Bimod G.mon H.mon} (hM : isBimoduleOver F G M) (hN : isBimoduleOver G H N) :
    isBimoduleOver F H (M.tensorBimod N) := by
  obtain ⟨hMA, hMB⟩ := hM
  obtain ⟨hNA, hNB⟩ := hN
  dsimp only at hMA hMB hNA hNB
  let π : M.X ⊗ N.X ⟶ (M.tensorBimod N).X := coequalizer.π _ _
  have hc : M.actRight ▷ N.X ≫ π = (α_ _ _ _).hom ≫ M.X ◁ N.actLeft ≫ π :=
    (coequalizer.condition (M.actRight ▷ N.X) ((α_ _ _ _).hom ≫ M.X ◁ N.actLeft)).trans
      (Category.assoc _ _ _)
  have hl : F.mon.X ◁ π ≫ (M.tensorBimod N).actLeft =
      (α_ _ _ _).inv ≫ M.actLeft ▷ N.X ≫ π :=
    Bimod.TensorBimod.whiskerLeft_π_actLeft M N
  have hr : π ▷ H.mon.X ≫ (M.tensorBimod N).actRight =
      (α_ _ _ _).hom ≫ M.X ◁ N.actRight ≫ π :=
    Bimod.TensorBimod.π_tensor_id_actRight M N
  have : Epi (A ◁ π) := inferInstanceAs (Epi ((tensorLeft A).map (coequalizer.π _ _)))
  have : Epi (π ▷ B) := inferInstanceAs (Epi ((tensorRight B).map (coequalizer.π _ _)))
  constructor
  · refine (cancel_epi (A ◁ π)).1 ?_
    change A ◁ π ≫ ((ρ_ A).inv ≫ A ◁ η[F.algebra.obj] ≫ F.algebra.bimodule.actLeft) ▷
        (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft =
      A ◁ π ≫ (β_ A _).hom ≫ (M.tensorBimod N).X ◁
        ((ρ_ A).inv ≫ A ◁ η[H.algebra.obj] ≫ H.algebra.bimodule.actLeft) ≫
          (M.tensorBimod N).actRight
    generalize hf : (ρ_ A).inv ≫ A ◁ η[F.algebra.obj] ≫ F.algebra.bimodule.actLeft = f at hMA ⊢
    generalize hh : (ρ_ A).inv ≫ A ◁ η[H.algebra.obj] ≫ H.algebra.bimodule.actLeft = h at hNA ⊢
    generalize hg : (ρ_ A).inv ≫ A ◁ η[G.algebra.obj] ≫ G.algebra.bimodule.actLeft = g
      at hMA hNA
    rw [whisker_exchange_assoc, hl, BraidedCategory.braiding_naturality_right_assoc,
      ← whisker_exchange_assoc, hr, BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hMA,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, hc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hNA]
    simp
  · refine (cancel_epi (π ▷ B)).1 ?_
    change π ▷ B ≫ (M.tensorBimod N).X ◁
        ((λ_ B).inv ≫ η[H.algebra.obj] ▷ B ≫ H.algebra.bimodule.actRight) ≫
          (M.tensorBimod N).actRight =
      π ▷ B ≫ (β_ _ B).hom ≫ ((λ_ B).inv ≫ η[F.algebra.obj] ▷ B ≫ F.algebra.bimodule.actRight) ▷
        (M.tensorBimod N).X ≫ (M.tensorBimod N).actLeft
    generalize hf : (λ_ B).inv ≫ η[F.algebra.obj] ▷ B ≫ F.algebra.bimodule.actRight = f at hMB ⊢
    generalize hh : (λ_ B).inv ≫ η[H.algebra.obj] ▷ B ≫ H.algebra.bimodule.actRight = h at hNB ⊢
    generalize hg : (λ_ B).inv ≫ η[G.algebra.obj] ▷ B ≫ G.algebra.bimodule.actRight = g
      at hMB hNB
    rw [← whisker_exchange_assoc, hr, BraidedCategory.braiding_naturality_left_assoc,
      whisker_exchange_assoc, hl, BraidedCategory.braiding_tensor_left_hom]
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hNB,
      MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      ← (Iso.inv_comp_eq _).2 hc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, hMB]
    simp

attribute [local instance] Bimod.monBicategory in
/-- The bicategory of domain-wall labels: the lines between two labels are their bimodules over
`(A, B)`, with all morphisms of bimodules between them, they compose by the tensor product over
the algebra between them, and the identity of a label is the algebra over itself.

See more: kmrs-domain-walls-between p.20
Convention: composition is in diagrammatic order, and the tensor product is the chosen coequalizer of Mathlib's bicategory of bimodules. -/
instance bicategory : Bicategory (WallLabel A B) where
  Hom F G := (isBimoduleOver F G).FullSubcategory
  homCategory _ _ := inferInstance
  id F := ⟨Bimod.regular F.mon, isBimoduleOver_regular F⟩
  comp M N := ⟨M.obj.tensorBimod N.obj, isBimoduleOver_tensor M.property N.property⟩
  whiskerLeft M _ _ f := ObjectProperty.homMk (Bimod.whiskerLeft M.obj f.hom)
  whiskerRight f N := ObjectProperty.homMk (Bimod.whiskerRight f.hom N.obj)
  associator M N P := ObjectProperty.isoMk _ (Bimod.associatorBimod M.obj N.obj P.obj)
  leftUnitor M := ObjectProperty.isoMk _ (Bimod.leftUnitorBimod M.obj)
  rightUnitor M := ObjectProperty.isoMk _ (Bimod.rightUnitorBimod M.obj)
  whiskerLeft_id _ _ := ObjectProperty.hom_ext _ Bimod.whiskerLeft_id_bimod
  whiskerLeft_comp M _ _ _ f g :=
    ObjectProperty.hom_ext _ (Bimod.whiskerLeft_comp_bimod M.obj f.hom g.hom)
  id_whiskerLeft f := ObjectProperty.hom_ext _ (Bimod.id_whiskerLeft_bimod f.hom)
  comp_whiskerLeft M N _ _ f :=
    ObjectProperty.hom_ext _ (Bimod.comp_whiskerLeft_bimod M.obj N.obj f.hom)
  id_whiskerRight _ _ := ObjectProperty.hom_ext _ Bimod.id_whiskerRight_bimod
  comp_whiskerRight f g N :=
    ObjectProperty.hom_ext _ (Bimod.comp_whiskerRight_bimod f.hom g.hom N.obj)
  whiskerRight_id f := ObjectProperty.hom_ext _ (Bimod.whiskerRight_id_bimod f.hom)
  whiskerRight_comp f N P :=
    ObjectProperty.hom_ext _ (Bimod.whiskerRight_comp_bimod f.hom N.obj P.obj)
  whisker_assoc M _ _ f P :=
    ObjectProperty.hom_ext _ (Bimod.whisker_assoc_bimod M.obj f.hom P.obj)
  whisker_exchange f g := ObjectProperty.hom_ext _ (Bimod.whisker_exchange_bimod f.hom g.hom)
  pentagon M N P Q :=
    ObjectProperty.hom_ext _ (Bimod.pentagon_bimod M.obj N.obj P.obj Q.obj)
  triangle M N := ObjectProperty.hom_ext _ (Bimod.triangle_bimod M.obj N.obj)

end WallLabel

end DefectTQFT
