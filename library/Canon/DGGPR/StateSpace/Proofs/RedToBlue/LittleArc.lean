import Canon.DGGPR.StateSpace.Proofs.Bichrome.Word
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.TurnCoupon
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.TurnsBlue

/-!
# A little arc turns blue

## Main results

* `DGGPR.turnsBlue_littleArc`: the little arc of a red cycle beside a projective strand turns into a
  coupon.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB
open Lyubashenko (bottomRow bottomArcs bottomLegs powPoint IsNonzeroIntegral)

noncomputable section

universe w v u

namespace DGGPR

open LabelColour

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Nontrivial C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]
  [Limits.HasBinaryBiproducts C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

omit [Nontrivial C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  [Limits.HasBinaryBiproducts C] in
/-- The morphism `Λ` beside a strand, from a morphism to the two ends of a little arc. -/
theorem comp_bottomLegs {A G : C} {f : A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A}
    (hf : f ≫ TensorCat.toRightCoendLeg i G ▷ A = (λ_ A).inv ≫ Λ ▷ A) :
    (f : A ⟶ obj (bottomRow 1 (fun _ => G) A)) ≫ bottomLegs i 1 (fun _ => G) A =
      (λ_ A).inv ≫ powPoint Λ 1 ▷ A := by
  calc
    _ = (f ≫ TensorCat.toRightCoendLeg i G ▷ A) ≫ F ◁ (λ_ A).inv ≫ (α_ F (𝟙_ C) A).inv := by
      rw [Category.assoc, ← tensorHom_def_assoc]
      rfl
    _ = (λ_ A).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (Λ ⊗ₘ 𝟙 (𝟙_ C))) ▷ A := by
      rw [hf]
      monoidal

/-- **A little arc turns blue** beside a projective strand. -/
theorem turnsBlue_littleArc (hθ : TensorCat.IsRibbon θ) (hΛ : IsNonzeroIntegral hF Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) {A G : C} (hA : isProjective C A)
    {f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A}
    (hf : f ≫ TensorCat.toRightCoendLeg i G ▷ A = Λ ▷ A)
    {f' : obj (FreeMonoidalCategory.unit.tensor (.of ((blue A : LabelColour (Fin 2) C), true))) ⟶
      obj ((cyclePair (red C 0)).tensor (.of (blue A, true)))}
    (hf' : f'.app ⟨![G, G]⟩ = f) :
    TurnsBlue k θ hF Λ t G A ![littleArc (.of (blue A, true)) (red C 0), .coupon _ _ f'] := by
  let B : Row (LabelColour (Fin 2) C) := .of (blue A, true)
  refine turnsBlue_of_isotopicB hθ hΛ ht hA ?_ (.id _) (.id .unit)
    (.struct (λ_ (bottomRow 1 (fun _ => red C 0) (blue A))).hom) ((λ_ (blue A)).inv ≫ f')
    ((congrArg (fun g : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A => ((λ_ A).inv ≫ g) ≫
      bottomLegs i 1 (fun _ => G) A) hf').trans (comp_bottomLegs (by rw [Category.assoc, hf])))
    ?_ ?_
  · have h : ∀ a, strandColours (![littleArc (.of (blue A, true)) (red C 0), .coupon _ _ f'] a) ⊆
        {red C 0, blue A} := by
      have ht : ∀ X Y : FreeMonoidalCategory (LabelColour (Fin 2) C × Bool),
          endColours (X ⊗ Y) = endColours X ∪ endColours Y := endColours_tensor
      have hu : endColours (𝟙_ (FreeMonoidalCategory (LabelColour (Fin 2) C × Bool))) = ∅ :=
        endColours_unit
      intro a W
      fin_cases a <;>
        simp [littleArc, nestedCup, dualRow, strandColours, ht, hu, endColours_of, or_comm]
    exact fun a z hz => (h a (colours_figure_subset_strandColours _ ⟨z, hz, rfl⟩)).imp_right
      fun h => ⟨A, h⟩
  · refine Row.isotopic ?_
    have key : ∀ {Q : Row (LabelColour (Fin 2) C)} (g : 𝟙_ (Row (LabelColour (Fin 2) C)) ⟶ Q),
        g ⊗ₘ 𝟙 B = 𝟙 _ ≫ (𝟙 _ ⊗ₘ ((λ_ B).inv ≫ (g ⊗ₘ 𝟙 B))) ≫ (λ_ _).hom := fun g => by simp
    exact key (Row.mk (nestedCup (.of (red C 0, false))))
  · let c : (blue A : LabelColour (Fin 2) C) ⟶ obj (bottomRow 1 (fun _ => red C 0) (blue A)) :=
      (λ_ (blue A)).inv ≫ f'
    have e : (FreeMonoidalCategory.project signedObj).map (λ_ (FreeMonoidalCategory.of
        ((blue A : LabelColour (Fin 2) C), true))).hom ≫ c ≫
          (FreeMonoidalCategory.project signedObj).map (𝟙 _) = f' :=
      (congrArg₂ (fun g h => g ≫ c ≫ h) (project_map_leftUnitor_hom _)
        (CategoryTheory.Functor.map_id _ _)).trans
          ((congrArg ((λ_ (blue A)).hom ≫ ·) (Category.comp_id c)).trans
            (Iso.hom_inv_id_assoc (λ_ (blue A)) f'))
    have h := e ▸ IsotopicB.coupon_struct (λ_ (FreeMonoidalCategory.of (blue A, true))).hom c (𝟙 _)
    exact (((IsotopicB.id_comp _).trans (.lambda_naturality _)).trans (((IsotopicB.refl _).comp
      ((IsotopicB.comp_id _).symm.trans ((IsotopicB.refl _).comp
        (IsotopicB.struct_id _).symm))).trans h)).symm

end DGGPR

end
