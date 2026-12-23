/-
The product of invariants along two quantum moment maps.
-/
import Canon.CategoryTheory.Monoidal.AlgebraObject.HamiltonianReduction
import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.CoendAlgebra.Closed

/-!
# The product of invariants along quantum moment maps

Let `φ : F ⟶ B` and `ψ : F ⟶ C` be quantum moment maps of a coend algebra.  On `B ⊗_F C` the
right action through `ψ` is the left action through `φ` after the field goal, so every invariant
is balanced, every invariant is the value on the class of the units of exactly one endomorphism
of the bimodule, and any two invariants have exactly one product.  When `C` is the braided
opposite of an algebra `D`, the product of the classes of two elements of `B ⊗ D` is the class of
their product in the braided tensor product of `B` and `D`.

* `CategoryTheory.BraidedCategory.CoendAlgebra.actRight_eq_fieldGoal_actLeft`: the two actions.
* `CategoryTheory.BraidedCategory.CoendAlgebra.existsUnique_isInvariantProduct`: the product.
* `CategoryTheory.BraidedCategory.CoendAlgebra.isInvariantProduct_relTensorCls`: its formula.
* `CategoryTheory.BraidedCategory.CoendAlgebra.crossedMul_braidedOpposite`: with the braided
  opposite of `D` it is the product of the braided tensor product of `B` and `D`.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace CategoryTheory.BraidedCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The field goal is natural in the strand which moves. -/
theorem fieldGoal_natural {Z Z' : A} (g : Z ⟶ Z') (X : A) [HasRightDual X] :
    g ▷ ((Xᘁ : A) ⊗ X) ≫ fieldGoal Z' X = fieldGoal Z X ≫ ((Xᘁ : A) ⊗ X) ◁ g := by
  simp only [fieldGoal, Category.assoc]
  rw [← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_inv_naturality_left, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc]

/-- The field goal of a product moves one factor after the other. -/
theorem fieldGoal_tensor (Y Z X : A) [HasRightDual X] :
    fieldGoal (Y ⊗ Z) X = (α_ Y Z ((Xᘁ : A) ⊗ X)).hom ≫ Y ◁ fieldGoal Z X ≫
      (α_ Y ((Xᘁ : A) ⊗ X) Z).inv ≫ fieldGoal Y X ▷ Z ≫ (α_ ((Xᘁ : A) ⊗ X) Y Z).hom := by
  calc _ = 𝟙 _ ⊗≫ Y ◁ (β_ Z (Xᘁ : A)).hom ▷ X ⊗≫
        ((β_ Y (Xᘁ : A)).hom ▷ (Z ⊗ X) ≫ ((Xᘁ : A) ⊗ Y) ◁ (β_ X Z).inv) ⊗≫
          (Xᘁ : A) ◁ (β_ X Y).inv ▷ Z ⊗≫ 𝟙 _ := by
        simp only [fieldGoal, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (β_ Z (Xᘁ : A)).hom ▷ X ⊗≫
        ((Y ⊗ (Xᘁ : A)) ◁ (β_ X Z).inv ≫ (β_ Y (Xᘁ : A)).hom ▷ (X ⊗ Z)) ⊗≫
          (Xᘁ : A) ◁ (β_ X Y).inv ▷ Z ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        simp only [fieldGoal]
        monoidal

/-- The field goal of the unit object is the coherence isomorphism. -/
theorem fieldGoal_unit (X : A) [HasRightDual X] :
    fieldGoal (𝟙_ A) X = (λ_ ((Xᘁ : A) ⊗ X)).hom ≫ (ρ_ ((Xᘁ : A) ⊗ X)).inv := by
  simp only [fieldGoal, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  monoidal

namespace CoendAlgebra

/-- A coend map, as a map into the algebra. -/
def leg (F : CoendAlgebra A) (V : A) [HasRightDual V] : (Vᘁ : A) ⊗ V ⟶ F.toMon.X :=
  F.ι V

variable [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (F : CoendAlgebra A) {B C : Mon A} (φ : F.toMon ⟶ B) (ψ : F.toMon ⟶ C)

/-- The class of an element of `B ⊗ C` in `B ⊗_F C`. -/
def relTensorCls : B.X ⊗ C.X ⟶ (Bimod.relTensor φ ψ).X :=
  coequalizer.π _ _

theorem relTensorCls_condition :
    (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ relTensorCls F φ ψ =
      (α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ) ≫ relTensorCls F φ ψ :=
  (coequalizer.condition _ _).trans (Category.assoc _ _ _)

instance : Epi (relTensorCls F φ ψ) :=
  ⟨fun _ _ w => coequalizer.hom_ext w⟩

theorem whiskerLeft_relTensorCls_actLeft :
    B.X ◁ relTensorCls F φ ψ ≫ (Bimod.relTensor φ ψ).actLeft =
      (α_ _ _ _).inv ≫ μ ▷ C.X ≫ relTensorCls F φ ψ :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft _ _

theorem relTensorCls_whiskerRight_actRight :
    relTensorCls F φ ψ ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight =
      (α_ _ _ _).hom ≫ B.X ◁ μ ≫ relTensorCls F φ ψ :=
  Bimod.TensorBimod.π_tensor_id_actRight _ _

/-- Along quantum moment maps the right action of a component of `F` on `B ⊗_F C` is its left
action after the field goal. -/
theorem actRight_eq_fieldGoal_actLeft (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) (V : A) [HasRightDual V] :
    (Bimod.relTensor φ ψ).X ◁ (leg F V ≫ ψ.hom) ≫ (Bimod.relTensor φ ψ).actRight =
      fieldGoal (Bimod.relTensor φ ψ).X V ≫
        (leg F V ≫ φ.hom) ▷ (Bimod.relTensor φ ψ).X ≫ (Bimod.relTensor φ ψ).actLeft := by
  refine (cancel_epi ((tensorRight ((Vᘁ : A) ⊗ V)).map (relTensorCls F φ ψ))).1 ?_
  change relTensorCls F φ ψ ▷ _ ≫ _ = relTensorCls F φ ψ ▷ _ ≫ _
  have hbal : B.X ◁ ((leg F V ≫ ψ.hom) ▷ C.X ≫ μ) ≫ relTensorCls F φ ψ =
      (α_ _ _ _).inv ≫ (B.X ◁ (leg F V ≫ φ.hom) ≫ μ) ▷ C.X ≫ relTensorCls F φ ψ := by
    have h := (relTensorCls_condition F φ ψ).symm
    rw [← Iso.eq_inv_comp] at h
    change B.X ◁ (ψ.hom ▷ C.X ≫ μ) ≫ relTensorCls F φ ψ = _ at h
    rw [comp_whiskerRight, Category.assoc, whiskerLeft_comp, Category.assoc, h,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      ← whiskerLeft_comp_assoc]
  rw [← whisker_exchange_assoc, relTensorCls_whiskerRight_actRight, tensor_whiskerLeft,
    reassoc_of% fieldGoal_natural (relTensorCls F φ ψ) V, whisker_exchange_assoc,
    whiskerLeft_relTensorCls_actLeft, fieldGoal_tensor]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerRight_tensor,
    Iso.hom_inv_id_assoc]
  have hψV : C.X ◁ (leg F V ≫ ψ.hom) ≫ μ =
      fieldGoal C.X V ≫ (leg F V ≫ ψ.hom) ▷ C.X ≫ μ := hψ.2.2 V
  have hφV : B.X ◁ (leg F V ≫ φ.hom) ≫ μ =
      fieldGoal B.X V ≫ (leg F V ≫ φ.hom) ▷ B.X ≫ μ := hφ.2.2 V
  rw [← whiskerLeft_comp_assoc, hψV, whiskerLeft_comp, Category.assoc, hbal, hφV]
  simp only [comp_whiskerRight, Category.assoc]

/-- An invariant of `B ⊗_F C` is balanced: acting through `φ` on the left and through `ψ` on the
right agree. -/
theorem actLeft_invariant (hφ : F.IsQuantumMomentMap φ.hom) (hψ : F.IsQuantumMomentMap ψ.hom)
    (g : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X) :
    (ρ_ F.toMon.X).inv ≫ F.toMon.X ◁ g ≫ φ.hom ▷ (Bimod.relTensor φ ψ).X ≫
        (Bimod.relTensor φ ψ).actLeft =
      (λ_ F.toMon.X).inv ≫ g ▷ F.toMon.X ≫ (Bimod.relTensor φ ψ).X ◁ ψ.hom ≫
        (Bimod.relTensor φ ψ).actRight := by
  refine F.hom_ext fun V _ => ?_
  have hr : (λ_ ((Vᘁ : A) ⊗ V)).inv ≫ g ▷ _ ≫ (Bimod.relTensor φ ψ).X ◁ (leg F V ≫ ψ.hom) ≫
      (Bimod.relTensor φ ψ).actRight = (ρ_ _).inv ≫ ((Vᘁ : A) ⊗ V) ◁ g ≫
        (leg F V ≫ φ.hom) ▷ (Bimod.relTensor φ ψ).X ≫ (Bimod.relTensor φ ψ).actLeft := by
    rw [actRight_eq_fieldGoal_actLeft F φ ψ hφ hψ V, reassoc_of% fieldGoal_natural g V,
      fieldGoal_unit, Category.assoc, Iso.inv_hom_id_assoc]
  change leg F V ≫ (ρ_ F.toMon.X).inv ≫ F.toMon.X ◁ g ≫ _ =
    leg F V ≫ (λ_ F.toMon.X).inv ≫ g ▷ F.toMon.X ≫ _
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, whisker_exchange_assoc g (leg F V)]
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  exact hr.symm

/-- The map `b ⊗ c ↦ b g c` out of `B ⊗ C` for an invariant `g`. -/
def sandwich (g : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X) : B.X ⊗ C.X ⟶ (Bimod.relTensor φ ψ).X :=
  B.X ◁ ((λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight) ≫
    (Bimod.relTensor φ ψ).actLeft

/-- An endomorphism of the bimodule takes `b ⊗ c` to `b g c`, where `g` is its value on the
class of the units. -/
theorem relTensorCls_hom (e : Bimod.relTensor φ ψ ⟶ Bimod.relTensor φ ψ) :
    relTensorCls F φ ψ ≫ e.hom = sandwich F φ ψ (Bimod.relTensorOne φ ψ ≫ e.hom) := by
  have hone : Bimod.relTensorOne φ ψ = (λ_ (𝟙_ A)).inv ≫ (η[B.X] ⊗ₘ η[C.X]) ≫
      relTensorCls F φ ψ := rfl
  have h₁ : relTensorCls F φ ψ = sandwich F φ ψ (Bimod.relTensorOne φ ψ) := by
    rw [sandwich, hone, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      relTensorCls_whiskerRight_actRight, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, MonObj.one_mul,
      associator_naturality_left_assoc]
    simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_relTensorCls_actLeft]
    have hm : (B.X ◁ η[B.X]) ▷ C.X ≫ μ[B.X] ▷ C.X = (ρ_ B.X).hom ▷ C.X := by
      rw [← comp_whiskerRight, MonObj.mul_one]
    rw [← whiskerLeft_comp_assoc B.X (η[B.X] ▷ _), ← whisker_exchange, whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, reassoc_of% hm]
    monoidal
  conv_lhs => rw [h₁]
  simp only [sandwich, Category.assoc, e.left_act_hom, comp_whiskerRight]
  rw [← whiskerLeft_comp_assoc, Category.assoc, Category.assoc, e.right_act_hom]

/-- The map `b ⊗ c ↦ b g c` respects the balancing. -/
theorem sandwich_condition (hφ : F.IsQuantumMomentMap φ.hom) (hψ : F.IsQuantumMomentMap ψ.hom)
    (g : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X) :
    (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ sandwich F φ ψ g =
      (α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ) ≫ sandwich F φ ψ g := by
  have hin : F.toMon.X ◁ ((λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight) ≫
        φ.hom ▷ (Bimod.relTensor φ ψ).X ≫ (Bimod.relTensor φ ψ).actLeft =
      (ψ.hom ▷ C.X ≫ μ) ≫ (λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight := by
    have h := congrArg (fun t => t ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight)
      (actLeft_invariant F φ ψ hφ hψ g)
    simp only [comp_whiskerRight, Category.assoc, (Bimod.relTensor φ ψ).middle_assoc] at h
    rw [associator_naturality_left_assoc, associator_naturality_middle_assoc] at h
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc g (ψ.hom ▷ C.X ≫ μ),
      whiskerLeft_comp_assoc (Bimod.relTensor φ ψ).X, (Bimod.relTensor φ ψ).right_assoc,
      associator_inv_naturality_middle_assoc]
    rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      whisker_exchange_assoc φ.hom (Bimod.relTensor φ ψ).actRight]
    refine Eq.trans ?_ (h.trans ?_)
    · monoidal
    · monoidal
  change (B.X ◁ φ.hom ≫ μ) ▷ C.X ≫ B.X ◁ ((λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight) ≫
      (Bimod.relTensor φ ψ).actLeft =
    (α_ _ _ _).hom ≫ B.X ◁ (ψ.hom ▷ C.X ≫ μ) ≫
      B.X ◁ ((λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight) ≫
        (Bimod.relTensor φ ψ).actLeft
  rw [← whisker_exchange_assoc, comp_whiskerRight, Category.assoc, (Bimod.relTensor φ ψ).left_assoc,
    associator_naturality_middle_assoc, tensor_whiskerLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  rw [Category.assoc, hin]
  simp only [whiskerLeft_comp, Category.assoc]

/-- Every invariant is the value on the class of the units of exactly one endomorphism of the
bimodule `B ⊗_F C`. -/
theorem existsUnique_relTensorOne_hom (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) (g : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X) :
    ∃! e : Bimod.relTensor φ ψ ⟶ Bimod.relTensor φ ψ, Bimod.relTensorOne φ ψ ≫ e.hom = g := by
  let E : (Bimod.relTensor φ ψ).X ⟶ (Bimod.relTensor φ ψ).X := coequalizer.desc (sandwich F φ ψ g)
    ((sandwich_condition F φ ψ hφ hψ g).trans (Category.assoc _ _ _).symm)
  have hE : relTensorCls F φ ψ ≫ E = sandwich F φ ψ g := coequalizer.π_desc _ _
  have hC : μ ≫ (λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight =
      ((λ_ C.X).inv ≫ g ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight) ▷ C.X ≫
        (Bimod.relTensor φ ψ).actRight := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (Bimod.relTensor φ ψ).right_assoc,
      associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    monoidal
  have hl : (Bimod.relTensor φ ψ).actLeft ≫ E = B.X ◁ E ≫ (Bimod.relTensor φ ψ).actLeft := by
    refine (cancel_epi ((tensorLeft B.X).map (relTensorCls F φ ψ))).1 ?_
    change B.X ◁ relTensorCls F φ ψ ≫ _ = B.X ◁ relTensorCls F φ ψ ≫ _
    rw [reassoc_of% whiskerLeft_relTensorCls_actLeft F φ ψ, hE, ← whiskerLeft_comp_assoc, hE]
    change (α_ _ _ _).inv ≫ μ ▷ C.X ≫ B.X ◁ _ ≫ (Bimod.relTensor φ ψ).actLeft =
      B.X ◁ (B.X ◁ _ ≫ (Bimod.relTensor φ ψ).actLeft) ≫ (Bimod.relTensor φ ψ).actLeft
    rw [← whisker_exchange_assoc, (Bimod.relTensor φ ψ).left_assoc, tensor_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  have hr : (Bimod.relTensor φ ψ).actRight ≫ E = E ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight := by
    refine (cancel_epi ((tensorRight C.X).map (relTensorCls F φ ψ))).1 ?_
    change relTensorCls F φ ψ ▷ C.X ≫ _ = relTensorCls F φ ψ ▷ C.X ≫ _
    rw [reassoc_of% relTensorCls_whiskerRight_actRight F φ ψ, hE, ← comp_whiskerRight_assoc, hE]
    change (α_ _ _ _).hom ≫ B.X ◁ μ ≫ B.X ◁ _ ≫ (Bimod.relTensor φ ψ).actLeft =
      (B.X ◁ _ ≫ (Bimod.relTensor φ ψ).actLeft) ▷ C.X ≫ (Bimod.relTensor φ ψ).actRight
    rw [← whiskerLeft_comp_assoc, hC]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [(Bimod.relTensor φ ψ).middle_assoc]
    simp only [associator_naturality_middle_assoc]
  refine ⟨⟨E, hl, hr⟩, ?_, fun e he => ?_⟩
  · change ((λ_ (𝟙_ A)).inv ≫ (η[B.X] ⊗ₘ η[C.X]) ≫ relTensorCls F φ ψ) ≫ E = g
    rw [Category.assoc, Category.assoc, hE, sandwich, MonoidalCategory.tensorHom_def',
      Category.assoc, ← whisker_exchange_assoc, (Bimod.relTensor φ ψ).one_actLeft]
    simp only [leftUnitor_naturality, leftUnitor_naturality_assoc,
      Iso.inv_hom_id_assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, (Bimod.relTensor φ ψ).actRight_one,
      rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  · refine Bimod.hom_ext _ _ ((cancel_epi (relTensorCls F φ ψ)).1 ?_)
    rw [relTensorCls_hom, he]
    exact hE.symm

/-- Along quantum moment maps any two invariants have exactly one product. -/
theorem existsUnique_isInvariantProduct (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) (f g : 𝟙_ A ⟶ (Bimod.relTensor φ ψ).X) :
    ∃! h, Bimod.IsInvariantProduct φ ψ f g h := by
  obtain ⟨e, he, hu⟩ := existsUnique_relTensorOne_hom F φ ψ hφ hψ g
  refine ⟨f ≫ e.hom, ⟨e, he, rfl⟩, ?_⟩
  rintro h ⟨e', he', rfl⟩
  rw [hu e' he']

/-- The product on `B ⊗ C` in which a factor from `C` passes to the far right by the inverse
braiding: `(b ⊗ c) (b' ⊗ c') = b b' ⊗ c' c`. -/
def crossedMul (B C : Mon A) : (B.X ⊗ C.X) ⊗ (B.X ⊗ C.X) ⟶ B.X ⊗ C.X :=
  (α_ B.X C.X (B.X ⊗ C.X)).hom ≫
    B.X ◁ ((β_ (B.X ⊗ C.X) C.X).inv ≫ (α_ B.X C.X C.X).hom ≫ B.X ◁ μ) ≫
      (α_ B.X B.X C.X).inv ≫ μ ▷ C.X

omit [HasCoequalizers A] [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- With `C` the braided opposite of `D`, this product is that of the braided tensor product of
`B` and `D`, in which a factor from `D` passes one from `B` by the inverse braiding. -/
theorem crossedMul_braidedOpposite (B D : Mon A) :
    crossedMul B (Mon.braidedOpposite D) =
      (α_ B.X D.X (B.X ⊗ D.X)).hom ≫ B.X ◁ ((α_ D.X B.X D.X).inv ≫ (β_ B.X D.X).inv ▷ D.X ≫
        (α_ B.X D.X D.X).hom ≫ B.X ◁ μ) ≫ (α_ B.X B.X D.X).inv ≫ μ ▷ D.X := by
  change (α_ B.X D.X (B.X ⊗ D.X)).hom ≫ B.X ◁ ((β_ (B.X ⊗ D.X) D.X).inv ≫
    (α_ B.X D.X D.X).hom ≫ B.X ◁ ((β_ D.X D.X).hom ≫ μ[D.X])) ≫ (α_ B.X B.X D.X).inv ≫ μ ▷ D.X = _
  simp [BraidedCategory.braiding_tensor_left_inv]

/-- The product of the classes of two elements of `B ⊗ C` is the class of their product. -/
theorem isInvariantProduct_relTensorCls (hφ : F.IsQuantumMomentMap φ.hom)
    (hψ : F.IsQuantumMomentMap ψ.hom) (f g : 𝟙_ A ⟶ B.X ⊗ C.X) :
    Bimod.IsInvariantProduct φ ψ (f ≫ relTensorCls F φ ψ) (g ≫ relTensorCls F φ ψ)
      (((λ_ (𝟙_ A)).inv ≫ (f ⊗ₘ g) ≫ crossedMul B C) ≫ relTensorCls F φ ψ) := by
  obtain ⟨e, he, -⟩ := existsUnique_relTensorOne_hom F φ ψ hφ hψ (g ≫ relTensorCls F φ ψ)
  refine ⟨e, he, ?_⟩
  have hg : (ρ_ C.X).inv ≫ C.X ◁ g ≫ (β_ (B.X ⊗ C.X) C.X).inv = (λ_ C.X).inv ≫ g ▷ C.X := by
    rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
    simp
  rw [Category.assoc, relTensorCls_hom, he, sandwich, comp_whiskerRight, Category.assoc,
    relTensorCls_whiskerRight_actRight, ← reassoc_of% hg]
  simp only [crossedMul, whiskerLeft_comp, Category.assoc, whiskerLeft_relTensorCls_actLeft,
    MonoidalCategory.tensorHom_def]
  simp only [unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]
  congr 1
  simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
  monoidal

end CoendAlgebra

end CategoryTheory.BraidedCategory

end
