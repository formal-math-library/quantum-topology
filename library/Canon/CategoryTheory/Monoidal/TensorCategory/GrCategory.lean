/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/GradedObject/Monoidal.lean
  Copyright (c) 2024 Joël Riou. Authors: Joël Riou, Kim Morrison
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Canon.TensorCat.DeltaCategory
import Canon.GroupCohomology.Cocycle3OnProd
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Internal.Module


universe v u w

namespace groupCohomology

variable {G M : Type*} [CommGroup M]

/-- The cocycle identity for a map on triples with coefficients acted on by `G`, written
multiplicatively: for all `g₁ g₂ g₃ g₄`,
`f (g₁ g₂, g₃, g₄) * f (g₁, g₂, g₃ g₄) = f (g₁, g₂, g₃) * f (g₁, g₂ g₃, g₄) * g₁ • f (g₂, g₃, g₄)`.
It continues Mathlib's `groupCohomology.IsMulCocycle₁` and `groupCohomology.IsMulCocycle₂`, which
take the action as a bare `SMul` as well. For a group with the trivial action it is
`groupCohomology.IsMulCocycle₃OnProd`. -/
structure IsMulActionCocycle₃ [Mul G] [SMul G M] (f : G × G × G → M) : Prop where
  cocycle : ∀ g₁ g₂ g₃ g₄ : G, f (g₁ * g₂, g₃, g₄) * f (g₁, g₂, g₃ * g₄) =
    f (g₁, g₂, g₃) * f (g₁, g₂ * g₃, g₄) * g₁ • f (g₂, g₃, g₄)

/-- A 3-cocycle of a group is one for the trivial action. -/
theorem IsMulCocycle₃OnProd.fact_isMulActionCocycle₃ {G M : Type*} [Group G] [CommGroup M]
    {f : G × G × G → M} (hf : IsMulCocycle₃OnProd f) :
    Fact (letI := MulAction.compHom M (1 : G →* MulAut M); IsMulActionCocycle₃ f) :=
  ⟨letI := MulAction.compHom M (1 : G →* MulAut M); ⟨hf⟩⟩

def IsNormalized₃ [One G] (f : G × G × G → M) : Prop :=
  ∀ g : G, f (g, 1, 1) = 1 ∧ f (1, 1, g) = 1

end groupCohomology

namespace CategoryTheory

open MonoidalCategory TensorCat TensorCat.DeltaCategory

variable {G : Type u} {A : Type w} [Monoid G] [CommGroup A]

def MonoidalCategory.GrCategory (_ρ : G →* MulAut A) (_ω : G × G × G → A) : Type u :=
  DeltaCategory G A

namespace MonoidalCategory.GrCategory

variable (ρ : G →* MulAut A) (ω : G × G × G → A)

instance : Category.{w} (GrCategory ρ ω) := inferInstanceAs (Category (DeltaCategory G A))

instance instOfFactIsMulActionCocycle₃
    [hω : Fact (letI := MulAction.compHom A ρ; groupCohomology.IsMulActionCocycle₃ ω)] :
    MonoidalCategory (GrCategory ρ ω) where
  tensorObj X Y := of (DeltaCategory.as X * DeltaCategory.as Y)
  whiskerLeft X _ _ f := homMk (congrArg (DeltaCategory.as X * ·) (as_eq_of_hom f))
    (ρ (DeltaCategory.as X) (scalar f))
  whiskerRight f Y := homMk (congrArg (· * DeltaCategory.as Y) (as_eq_of_hom f)) (scalar f)
  tensorHom := fun {X₁ _ _ _} f g => homMk (congrArg₂ (· * ·) (as_eq_of_hom f) (as_eq_of_hom g))
    (scalar f * ρ (DeltaCategory.as X₁) (scalar g))
  tensorUnit := of 1
  associator X Y Z := ⟨homMk (mul_assoc _ _ _) (ω (X.as, Y.as, Z.as)),
    homMk (mul_assoc _ _ _).symm (ω (X.as, Y.as, Z.as))⁻¹, hom_ext (mul_inv_cancel _),
    hom_ext (inv_mul_cancel _)⟩
  leftUnitor X := ⟨homMk (one_mul _) (ω (1, 1, X.as))⁻¹, homMk (one_mul _).symm (ω (1, 1, X.as)),
    hom_ext (inv_mul_cancel _), hom_ext (mul_inv_cancel _)⟩
  rightUnitor X := ⟨homMk (mul_one _) (ω (X.as, 1, 1)), homMk (mul_one _).symm (ω (X.as, 1, 1))⁻¹,
    hom_ext (mul_inv_cancel _), hom_ext (inv_mul_cancel _)⟩
  tensorHom_def f g :=
    hom_ext (congrArg (fun x => scalar f * ρ x (scalar g)) (as_eq_of_hom f))
  id_tensorHom_id _ _ := hom_ext ((one_mul _).trans (map_one _))
  tensorHom_comp_tensorHom := fun {X₁ Y₁ _ _ _ _} f₁ f₂ g₁ g₂ => hom_ext <| by
    change scalar f₁ * ρ X₁.as (scalar f₂) * (scalar g₁ * ρ Y₁.as (scalar g₂)) =
      scalar f₁ * scalar g₁ * ρ X₁.as (scalar f₂ * scalar g₂)
    rw [← as_eq_of_hom f₁, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  whiskerLeft_id _ _ := hom_ext (map_one _)
  id_whiskerRight _ _ := hom_ext rfl
  associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => hom_ext <| by
    change scalar f₁ * ρ X₁.as (scalar f₂) * ρ (X₁.as * X₂.as) (scalar f₃) *
        ω (Y₁.as, Y₂.as, Y₃.as) =
      ω (X₁.as, X₂.as, X₃.as) * (scalar f₁ * ρ X₁.as (scalar f₂ * ρ X₂.as (scalar f₃)))
    rw [← as_eq_of_hom f₁, ← as_eq_of_hom f₂, ← as_eq_of_hom f₃]
    simp only [map_mul, MulAut.mul_apply, mul_comm, mul_left_comm]
  leftUnitor_naturality := fun {X Y} f => hom_ext <| by
    change ρ 1 (scalar f) * (ω (1, 1, Y.as))⁻¹ = (ω (1, 1, X.as))⁻¹ * scalar f
    rw [← as_eq_of_hom f, map_one, MulAut.one_apply, mul_comm]
  rightUnitor_naturality := fun {X Y} f => hom_ext <| by
    change scalar f * ω (Y.as, 1, 1) = ω (X.as, 1, 1) * scalar f
    rw [← as_eq_of_hom f, mul_comm]
  pentagon W X Y Z := by
    let _ : MulAction G A := MulAction.compHom A ρ
    exact hom_ext <| (mul_assoc _ _ _).symm.trans (hω.out.cocycle W.as X.as Y.as Z.as).symm
  triangle X Y := hom_ext <| by
    let _ : MulAction G A := MulAction.compHom A ρ
    have h : ω (X.as, 1, Y.as) * ω (X.as, 1, Y.as) =
        ω (X.as, 1, 1) * ω (X.as, 1, Y.as) * ρ X.as (ω (1, 1, Y.as)) := by
      have := hω.out.cocycle X.as 1 1 Y.as
      simp only [mul_one, one_mul] at this
      exact this
    change ω (X.as, 1, Y.as) * ρ X.as (ω (1, 1, Y.as))⁻¹ = ω (X.as, 1, 1)
    rw [map_inv, mul_inv_eq_iff_eq_mul]
    exact mul_right_cancel (h.trans (mul_right_comm _ _ _))

end MonoidalCategory.GrCategory

/-- The monoidal category `C_G^ω(A)` of a 3-cocycle `ω` of a group `G` with values in a commutative
group `A`: on the category with one object `δ_g` for each `g`, no morphisms between different
objects and `End δ_g = A`, the tensor product is `δ_g ⊗ δ_h = δ_{g h}` and the product of `A` on
morphisms, the unit object is `δ_1`, and the associator at `δ_g, δ_h, δ_m` is the element
`ω (g, h, m)`. As `ω` need not be normalised, the left and right unit constraints at `δ_g` are
`(ω (1, 1, g))⁻¹` and `ω (g, 1, 1)`.

See more: egno-tensor-categories p.45
See more: douglas-reutter-fusion-2-categories-4-manifolds p.40
Convention: the category is written as the Gr-category of the trivial action, and the unit constraints are the ones that an associator altered by a cocycle that is not normalised forces. -/
@[instance_reducible]
def TwistedMonoidGradedCategory {G : Type u} {A : Type w} [Group G] [CommGroup A]
    (ω : G × G × G → A) (hω : groupCohomology.IsMulCocycle₃OnProd ω) :
    MonoidalCategory (GrCategory (1 : G →* MulAut A) ω) :=
  letI := hω.fact_isMulActionCocycle₃
  inferInstance

section TwistedMonoidGradedVect

variable {k : Type u} [Field k]

namespace MonoidGradedVect

variable [DecidableEq G]

open GradedObject.Monoidal in
noncomputable def twist (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G) :
    GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj X Y) Z ⟶
      GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj X Y) Z :=
  fun j =>
  GradedObject.mapBifunctor₁₂BifunctorDesc (ρ₁₂ := ρ₁₂ (I := Additive G))
    (fun a b c h => (ω (a.toMul, b.toMul, c.toMul) : k) • ιTensorObj₃' X Y Z a b c j h)

omit [DecidableEq G] in
noncomputable def scaleIso (c : G → kˣ) (X : MonoidGradedVect k G) : X ≅ X where
  hom j := (c j.toMul : k) • 𝟙 (X j)
  inv j := (↑(c j.toMul)⁻¹ : k) • 𝟙 (X j)
  hom_inv_id := funext fun j => by
    change ((c j.toMul : k) • 𝟙 (X j)) ≫ ((↑(c j.toMul)⁻¹ : k) • 𝟙 (X j)) = 𝟙 (X j)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.mul_inv, one_smul]
  inv_hom_id := funext fun j => by
    change ((↑(c j.toMul)⁻¹ : k) • 𝟙 (X j)) ≫ ((c j.toMul : k) • 𝟙 (X j)) = 𝟙 (X j)
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.inv_mul, one_smul]



omit [DecidableEq G] in
open GradedObject.Monoidal in
@[reassoc]
private lemma ι_twist (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G) (a b c j : Additive G)
    (h : a + b + c = j) :
    ιTensorObj₃' X Y Z a b c j h ≫ twist ω X Y Z j =
      (ω (a.toMul, b.toMul, c.toMul) : k) • ιTensorObj₃' X Y Z a b c j h :=
  GradedObject.ι_mapBifunctor₁₂BifunctorDesc (ρ₁₂ := ρ₁₂ (I := Additive G)) _ _ _ _ h

open GradedObject.Monoidal in
private lemma twist_ext {X Y Z : MonoidGradedVect k G} {j : Additive G} {A : ModuleCat.{u} k}
    (f g : ((X ⊗ Y) ⊗ Z) j ⟶ A)
    (h : ∀ a b c (h : a + b + c = j),
      ιTensorObj₃' X Y Z a b c j h ≫ f = ιTensorObj₃' X Y Z a b c j h ≫ g) : f = g :=
  tensorObj₃'_ext f g h

private lemma twist_comp (ω ω' : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G) :
    twist ω X Y Z ≫ twist ω' X Y Z = twist (ω * ω') X Y Z := by
  funext j
  refine twist_ext _ _ fun a b c h => ?_
  simp only [GradedObject.categoryOfGradedObjects_comp, ι_twist_assoc, Linear.smul_comp, ι_twist,
    smul_smul, Pi.mul_apply, Units.val_mul]

private lemma twist_one (X Y Z : MonoidGradedVect k G) : twist 1 X Y Z = 𝟙 _ := by
  funext j
  refine twist_ext _ _ fun a b c h => ?_
  simp only [ι_twist, Pi.one_apply, Units.val_one, one_smul]
  exact (Category.comp_id (GradedObject.Monoidal.ιTensorObj₃' X Y Z a b c j h)).symm

@[reassoc]
private lemma twist_naturality (ω : G × G × G → kˣ) {X Y Z X' Y' Z' : MonoidGradedVect k G}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ twist ω X' Y' Z' = twist ω X Y Z ≫ ((f ⊗ₘ g) ⊗ₘ h) := by
  funext j
  refine twist_ext _ _ fun a b c hj => ?_
  change _ ≫ GradedObject.Monoidal.tensorHom (GradedObject.Monoidal.tensorHom f g) h j ≫ _ =
    _ ≫ _ ≫ GradedObject.Monoidal.tensorHom (GradedObject.Monoidal.tensorHom f g) h j
  simp only [GradedObject.Monoidal.ιTensorObj₃'_tensorHom_assoc, associator_conjugation, ι_twist,
    Linear.comp_smul, Category.assoc, ι_twist_assoc, Linear.smul_comp,
    GradedObject.Monoidal.ιTensorObj₃'_tensorHom]

omit [DecidableEq G] in
open GradedObject GradedObject.Monoidal in
private lemma pentagon_inv_twist (ν : G × G × G → kˣ)
    (hν : ∀ a b c d : G,
      ν (a * b, c, d) * ν (a, b, c * d) = ν (a, b, c) * ν (a, b * c, d) * ν (b, c, d))
    (X₁ X₂ X₃ X₄ : MonoidGradedVect k G) :
    Monoidal.tensorHom (𝟙 X₁) ((Monoidal.associator X₂ X₃ X₄).inv ≫ twist ν X₂ X₃ X₄) ≫
      ((Monoidal.associator X₁ (Monoidal.tensorObj X₂ X₃) X₄).inv ≫
        twist ν X₁ (Monoidal.tensorObj X₂ X₃) X₄) ≫
        Monoidal.tensorHom ((Monoidal.associator X₁ X₂ X₃).inv ≫ twist ν X₁ X₂ X₃) (𝟙 X₄) =
    ((Monoidal.associator X₁ X₂ (Monoidal.tensorObj X₃ X₄)).inv ≫
      twist ν X₁ X₂ (Monoidal.tensorObj X₃ X₄)) ≫
      ((Monoidal.associator (Monoidal.tensorObj X₁ X₂) X₃ X₄).inv ≫
        twist ν (Monoidal.tensorObj X₁ X₂) X₃ X₄) := by
  funext j
  refine tensorObj₄_ext _ _ fun i₁ i₂ i₃ i₄ h => ?_
  simp only [Category.assoc, categoryOfGradedObjects_comp]
  conv_lhs =>
    rw [ιTensorObj₄_eq X₁ X₂ X₃ X₄ i₁ i₂ i₃ i₄ j h _ rfl, Category.assoc, ι_tensorHom_assoc]
    dsimp only [categoryOfGradedObjects_id, categoryOfGradedObjects_comp, id_eq,
      eq_mpr_eq_cast, cast_eq]
    rw [id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [ιTensorObj₃_associator_inv_assoc, ι_twist, Linear.comp_smul,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rw [ιTensorObj₃'_eq X₂ X₃ X₄ i₂ i₃ i₄ _ rfl _ rfl, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc,
      ← ιTensorObj₃_eq_assoc X₁ (Monoidal.tensorObj X₂ X₃) X₄ i₁ (i₂ + i₃) i₄ j
        (by simp only [← add_assoc, h]) _ rfl, ιTensorObj₃_associator_inv_assoc, ι_twist_assoc]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [ιTensorObj₃'_eq_assoc X₁ (Monoidal.tensorObj X₂ X₃) X₄ i₁ (i₂ + i₃) i₄ j
        (by simp only [← add_assoc, h]) (i₁ + i₂ + i₃) (by rw [add_assoc]), ι_tensorHom]
    dsimp only [id_eq, eq_mpr_eq_cast, categoryOfGradedObjects_id, categoryOfGradedObjects_comp]
    rw [tensorHom_id, whisker_assoc_symm_assoc, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      ← ιTensorObj₃_eq X₁ X₂ X₃ i₁ i₂ i₃ _ rfl _ rfl, ιTensorObj₃_associator_inv_assoc, ι_twist,
      Linear.comp_smul, MonoidalLinear.smul_whiskerRight]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.pentagon_inv_assoc]
  conv_rhs =>
    rw [ιTensorObj₄_eq X₁ X₂ X₃ X₄ i₁ i₂ i₃ i₄ _ _ _ rfl,
      ιTensorObj₃_eq X₂ X₃ X₄ i₂ i₃ i₄ _ rfl _ rfl, Category.assoc,
      MonoidalCategory.whiskerLeft_comp_assoc,
      ← ιTensorObj₃_eq_assoc X₁ X₂ (Monoidal.tensorObj X₃ X₄) i₁ i₂ (i₃ + i₄) j
        (by rw [← add_assoc, h]) (i₂ + i₃ + i₄) (by rw [add_assoc]),
      ιTensorObj₃_associator_inv_assoc, ι_twist_assoc]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [associator_inv_naturality_right_assoc,
      ιTensorObj₃'_eq_assoc X₁ X₂ (Monoidal.tensorObj X₃ X₄) i₁ i₂ (i₃ + i₄) j
        (by rw [← add_assoc, h]) _ rfl, whisker_exchange_assoc,
      ← ιTensorObj₃_eq_assoc (Monoidal.tensorObj X₁ X₂) X₃ X₄ (i₁ + i₂) i₃ i₄ j h _ rfl,
      ιTensorObj₃_associator_inv_assoc, ι_twist]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
    rw [whiskerRight_tensor_assoc, Iso.hom_inv_id_assoc,
      ιTensorObj₃'_eq (Monoidal.tensorObj X₁ X₂) X₃ X₄ (i₁ + i₂) i₃ i₄ j h _ rfl,
      ← MonoidalCategory.comp_whiskerRight_assoc,
      ← ιTensorObj₃'_eq X₁ X₂ X₃ i₁ i₂ i₃ _ rfl _ rfl]
  congr 1
  have := congrArg Units.val (hν i₁.toMul i₂.toMul i₃.toMul i₄.toMul)
  simp only [Units.val_mul] at this
  simp only [toMul_add]
  rw [mul_comm (ν (_, _, Additive.toMul i₃ * _) : k), this]
  ring

omit [DecidableEq G] in
private lemma isZero_tensor_unit {X Y : ModuleCat.{u} k} {U : ModuleCat.{u} k}
    (hU : Limits.IsZero U) : Limits.IsZero ((X ⊗ U) ⊗ Y) := by
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  rw [← MonoidalCategory.id_whiskerRight, ← MonoidalCategory.whiskerLeft_id,
    hU.eq_of_src (𝟙 U) 0, MonoidalPreadditive.whiskerLeft_zero,
    MonoidalPreadditive.zero_whiskerRight]

omit [Monoid G] [DecidableEq G] in
private lemma scaleIso_hom_apply (c : G → kˣ) (X : MonoidGradedVect k G) (j : Additive G) :
    (scaleIso c X).hom j = (c j.toMul : k) • 𝟙 (X j) := rfl

omit [Monoid G] [DecidableEq G] in
private lemma scaleIso_hom_naturality (c : G → kˣ) {X Y : MonoidGradedVect k G} (f : X ⟶ Y) :
    (scaleIso c X).hom ≫ f = f ≫ (scaleIso c Y).hom := funext fun j => by
  change ((c j.toMul : k) • 𝟙 (X j)) ≫ f j = f j ≫ ((c j.toMul : k) • 𝟙 (Y j))
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private lemma twist_whiskerLeft_scaleIso (ω : G × G × G → kˣ)
    (hω : ∀ g h : G, ω (g, 1, h) = ω (g, 1, 1) * ω (1, 1, h)) (X Y : MonoidGradedVect k G) :
    twist ω X (𝟙_ (MonoidGradedVect k G)) Y ≫
        (X ⊗ 𝟙_ _) ◁ (scaleIso (fun g => (ω (1, 1, g))⁻¹) Y).hom =
      ((scaleIso (fun g => ω (g, 1, 1)) X).hom ▷ 𝟙_ _) ▷ Y := by
  funext j
  refine twist_ext _ _ fun a b c h => ?_
  by_cases hb : b = 0
  · subst hb
    change _ ≫ twist ω X _ Y j ≫ GradedObject.Monoidal.tensorHom (𝟙 _) _ j =
      _ ≫ GradedObject.Monoidal.tensorHom (GradedObject.Monoidal.tensorHom _ (𝟙 _)) (𝟙 Y) j
    rw [← GradedObject.Monoidal.id_tensorHom_id X (𝟙_ (MonoidGradedVect k G)), ι_twist_assoc,
      Linear.smul_comp, GradedObject.Monoidal.ιTensorObj₃'_tensorHom,
      GradedObject.Monoidal.ιTensorObj₃'_tensorHom]
    simp only [scaleIso_hom_apply, GradedObject.categoryOfGradedObjects_id]
    simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, smul_smul, toMul_zero]
    congr 1
    rw [hω, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
  · exact (isZero_tensor_unit ((GradedObject.Monoidal.isInitialTensorUnitApply
      (I := Additive G) (C := ModuleCat.{u} k) b hb).isZero)).eq_of_src _ _



noncomputable def twistIso (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G) :
    GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj X Y) Z ≅
      GradedObject.Monoidal.tensorObj (GradedObject.Monoidal.tensorObj X Y) Z where
  hom := twist ω X Y Z
  inv := twist ω⁻¹ X Y Z
  hom_inv_id := by rw [twist_comp, mul_inv_cancel, twist_one]
  inv_hom_id := by rw [twist_comp, inv_mul_cancel, twist_one]

noncomputable def twistedAssociator (ω : G × G × G → kˣ) (X Y Z : MonoidGradedVect k G) :
    (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  twistIso ω X Y Z ≪≫ α_ X Y Z



private lemma twistedAssociator_naturality (ω : G × G × G → kˣ)
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : MonoidGradedVect k G}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (twistedAssociator ω Y₁ Y₂ Y₃).hom =
      (twistedAssociator ω X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ f₂ ⊗ₘ f₃) := by
  change _ ≫ twist ω _ _ _ ≫ _ = (twist ω _ _ _ ≫ _) ≫ _
  rw [twist_naturality_assoc, Category.assoc, MonoidalCategory.associator_naturality]

private lemma twistedAssociator_pentagon (ω : G × G × G → kˣ)
    (hω : ∀ a b c d : G,
      ω (a * b, c, d) * ω (a, b, c * d) = ω (a, b, c) * ω (a, b * c, d) * ω (b, c, d))
    (X₁ X₂ X₃ X₄ : MonoidGradedVect k G) :
    (twistedAssociator ω X₁ X₂ X₃).hom ▷ X₄ ≫ (twistedAssociator ω X₁ (X₂ ⊗ X₃) X₄).hom ≫
        X₁ ◁ (twistedAssociator ω X₂ X₃ X₄).hom =
      (twistedAssociator ω (X₁ ⊗ X₂) X₃ X₄).hom ≫ (twistedAssociator ω X₁ X₂ (X₃ ⊗ X₄)).hom := by
  have h := pentagon_inv_twist ω⁻¹ (fun a b c d => by
    simp only [Pi.inv_apply, ← mul_inv, hω]) X₁ X₂ X₃ X₄
  exact (Iso.inv_eq_inv
    (whiskerRightIso (twistedAssociator ω X₁ X₂ X₃) X₄ ≪≫ twistedAssociator ω X₁ _ X₄ ≪≫
      whiskerLeftIso X₁ (twistedAssociator ω X₂ X₃ X₄))
    (twistedAssociator ω _ X₃ X₄ ≪≫ twistedAssociator ω X₁ X₂ _)).1 h

private lemma twistedAssociator_triangle (ω : G × G × G → kˣ)
    (hω : ∀ g h : G, ω (g, 1, h) = ω (g, 1, 1) * ω (1, 1, h)) (X Y : MonoidGradedVect k G) :
    (twistedAssociator ω X (𝟙_ _) Y).hom ≫
        X ◁ ((λ_ Y).hom ≫ (scaleIso (fun g => (ω (1, 1, g))⁻¹) Y).hom) =
      ((ρ_ X).hom ≫ (scaleIso (fun g => ω (g, 1, 1)) X).hom) ▷ Y := by
  change (twist ω X _ Y ≫ (α_ X _ Y).hom) ≫ _ = _
  rw [← MonoidalCategory.leftUnitor_naturality, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← MonoidalCategory.associator_naturality_right_assoc, ← Category.assoc (twist ω X _ Y),
    twist_whiskerLeft_scaleIso ω hω, MonoidalCategory.triangle,
    ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.rightUnitor_naturality]

private lemma leftUnitor_scaleIso_naturality (c : G → kˣ) {X Y : MonoidGradedVect k G}
    (f : X ⟶ Y) :
    𝟙_ _ ◁ f ≫ (λ_ Y).hom ≫ (scaleIso c Y).hom = ((λ_ X).hom ≫ (scaleIso c X).hom) ≫ f := by
  rw [MonoidalCategory.leftUnitor_naturality_assoc, Category.assoc, scaleIso_hom_naturality]

private lemma rightUnitor_scaleIso_naturality (c : G → kˣ) {X Y : MonoidGradedVect k G}
    (f : X ⟶ Y) :
    f ▷ 𝟙_ _ ≫ (ρ_ Y).hom ≫ (scaleIso c Y).hom = ((ρ_ X).hom ≫ (scaleIso c X).hom) ≫ f := by
  rw [MonoidalCategory.rightUnitor_naturality_assoc, Category.assoc, scaleIso_hom_naturality]


end MonoidGradedVect


/-- The graded vector spaces on which the associator twisted by `ω` acts: those of `k-Vec_G`, under
a name that records `ω`. -/
def TwistedGradedObject (k : Type u) [Field k] (_ω : G × G × G → kˣ) : Type (u + 1) :=
  MonoidGradedVect k G

namespace TwistedMonoidGradedVect

variable (k) [DecidableEq G] (ω : G × G × G → kˣ)

instance : Category (TwistedGradedObject k ω) :=
  inferInstanceAs (Category (MonoidGradedVect k G))

open MonoidGradedVect in
noncomputable instance
    [hω : Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
      groupCohomology.IsMulActionCocycle₃ ω)] :
    MonoidalCategory (TwistedGradedObject k ω) where
  tensorObj X Y := MonoidalCategoryStruct.tensorObj (C := MonoidGradedVect k G) X Y
  whiskerLeft X _ _ f := MonoidalCategoryStruct.whiskerLeft (C := MonoidGradedVect k G) X f
  whiskerRight f Y := MonoidalCategoryStruct.whiskerRight (C := MonoidGradedVect k G) f Y
  tensorHom f g := MonoidalCategoryStruct.tensorHom (C := MonoidGradedVect k G) f g
  tensorUnit := 𝟙_ (MonoidGradedVect k G)
  associator X Y Z := twistedAssociator ω X Y Z
  leftUnitor X := @MonoidalCategoryStruct.leftUnitor (MonoidGradedVect k G) _ _ X ≪≫
    scaleIso (fun g => (ω (1, 1, g))⁻¹) X
  rightUnitor X := @MonoidalCategoryStruct.rightUnitor (MonoidGradedVect k G) _ _ X ≪≫
    scaleIso (fun g => ω (g, 1, 1)) X
  tensorHom_def f g := MonoidalCategory.tensorHom_def (C := MonoidGradedVect k G) f g
  id_tensorHom_id X Y := MonoidalCategory.id_tensorHom_id (C := MonoidGradedVect k G) X Y
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    MonoidalCategory.tensorHom_comp_tensorHom (C := MonoidGradedVect k G) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := MonoidalCategory.whiskerLeft_id (C := MonoidGradedVect k G) X Y
  id_whiskerRight X Y := MonoidalCategory.id_whiskerRight (C := MonoidGradedVect k G) X Y
  associator_naturality f₁ f₂ f₃ := twistedAssociator_naturality ω f₁ f₂ f₃
  leftUnitor_naturality f := leftUnitor_scaleIso_naturality _ f
  rightUnitor_naturality f := rightUnitor_scaleIso_naturality _ f
  pentagon X₁ X₂ X₃ X₄ := twistedAssociator_pentagon ω (fun a b c d => by
      let _ : MulAction G kˣ := MulAction.compHom kˣ (1 : G →* MulAut kˣ)
      exact hω.out.cocycle a b c d) X₁ X₂ X₃ X₄
  triangle X Y := twistedAssociator_triangle ω (fun g h => by
      let _ : MulAction G kˣ := MulAction.compHom kˣ (1 : G →* MulAut kˣ)
      have h₁ : ω (g, 1, h) * ω (g, 1, h) = ω (g, 1, 1) * ω (g, 1, h) * ω (1, 1, h) := by
        have := hω.out.cocycle g 1 1 h
        simp only [mul_one, one_mul] at this
        exact this
      rw [mul_right_comm (ω (g, 1, 1))] at h₁
      exact mul_right_cancel h₁) X Y

def finiteDimensional : ObjectProperty (TwistedGradedObject k ω) :=
  MonoidGradedVect.finiteDimensional k G

instance
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
      groupCohomology.IsMulActionCocycle₃ ω)] :
    (finiteDimensional k ω).IsMonoidal where
  prop_unit := (MonoidGradedVect.finiteDimensional k G).prop_unit
  prop_tensor X Y hX hY :=
    ObjectProperty.prop_tensor (P₁ := MonoidGradedVect.finiteDimensional k G)
      (P₂ := MonoidGradedVect.finiteDimensional k G) (Q := MonoidGradedVect.finiteDimensional k G)
      (X₁ := X) (X₂ := Y) hX hY

noncomputable abbrev finiteDimensionalSubcategory
    [Fact (letI := MulAction.compHom kˣ (1 : G →* MulAut kˣ);
      groupCohomology.IsMulActionCocycle₃ ω)] :
    MonoidalSubcategory (TwistedGradedObject k ω) :=
  .full (finiteDimensional k ω)

end TwistedMonoidGradedVect

/-- The monoidal category `k-Vec_G^ω` of a 3-cocycle `ω` of a group `G` with values in `kˣ`: its
objects, morphisms, tensor product and unit object are those of the `G`-graded vector spaces
`k-Vec_G`, and its associator is that of `k-Vec_G` times `ω (g, h, m)` on the summand
`(X_g ⊗ Y_h) ⊗ Z_m`. As `ω` need not be normalised, the unit constraints of a space in degree `g`
are multiplied by `(ω (1, 1, g))⁻¹` on the left and by `ω (g, 1, 1)` on the right.

See more: egno-tensor-categories p.45
See more: douglas-reutter-fusion-2-categories-4-manifolds p.40
Convention: graded vector spaces are families of vector spaces indexed by the group, and the unit constraints are the ones that an associator altered by a cocycle that is not normalised forces. -/
@[instance_reducible]
noncomputable def TwistedMonoidGradedVect (k : Type u) [Field k] {G : Type u} [Group G]
    [DecidableEq G] (ω : G × G × G → kˣ) (hω : groupCohomology.IsMulCocycle₃OnProd ω) :
    MonoidalCategory (TwistedGradedObject k ω) :=
  letI := hω.fact_isMulActionCocycle₃
  inferInstance

end TwistedMonoidGradedVect

section Bimod

attribute [local instance] Bimod.monBicategory

variable (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]

noncomputable abbrev algebraMon : Mon (ModuleCat.{0} k) :=
  (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := k)).obj (AlgCat.of k A)

noncomputable def AlgebraBimod : Type 1 := EndMonoidal (algebraMon k A)

noncomputable instance : Category (AlgebraBimod k A) :=
  inferInstanceAs (Category (EndMonoidal (algebraMon k A)))

noncomputable instance : MonoidalCategory (AlgebraBimod k A) :=
  inferInstanceAs (MonoidalCategory (EndMonoidal (algebraMon k A)))

noncomputable def AlgebraLeftMod : Type 1 := algebraMon k A ⟶ Mon.trivial (ModuleCat.{0} k)

noncomputable instance : Category (AlgebraLeftMod k A) :=
  inferInstanceAs (Category (algebraMon k A ⟶ Mon.trivial (ModuleCat.{0} k)))

noncomputable def AlgebraBimod.tensorFunctor :
    AlgebraBimod k A ⥤ Endofunctors (AlgebraLeftMod k A) :=
  Bicategory.precomposing _ _ (Mon.trivial (ModuleCat.{0} k)) ⋙ mopFunctor _

noncomputable def AlgebraBimod.tensorFunctorCoreMonoidal :
    (AlgebraBimod.tensorFunctor k A).CoreMonoidal where
  εIso := (mopFunctor _).mapIso (NatIso.ofComponents
    (fun P => (Bicategory.leftUnitor
      (B := Mon (ModuleCat.{0} k)) (P : Bimod (algebraMon k A) (Mon.trivial _))).symm)
    (fun f => Bicategory.leftUnitor_inv_naturality (B := Mon (ModuleCat.{0} k)) f))
  μIso M N := (mopFunctor _).mapIso (NatIso.ofComponents
    (fun P => (Bicategory.associator (B := Mon (ModuleCat.{0} k))
      (M : Bimod (algebraMon k A) (algebraMon k A)) (N : Bimod (algebraMon k A) (algebraMon k A))
      (P : Bimod (algebraMon k A) (Mon.trivial _))).symm)
    (fun f => Bicategory.associator_inv_naturality_right (B := Mon (ModuleCat.{0} k)) _ _ f))
  μIso_hom_natural_left f N := by
    apply MonoidalOpposite.hom_ext
    ext P
    exact Bicategory.associator_inv_naturality_left (B := Mon (ModuleCat.{0} k)) f N P
  μIso_hom_natural_right M f := by
    apply MonoidalOpposite.hom_ext
    ext P
    exact Bicategory.associator_inv_naturality_middle (B := Mon (ModuleCat.{0} k)) M f P
  associativity M N P := by
    apply MonoidalOpposite.hom_ext
    ext Q
    exact (Bicategory.pentagon_inv_inv_hom_inv_inv (B := Mon (ModuleCat.{0} k)) M N P Q).trans
      (Category.id_comp _).symm
  left_unitality M := by
    apply MonoidalOpposite.hom_ext
    ext Q
    have key {B : Type 1} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
        𝟙 (f ≫ g) = (Bicategory.leftUnitor (f ≫ g)).inv ≫
          (Bicategory.associator (𝟙 a) f g).inv ≫
          Bicategory.whiskerRight (Bicategory.leftUnitor f).hom g := by
      rw [Bicategory.leftUnitor_comp_inv]
      simp only [Bicategory.leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Bicategory.leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]
    exact key (B := Mon (ModuleCat.{0} k)) M Q
  right_unitality M := by
    apply MonoidalOpposite.hom_ext
    ext Q
    have key {B : Type 1} [Bicategory B] {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
        𝟙 (f ≫ g) = Bicategory.whiskerLeft f (Bicategory.leftUnitor g).inv ≫
          (Bicategory.associator f (𝟙 b) g).inv ≫
          Bicategory.whiskerRight (Bicategory.rightUnitor f).hom g := by
      simp only [Bicategory.triangle_assoc_comp_right, Bicategory.whiskerLeft_inv_hom]
    exact key (B := Mon (ModuleCat.{0} k)) M Q

noncomputable instance : (AlgebraBimod.tensorFunctor k A).Monoidal :=
  (AlgebraBimod.tensorFunctorCoreMonoidal k A).toMonoidal

end Bimod

def EndofunctorCategory.isEquivalence (C : Type u) [Category.{v} C] :
    ObjectProperty (Endofunctors C) := fun F => (MonoidalOpposite.unmop F).IsEquivalence

instance (C : Type u) [Category.{v} C] : (EndofunctorCategory.isEquivalence C).IsMonoidal where
  prop_unit := by
    unfold EndofunctorCategory.isEquivalence
    exact inferInstanceAs ((𝟭 C).IsEquivalence)
  prop_tensor F F' hF hF' := by
    unfold EndofunctorCategory.isEquivalence at *
    exact inferInstanceAs ((MonoidalOpposite.unmop F' ⋙ MonoidalOpposite.unmop F).IsEquivalence)

abbrev Autoequivalences (C : Type u) [Category.{v} C] : Type (max u v) :=
  Core (EndofunctorCategory.isEquivalence C).FullSubcategory

structure CategoryAction (G : Type w) [Group G] (C : Type u) [Category.{v} C] where
  functor : Discrete G ⥤ Autoequivalences C
  [monoidal : functor.Monoidal]

structure MonoidalCategoryAction (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] where
  functor : Discrete G ⥤ MonoidalAutGroupoid C
  [monoidal : functor.Monoidal]

attribute [instance] CategoryAction.monoidal MonoidalCategoryAction.monoidal

abbrev ModuleEndofunctorCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) := (RightModuleEndofunctor C C)ᴹᵒᵖ

def ModuleEndofunctorCategory.leftMul (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C ⥤ ModuleEndofunctorCategory C :=
  BimoduleAction.leftMul C C C ⋙ mopFunctor _

end CategoryTheory
