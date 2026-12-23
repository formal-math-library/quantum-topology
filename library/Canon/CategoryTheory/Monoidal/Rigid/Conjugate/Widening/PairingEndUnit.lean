import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Mathlib.CategoryTheory.Preadditive.SingleObj


noncomputable section

namespace CategoryTheory.ConjugateEndUnitPairing

open MonoidalCategory PivotalCategory

universe v u

local notation "𝒫" => SingleObj (ℂ × ℂ)

def v {X Y : 𝒫} (f : X ⟶ Y) : ℂ × ℂ := f

def ofScalar (X Y : 𝒫) (z : ℂ × ℂ) : X ⟶ Y := z

theorem hom_ext {X Y : 𝒫} {f g : X ⟶ Y} (h : v f = v g) : f = g := h

@[simp] theorem v_ofScalar (X Y : 𝒫) (z : ℂ × ℂ) : v (ofScalar X Y z) = z := rfl

@[simp] theorem v_id (X : 𝒫) : v (𝟙 X) = 1 := rfl

@[simp] theorem v_comp {X Y Z : 𝒫} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g :=
  mul_comm (v g) (v f)

@[simp] theorem v_zero (X Y : 𝒫) : v (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem v_add {X Y : 𝒫} (f g : X ⟶ Y) : v (f + g) = v f + v g := rfl

scoped instance linear : Linear ℂ 𝒫 where
  homModule _ _ := inferInstanceAs (Module ℂ (ℂ × ℂ))
  smul_comp _ _ _ c f g := mul_smul_comm c (v g) (v f)
  comp_smul _ _ _ f c g := smul_mul_assoc c (v g) (v f)

@[simp] theorem v_smul {X Y : 𝒫} (c : ℂ) (f : X ⟶ Y) : v (c • f) = c • v f := rfl

def isoOne (X Y : 𝒫) : X ≅ Y where
  hom := ofScalar X Y 1
  inv := ofScalar Y X 1
  hom_inv_id := hom_ext (mul_one (1 : ℂ × ℂ))
  inv_hom_id := hom_ext (mul_one (1 : ℂ × ℂ))

@[simp] theorem v_isoOne_hom (X Y : 𝒫) : v (isoOne X Y).hom = 1 := rfl

@[simp] theorem v_isoOne_inv (X Y : 𝒫) : v (isoOne X Y).inv = 1 := rfl

scoped instance monoidalStruct : MonoidalCategoryStruct 𝒫 where
  tensorObj _ _ := SingleObj.star _
  whiskerLeft _ _ _ f := ofScalar _ _ (v f)
  whiskerRight f _ := ofScalar _ _ (v f)
  tensorHom f g := ofScalar _ _ (v f * v g)
  tensorUnit := SingleObj.star _
  associator _ _ _ := isoOne _ _
  leftUnitor _ := isoOne _ _
  rightUnitor _ := isoOne _ _

@[simp] theorem v_whiskerLeft (X : 𝒫) {Y Z : 𝒫} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl

@[simp] theorem v_whiskerRight {X Y : 𝒫} (f : X ⟶ Y) (Z : 𝒫) : v (f ▷ Z) = v f := rfl

@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : 𝒫} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl

@[simp] theorem v_associator_hom (X Y Z : 𝒫) : v (α_ X Y Z).hom = 1 := rfl

@[simp] theorem v_associator_inv (X Y Z : 𝒫) : v (α_ X Y Z).inv = 1 := rfl

@[simp] theorem v_leftUnitor_hom (X : 𝒫) : v (λ_ X).hom = 1 := rfl

@[simp] theorem v_leftUnitor_inv (X : 𝒫) : v (λ_ X).inv = 1 := rfl

@[simp] theorem v_rightUnitor_hom (X : 𝒫) : v (ρ_ X).hom = 1 := rfl

@[simp] theorem v_rightUnitor_inv (X : 𝒫) : v (ρ_ X).inv = 1 := rfl

scoped instance monoidal : MonoidalCategory 𝒫 where
  tensorHom_def _ _ := hom_ext (by simp only [v_tensorHom, v_comp, v_whiskerLeft, v_whiskerRight])
  id_tensorHom_id _ _ := hom_ext (by simp only [v_tensorHom, v_id, mul_one])
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp only [v_comp, v_tensorHom]; ring)
  whiskerLeft_id _ _ := hom_ext (by simp only [v_whiskerLeft, v_id])
  id_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_id])
  associator_naturality _ _ _ := hom_ext (by
    simp only [v_comp, v_tensorHom, v_associator_hom]; ring)
  leftUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_leftUnitor_hom]; ring)
  rightUnitor_naturality _ := hom_ext (by
    simp only [v_comp, v_whiskerRight, v_rightUnitor_hom]; ring)
  pentagon _ _ _ _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom]; ring)
  triangle _ _ := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom, v_leftUnitor_hom,
      v_rightUnitor_hom]; ring)

scoped instance monoidalPreadditive : MonoidalPreadditive 𝒫 where
  whiskerLeft_zero := hom_ext (by simp only [v_whiskerLeft, v_zero])
  zero_whiskerRight := hom_ext (by simp only [v_whiskerRight, v_zero])
  whiskerLeft_add _ _ := hom_ext (by simp only [v_whiskerLeft, v_add])
  add_whiskerRight _ _ := hom_ext (by simp only [v_whiskerRight, v_add])

scoped instance monoidalLinear : MonoidalLinear ℂ 𝒫 where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp only [v_whiskerLeft, v_smul])
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp only [v_whiskerRight, v_smul])

scoped instance exactPairing (X Y : 𝒫) : ExactPairing X Y where
  coevaluation' := ofScalar _ _ 1
  evaluation' := ofScalar _ _ 1
  coevaluation_evaluation' := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_inv, v_ofScalar,
      v_rightUnitor_hom, v_leftUnitor_inv, mul_one])
  evaluation_coevaluation' := hom_ext (by
    simp only [v_comp, v_whiskerLeft, v_whiskerRight, v_associator_hom, v_ofScalar,
      v_leftUnitor_hom, v_rightUnitor_inv, mul_one])

scoped instance hasLeftDual (X : 𝒫) : HasLeftDual X where
  leftDual := X

scoped instance leftRigid : LeftRigidCategory 𝒫 where
  leftDual X := hasLeftDual X

@[simp] theorem v_coevaluation (X Y : 𝒫) : v (η_ X Y) = 1 := rfl

@[simp] theorem v_evaluation (X Y : 𝒫) : v (ε_ X Y) = 1 := rfl

@[simp] theorem v_leftAdjointMate {X Y : 𝒫} (f : X ⟶ Y) : v (ᘁf) = v f := by
  simp only [leftAdjointMate, v_comp, v_leftUnitor_inv, v_whiskerRight, v_whiskerLeft,
    v_coevaluation, v_associator_hom, v_evaluation, v_rightUnitor_hom, one_mul, mul_one]

scoped instance pivotal : PivotalCategory 𝒫 where
  pivot _ := isoOne _ _
  pivot_naturality f := hom_ext (by
    simp only [v_comp, v_isoOne_hom, v_leftAdjointMate, mul_one, one_mul])
  pivot_tensor _ _ := hom_ext (by
    simp only [v_comp, v_tensorHom, v_isoOne_hom, v_leftAdjointMate, one_mul]
    rw [← v_comp]
    erw [Iso.inv_hom_id]
    rfl)

@[simp] theorem v_pivot_hom (X : 𝒫) : v (pivot X).hom = 1 := rfl

@[simp] theorem v_leftTrace {X : 𝒫} (f : X ⟶ X) : v (leftTrace f) = v f := by
  simp only [leftTrace, v_comp, v_coevaluation, v_whiskerLeft, v_pivot_hom, v_evaluation,
    one_mul, mul_one]

theorem v_tracePairing {X Y : 𝒫} (f : X ⟶ Y) (g : Y ⟶ X) :
    v (tracePairing ℂ X Y f g) = v f * v g := by
  simp only [tracePairing, LinearMap.mk₂_apply, v_leftTrace, v_comp]

theorem isNondegeneratePivotal_prod : IsNondegeneratePivotal 𝒫 ℂ where
  nondegenerate X Y := by
    constructor
    · intro f hf
      have h := congrArg v (hf (ofScalar Y X 1))
      rw [v_tracePairing, v_ofScalar, mul_one, v_zero] at h
      exact hom_ext (h.trans (v_zero X Y).symm)
    · intro g hg
      have h := congrArg v (hg (ofScalar X Y 1))
      rw [v_tracePairing, v_ofScalar, one_mul, v_zero] at h
      exact hom_ext (h.trans (v_zero Y X).symm)

theorem not_bijective_smul_id_prod : ¬ Function.Bijective fun c : ℂ => c • 𝟙 (𝟙_ 𝒫) := by
  rintro ⟨-, hs⟩
  obtain ⟨c, hc⟩ := hs (ofScalar _ _ (1, 0))
  have h := congrArg v hc
  rw [v_smul, v_id, v_ofScalar] at h
  have h1 : c = 1 := by simpa using congrArg _root_.Prod.fst h
  have h2 : c = 0 := by simpa using congrArg _root_.Prod.snd h
  exact one_ne_zero (h1.symm.trans h2)

theorem tracePairing_prod_off_line :
    v (tracePairing ℂ (𝟙_ 𝒫) (𝟙_ 𝒫) (ofScalar _ _ (1, 0)) (ofScalar _ _ (1, 0))) = (1, 0) ∧
      ∀ c : ℂ, c • 𝟙 (𝟙_ 𝒫) ≠ tracePairing ℂ (𝟙_ 𝒫) (𝟙_ 𝒫) (ofScalar _ _ (1, 0))
        (ofScalar _ _ (1, 0)) := by
  have hv : v (tracePairing ℂ (𝟙_ 𝒫) (𝟙_ 𝒫) (ofScalar _ _ (1, 0)) (ofScalar _ _ (1, 0))) =
      (1, 0) := by
    rw [v_tracePairing, v_ofScalar, Prod.mk_mul_mk, mul_one, mul_zero]
  refine ⟨hv, fun c hc => ?_⟩
  have h := congrArg v hc
  rw [hv, v_smul, v_id] at h
  have h1 : c = 1 := by simpa using congrArg _root_.Prod.fst h
  have h2 : c = 0 := by simpa using congrArg _root_.Prod.snd h
  exact one_ne_zero (h1.symm.trans h2)

theorem isNondegeneratePivotal_iff_printed (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : Function.Bijective (LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C)))) :
    IsNondegeneratePivotal C k ↔ ∀ X Y : C,
      ((tracePairing k X Y).compr₂
        (LinearEquiv.ofBijective _ h).symm.toLinearMap).Nondegenerate := by
  have key : ∀ X Y : C, ((tracePairing k X Y).compr₂
      (LinearEquiv.ofBijective _ h).symm.toLinearMap).Nondegenerate ↔
        (tracePairing k X Y).Nondegenerate := fun X Y => by
    simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight,
      LinearMap.compr₂_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun hC X Y => (key X Y).2 (hC.nondegenerate X Y),
    fun hP => ⟨fun X Y => (key X Y).1 (hP X Y)⟩⟩

end CategoryTheory.ConjugateEndUnitPairing
