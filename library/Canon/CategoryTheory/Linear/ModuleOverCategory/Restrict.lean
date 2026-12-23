import Canon.CategoryTheory.Linear.ModuleOverCategory
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Module


universe w v₁ v₂ u₁ u₂ v₃

namespace CategoryTheory

namespace DGSymmetricMonoidalCategory

open ChainDGCategory
open scoped TensorProduct

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u₂} [Category.{v₂} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]

namespace LeftModule


theorem μ_act_of_deg_zero (N : LeftModule.{w, v₂, u₂, v₃} R B) {X X' Y Y' : B} (g : X ⟶ X')
    {h : Y ⟶ Y'} (hh : h ∈ homDeg Y Y' 0) (x : N.obj X) (y : N.obj Y) :
    N.μ X' Y' (N.act g x ⊗ₜ N.act h y) = N.act (tensorHom g h) (N.μ X Y (x ⊗ₜ y)) := by
  let _inst := N.decomposition X
  induction x using DirectSum.Decomposition.inductionOn (ℳ := N.deg X) with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | homogeneous m =>
    rw [N.μ_act g y m.2 hh, mul_zero, Int.negOnePow_zero, one_smul]
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']

variable (f : DGSymmetricMonoidalFunctor R A B)

def restrictScalarsMonoidalMap (X Y : A) : (X ⟶ Y) →ₗ[R] (f.obj X ⟶ f.obj Y) where
  toFun g := f.map g
  map_add' := f.map_add
  map_smul' := f.map_smul


def restrictScalarsMonoidalObj (N : LeftModule.{w, v₂, u₂, v₃} R B) :
    LeftModule.{w, v₁, u₁, v₃} R A where
  obj X := N.obj (f.obj X)
  deg X := N.deg (f.obj X)
  decomposition X := N.decomposition (f.obj X)
  d X := N.d (f.obj X)
  d_mem h := N.d_mem h
  d_d m := N.d_d m
  act {X Y} := N.act ∘ₗ restrictScalarsMonoidalMap f X Y
  act_mem hf hm := N.act_mem (f.map_mem hf) hm
  d_act {X Y p g} m hf := by
    change N.d _ (N.act (f.map g) m) = N.act (f.map (ChainDGCategory.d X Y g)) m + _
    rw [f.map_d]
    exact N.d_act m (f.map_mem hf)
  act_id {X} m := by
    change N.act (f.map (𝟙 X)) m = m
    rw [Functor.map_id]
    exact N.act_id m
  act_comp g h m := by
    change N.act (f.map (g ≫ h)) m = N.act (f.map h) (N.act (f.map g) m)
    rw [Functor.map_comp]
    exact N.act_comp _ _ m
  μ X Y := N.act (f.μ X Y) ∘ₗ N.μ (f.obj X) (f.obj Y)
  μ_mem {X Y p q m m'} hm hm' := by
    simpa only [LinearMap.comp_apply, add_zero] using
      N.act_mem (f.μ_mem X Y).1 (N.μ_mem hm hm')
  d_μ {X Y p m} m' hm := by
    simp only [LinearMap.comp_apply]
    rw [N.d_act _ (f.μ_mem X Y).1, (f.μ_mem X Y).2, map_zero, LinearMap.zero_apply, zero_add,
      Int.negOnePow_zero, one_smul, N.d_μ m' hm, map_add]
    simp only [Units.smul_def, map_zsmul]
  μ_act {X X' Y Y' p q} g {g'} m m' hm hg' := by
    change N.act (f.μ X' Y') (N.μ _ _ (N.act (f.map g) m ⊗ₜ N.act (f.map g') m')) =
      (p * q).negOnePow • N.act (f.map (tensorHom g g')) (N.act (f.μ X Y) (N.μ _ _ (m ⊗ₜ m')))
    rw [N.μ_act (f.map g) m' hm (f.map_mem hg')]
    simp only [Units.smul_def, map_zsmul]
    rw [← N.act_comp, f.μ_natural, N.act_comp]
  μ_assoc {X Y Z} m m' m'' := by
    change N.act (f.map (associator X Y Z).hom) (N.act (f.μ _ Z)
        (N.μ _ _ (N.act (f.μ X Y) (N.μ _ _ (m ⊗ₜ m')) ⊗ₜ m''))) =
      N.act (f.μ X _) (N.μ _ _ (m ⊗ₜ N.act (f.μ Y Z) (N.μ _ _ (m' ⊗ₜ m''))))
    conv_lhs => rw [← N.act_id m'']
    rw [μ_act_of_deg_zero N _ (ChainDGCategory.id_mem _), ← N.act_comp, ← N.act_comp,
      f.associativity, N.act_comp, N.act_comp, N.μ_assoc, ← N.act_id m,
      μ_act_of_deg_zero N _ (f.μ_mem Y Z).1, N.act_id]
  μ_braiding {X Y p q m m'} hm hm' := by
    change N.act (f.map (braiding X Y).hom) (N.act (f.μ X Y) (N.μ _ _ (m ⊗ₜ m'))) =
      (p * q).negOnePow • N.act (f.μ Y X) (N.μ _ _ (m' ⊗ₜ m))
    rw [← N.act_comp, ← f.symmetry, N.act_comp, N.μ_braiding hm hm']
    simp only [Units.smul_def, map_zsmul]

def restrictScalarsMonoidal : LeftModule.{w, v₂, u₂, v₃} R B ⥤ LeftModule.{w, v₁, u₁, v₃} R A where
  obj N := restrictScalarsMonoidalObj f N
  map φ :=
    { app := fun X => LeftModule.Hom.app φ (f.obj X)
      app_mem := fun h => LeftModule.Hom.app_mem φ h
      d_app := fun m => LeftModule.Hom.d_app φ m
      app_act := fun g m => LeftModule.Hom.app_act φ (f.map g) m
      app_μ := fun {X Y} m m' => (LeftModule.Hom.app_act φ (f.μ X Y) _).trans
        (congrArg _ (LeftModule.Hom.app_μ φ m m')) }
  map_id _ := rfl
  map_comp _ _ := rfl

end LeftModule

end DGSymmetricMonoidalCategory

end CategoryTheory
