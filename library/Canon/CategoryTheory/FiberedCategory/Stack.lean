import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck


universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒮)

variable {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

structure DescentData where
  obj₁ : ι → 𝒳
  obj₂ : ι → ι → 𝒳
  obj₃ : ι → ι → ι → 𝒳
  fst : ∀ i j, obj₂ i j ⟶ obj₁ i
  snd : ∀ i j, obj₂ i j ⟶ obj₁ j
  p₁₂ : ∀ i j k, obj₃ i j k ⟶ obj₂ i j
  p₁₃ : ∀ i j k, obj₃ i j k ⟶ obj₂ i k
  p₂₃ : ∀ i j k, obj₃ i j k ⟶ obj₂ j k
  isCartesian_fst : ∀ i j, p.IsStronglyCartesian (sq i j).p₁ (fst i j)
  isCartesian_snd : ∀ i j, p.IsStronglyCartesian (sq i j).p₂ (snd i j)
  isCartesian_p₁₂ : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₁₂ (p₁₂ i j k)
  isCartesian_p₁₃ : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₁₃ (p₁₃ i j k)
  isCartesian_p₂₃ : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₂₃ (p₂₃ i j k)
  comm₁ : ∀ i j k, p₁₂ i j k ≫ fst i j = p₁₃ i j k ≫ fst i k
  comm₂ : ∀ i j k, p₁₂ i j k ≫ snd i j = p₂₃ i j k ≫ fst j k
  comm₃ : ∀ i j k, p₁₃ i j k ≫ snd i k = p₂₃ i j k ≫ snd j k

structure CartesianCube extends DescentData p sq sq₃ where
  apex : 𝒳
  leg : ∀ i, obj₁ i ⟶ apex
  apex_over : p.obj apex = D
  isCartesian_leg : ∀ i, p.IsStronglyCartesian (f i) (leg i)
  comm₀ : ∀ i j, fst i j ≫ leg i = snd i j ≫ leg j

variable {p sq sq₃}

@[ext]
structure DescentData.Hom (X Y : DescentData p sq sq₃) where
  hom₁ : ∀ i, X.obj₁ i ⟶ Y.obj₁ i
  hom₂ : ∀ i j, X.obj₂ i j ⟶ Y.obj₂ i j
  hom₃ : ∀ i j k, X.obj₃ i j k ⟶ Y.obj₃ i j k
  isHomLift₁ : ∀ i, p.IsHomLift (𝟙 (U i)) (hom₁ i)
  fst : ∀ i j, hom₂ i j ≫ Y.fst i j = X.fst i j ≫ hom₁ i
  snd : ∀ i j, hom₂ i j ≫ Y.snd i j = X.snd i j ≫ hom₁ j
  p₁₂ : ∀ i j k, hom₃ i j k ≫ Y.p₁₂ i j k = X.p₁₂ i j k ≫ hom₂ i j
  p₁₃ : ∀ i j k, hom₃ i j k ≫ Y.p₁₃ i j k = X.p₁₃ i j k ≫ hom₂ i k
  p₂₃ : ∀ i j k, hom₃ i j k ≫ Y.p₂₃ i j k = X.p₂₃ i j k ≫ hom₂ j k

instance : Category (DescentData p sq sq₃) where
  Hom := DescentData.Hom
  id X :=
    { hom₁ := fun _ => 𝟙 _, hom₂ := fun _ _ => 𝟙 _, hom₃ := fun _ _ _ => 𝟙 _
      isHomLift₁ := fun i => have := X.isCartesian_fst i i
        CategoryTheory.IsHomLift.id (IsHomLift.codomain_eq p (sq i i).p₁ (X.fst i i))
      fst := by simp only [Category.id_comp, Category.comp_id, implies_true]
      snd := by simp only [Category.id_comp, Category.comp_id, implies_true]
      p₁₂ := by simp only [Category.id_comp, Category.comp_id, implies_true]
      p₁₃ := by simp only [Category.id_comp, Category.comp_id, implies_true]
      p₂₃ := by simp only [Category.id_comp, Category.comp_id, implies_true] }
  comp {X Y Z} (a : DescentData.Hom X Y) (b : DescentData.Hom Y Z) :=
    { hom₁ := fun i => a.hom₁ i ≫ b.hom₁ i, hom₂ := fun i j => a.hom₂ i j ≫ b.hom₂ i j
      hom₃ := fun i j k => a.hom₃ i j k ≫ b.hom₃ i j k
      isHomLift₁ := fun i => have := a.isHomLift₁ i; have := b.isHomLift₁ i; inferInstance
      fst := by simp only [Category.assoc, b.fst, reassoc_of% a.fst, implies_true]
      snd := by simp only [Category.assoc, b.snd, reassoc_of% a.snd, implies_true]
      p₁₂ := by simp only [Category.assoc, b.p₁₂, reassoc_of% a.p₁₂, implies_true]
      p₁₃ := by simp only [Category.assoc, b.p₁₃, reassoc_of% a.p₁₃, implies_true]
      p₂₃ := by simp only [Category.assoc, b.p₂₃, reassoc_of% a.p₂₃, implies_true] }

@[ext]
structure CartesianCube.Hom (X Y : CartesianCube p sq sq₃) where
  toHom : X.toDescentData ⟶ Y.toDescentData
  apex : X.apex ⟶ Y.apex
  isHomLift_apex : p.IsHomLift (𝟙 D) apex
  leg : ∀ i, DescentData.Hom.hom₁ toHom i ≫ Y.leg i = X.leg i ≫ apex

instance : Category (CartesianCube p sq sq₃) where
  Hom := CartesianCube.Hom
  id X := ⟨𝟙 _, 𝟙 _, CategoryTheory.IsHomLift.id X.apex_over,
    fun _ => (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp {X Y Z} (a : CartesianCube.Hom X Y) (b : CartesianCube.Hom Y Z) :=
    ⟨a.toHom ≫ b.toHom, a.apex ≫ b.apex,
      by have := a.isHomLift_apex; have := b.isHomLift_apex; infer_instance,
      fun i => by
        show (a.toHom.hom₁ i ≫ b.toHom.hom₁ i) ≫ Z.leg i = _
        rw [Category.assoc, b.leg, reassoc_of% (a.leg i)]⟩

def CartesianCube.forget : CartesianCube p sq sq₃ ⥤ DescentData p sq sq₃ where
  obj X := X.toDescentData
  map a := CartesianCube.Hom.toHom a

end CategoryTheory.Functor
