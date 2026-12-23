import Canon.CategoryTheory.Monoidal.Fusion.GroupAction.Equivariantization
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Canon.CategoryTheory.Monoidal.Action.VecG

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction

section Balanced

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [MonoidalRightAction C M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [MonoidalLeftAction C N]
  (E : Type u₄) [Category.{v₄} E] [Preadditive E]

structure AdditiveBalancedFunctor where
  functor : M ⥤ N ⥤ E
  [additive : functor.Additive]
  [additive_obj (m : M) : (functor.obj m).Additive]
  balancing (m : M) (X : C) (n : N) :
    (functor.obj (m ⊙ᵣ X)).obj n ≅ (functor.obj m).obj (X ⊙ₗ n)
  naturality_left {m m' : M} (f : m ⟶ m') (X : C) (n : N) :
    (functor.map (f ⊵ᵣ X)).app n ≫ (balancing m' X n).hom =
      (balancing m X n).hom ≫ (functor.map f).app (X ⊙ₗ n)
  naturality_mid (m : M) {X X' : C} (g : X ⟶ X') (n : N) :
    (functor.map (m ⊴ᵣ g)).app n ≫ (balancing m X' n).hom =
      (balancing m X n).hom ≫ (functor.obj m).map (g ⊵ₗ n)
  naturality_right (m : M) (X : C) {n n' : N} (h : n ⟶ n') :
    (functor.obj (m ⊙ᵣ X)).map h ≫ (balancing m X n').hom =
      (balancing m X n).hom ≫ (functor.obj m).map (X ⊴ₗ h)
  hexagon (m : M) (X Y : C) (n : N) :
    (balancing m (X ⊗ Y) n).hom ≫ (functor.obj m).map (αₗ X Y n).hom =
      (functor.map (αᵣ m X Y).hom).app n ≫ (balancing (m ⊙ᵣ X) Y n).hom ≫
        (balancing m X (Y ⊙ₗ n)).hom

attribute [instance] AdditiveBalancedFunctor.additive AdditiveBalancedFunctor.additive_obj

variable {C M N}

def AdditiveBalancedFunctor.IsTensorProduct {P : Type u₄} [Category.{v₄} P] [Abelian P]
    (B : AdditiveBalancedFunctor C M N P) : Prop :=
  ∀ (A : Type u₄) [Category.{v₄} A] [Abelian A],
    (∀ G : AdditiveBalancedFunctor C M N A,
      ∃ (F : P ⥤ A) (_ : F.Additive) (e : B.functor ⋙ (Functor.whiskeringRight N P A).obj F ≅
        G.functor), ∀ m X n, F.map (B.balancing m X n).hom ≫ (e.hom.app m).app (X ⊙ₗ n) =
          (e.hom.app (m ⊙ᵣ X)).app n ≫ (G.balancing m X n).hom) ∧
    ∀ (F F' : P ⥤ A) [F.Additive] [F'.Additive]
      (η : B.functor ⋙ (Functor.whiskeringRight N P A).obj F ⟶
        B.functor ⋙ (Functor.whiskeringRight N P A).obj F'),
      (∀ m X n, F.map (B.balancing m X n).hom ≫ (η.app m).app (X ⊙ₗ n) =
        (η.app (m ⊙ᵣ X)).app n ≫ F'.map (B.balancing m X n).hom) →
      ∃! θ : F ⟶ F', ∀ m n, θ.app ((B.functor.obj m).obj n) = (η.app m).app n

end Balanced

section Integral

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [∀ m : M, (actionRight C m).IsLeftAdjoint]

def MonoidalLeftAction.IsIntegralModuleCategory : Prop :=
  ∀ m : M, Simple m → ∃ n : ℤ,
    MonoidalCategory.frobeniusPerronDim k (MonoidalLeftAction.internalHom (C := C) m m) =
      (n : ℝ) ^ 2

end Integral

section Index

open PivotalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  [PivotalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

noncomputable def Functor.index (F : C ⥤ D) [F.IsLeftAdjoint] : 𝟙_ C ⟶ 𝟙_ C :=
  rightDim (F.rightAdjoint.obj (𝟙_ D))

variable (k : Type w) [Field k] [Preadditive C] [CategoryTheory.Linear k C] [LeftRigidCategory D]
  [PivotalCategory D] [Preadditive D] [CategoryTheory.Linear k D]

def Functor.IsDimensionScaling (F : C ⥤ D) [F.IsLeftAdjoint] : Prop :=
  ∀ (V : D) (c : k), rightDim V = c • 𝟙 (𝟙_ D) → rightDim (F.rightAdjoint.obj V) = c • F.index

end Index

end CategoryTheory
