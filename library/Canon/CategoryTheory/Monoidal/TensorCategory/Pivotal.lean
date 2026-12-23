import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Mathlib.CategoryTheory.Retract


noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def coevElement {A D B : C} [ExactPairing A D] (e : Retract B (𝟙_ C)) : B ⟶ A ⊗ D :=
  e.i ≫ η_ A D

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

def evElement {A D B : C} [ExactPairing D A] (e : Retract B (𝟙_ C)) (hB : IsScalarSimple k B) :
    Module.Dual k (B ⟶ A ⊗ D) :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (B ⟶ B) (𝟙 B)) hB).symm.toLinearMap ∘ₗ
    Linear.rightComp k B (ε_ D A ≫ e.r)

end MonoidalCategory

end CategoryTheory
