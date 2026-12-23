import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph
import Mathlib.Algebra.Category.FGModuleCat.Basic

namespace ColoredGraphBridge

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- When every Hom space of `C` is finite-dimensional over `k`, every value
`⟨V₁, …, Vₙ⟩_Y = Hom(𝟙, Y ⊗ V₁ ⊗ ⋯ ⊗ Vₙ)` of the twisted multiplicity functor is a
finite-dimensional `k`-vector space.
Catalogue: qt-con-y-twisted-multiplicity-space-v1-vn-y. -/
theorem twistedMultiplicityFunctor_obj_finite [∀ X Z : C, Module.Finite k (X ⟶ Z)]
    (Y : Center C) (n : ℕ) (V : Fin n → C) :
    Module.Finite k ((twistedMultiplicityFunctor k Y n).obj V) := by
  have hfin : ∀ X : C, Module.Finite k (𝟙_ C ⟶ X) := fun X => inferInstance
  exact hfin _

/-- The twisted multiplicity functor `(V₁, …, Vₙ) ↦ Hom(𝟙, Y ⊗ V₁ ⊗ ⋯ ⊗ Vₙ)` with values in
finite-dimensional `k`-vector spaces, when every Hom space of `C` is finite-dimensional: the lift
of `twistedMultiplicityFunctor k Y n` through `FGModuleCat k`.
Catalogue: qt-con-y-twisted-multiplicity-space-v1-vn-y. -/
def twistedMultiplicityFunctorFG [∀ X Z : C, Module.Finite k (X ⟶ Z)] (Y : Center C) (n : ℕ) :
    (Fin n → C) ⥤ FGModuleCat.{v} k :=
  (ModuleCat.isFG.{v} k).lift (twistedMultiplicityFunctor k Y n)
    (twistedMultiplicityFunctor_obj_finite k Y n)

/-- Forgetting finite-dimensionality gives back the twisted multiplicity functor.
Catalogue: qt-con-y-twisted-multiplicity-space-v1-vn-y. -/
theorem twistedMultiplicityFunctorFG_comp_ι [∀ X Z : C, Module.Finite k (X ⟶ Z)]
    (Y : Center C) (n : ℕ) :
    twistedMultiplicityFunctorFG k Y n ⋙ (ModuleCat.isFG.{v} k).ι =
      twistedMultiplicityFunctor k Y n :=
  rfl

end ColoredGraphBridge
