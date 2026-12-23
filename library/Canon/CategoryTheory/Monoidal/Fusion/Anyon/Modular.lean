import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Basic
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.EnergyCurrent
import Mathlib.Analysis.InnerProductSpace.PiL2


noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace RibbonCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]





























































open scoped Classical in
def chargeConjugationMatrix : Matrix (SimpleClass C) (SimpleClass C) ℂ :=
  Matrix.of fun a b => if dualClass a.1 = b.1 then 1 else 0

abbrev torusSpace [Fintype (SimpleClass C)] : Type u := EuclideanSpace ℂ (SimpleClass C)

abbrev puncturedTorusSpace (z : C) : Type (max u v) :=
  ∀ b : SimpleClass C, b.1.out ⟶ b.1.out ⊗ z

variable {C}

def rightPartialTrace {a b w : C} (g : a ⊗ b ⟶ w ⊗ b) : a ⟶ w :=
  (ρ_ a).inv ≫ a ◁ η_ b bᘁ ≫ (α_ a b bᘁ).inv ≫ g ▷ bᘁ ≫ (α_ w b bᘁ).hom ≫
    w ◁ (canonicalPivotal b ▷ bᘁ ≫ ε_ bᘁ (bᘁ)ᘁ) ≫ (ρ_ w).hom

variable [IsAbsolutelySimple ℂ (𝟙_ C)]

def puncturedS (z : C) (ψ : puncturedTorusSpace C z) : puncturedTorusSpace C z := fun a =>
  ((Real.sqrt (globalDim C).re : ℂ)⁻¹ * qdim ℂ a.1.out) • ∑ᶠ b : SimpleClass C,
    rightPartialTrace ((β_ b.1.out a.1.out).inv ≫ (β_ a.1.out b.1.out).inv ≫
      a.1.out ◁ ψ b ≫ a.1.out ◁ (β_ b.1.out z).hom ≫ (α_ a.1.out z b.1.out).inv)

def puncturedT (z : C) (ψ : puncturedTorusSpace C z) : puncturedTorusSpace C z :=
  fun b => twistScalar b.1.out • ψ b

def rotateVertex {b z : C} (φ : b ⟶ b ⊗ z) : bᘁ ⟶ bᘁ ⊗ z :=
  (ρ_ bᘁ).inv ≫ bᘁ ◁ η_ b bᘁ ≫ bᘁ ◁ (φ ▷ bᘁ) ≫ bᘁ ◁ (α_ b z bᘁ).hom ≫
    (α_ bᘁ b (z ⊗ bᘁ)).inv ≫ ε_ b bᘁ ▷ (z ⊗ bᘁ) ≫ (λ_ (z ⊗ bᘁ)).hom ≫ (β_ z bᘁ).hom

open scoped Classical in
def puncturedC (z : C) (ψ : puncturedTorusSpace C z) : puncturedTorusSpace C z := fun a =>
  if h : ∃ b : SimpleClass C, Nonempty ((b.1.out)ᘁ ≅ a.1.out) then
    h.choose_spec.some.inv ≫ rotateVertex (ψ h.choose) ≫ h.choose_spec.some.hom ▷ z
  else 0

def edgeCharacter (Z : SimpleClass C → ℂ) (b : SimpleClass C) : ℂ :=
  ∑ᶠ (a : SimpleClass C) (a' : SimpleClass C), chargeConjugationMatrix C a a' *
    ((Real.sqrt (globalDim C).re : ℂ)⁻¹ * sMatrix C b a') * Z a

end RibbonCategory

end CategoryTheory

def Matrix.anyonPartitionFunction {M : Type*} {n : M → Type*} [∀ a, Fintype (n a)]
    [∀ a, DecidableEq (n a)] (H : ∀ a, Matrix (n a) (n a) ℂ) (T : ℝ) (a : M) : ℂ :=
  Matrix.partitionFunction ((T : ℂ)⁻¹ • H a)
