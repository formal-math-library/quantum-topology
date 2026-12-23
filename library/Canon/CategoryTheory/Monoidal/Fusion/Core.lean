import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.Algebra.Lie.ManinPair
import Canon.CategoryTheory.Monoidal.Fusion.Witt
import Canon.CategoryTheory.Monoidal.Fusion.PointedBraided.MetricGroup
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Quotient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

noncomputable section
universe w v u
open CategoryTheory MonoidalCategory
variable {K : Type u} [Field K] {g : Type v} [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
namespace LieSubcoalgebra
variable (C : PreMetricLieCoalgebra K g) (a : LieSubcoalgebra K g)

def IsIsotropic : Prop := ∀ ξ ∈ a.toSubmodule, C.form ξ = 0

def IsMaximalIsotropic : Prop :=
  a.IsIsotropic C ∧ ∀ b : LieSubcoalgebra K g, b.IsIsotropic C → a.toSubmodule ≤ b.toSubmodule →
    b.toSubmodule ≤ a.toSubmodule

def dualCoannihilatorIdeal : LieIdeal K g where
  toSubmodule := a.toSubmodule.dualCoannihilator
  lie_mem {x y} hy := a.lie_mem_dualCoannihilator x y hy

end LieSubcoalgebra
namespace PreMetricLieCoalgebra
variable (C : PreMetricLieCoalgebra K g) (a : LieSubcoalgebra K g) (h : Type v) [LieRing h]
  [LieAlgebra K h] [FiniteDimensional K h]

structure Reduction extends PreMetricLieCoalgebra K h where
  proj : a.dualCoannihilatorIdeal →ₗ⁅K⁆ h
  proj_surjective : Function.Surjective proj
  proj_eq_zero_iff (y : a.dualCoannihilatorIdeal) : proj y = 0 ↔
    ∀ η : Module.Dual K g, (∀ ξ ∈ a.toSubmodule, QuadraticMap.polar C.form ξ η = 0) → η y = 0
  form_eq (ξ : Module.Dual K h) (η : Module.Dual K g) :
    (∀ y : a.dualCoannihilatorIdeal, η y = ξ (proj y)) → form ξ = C.form η
  action : g →ₗ⁅K⁆ LieDerivation K h h
  action_proj (x : g) (y : a.dualCoannihilatorIdeal) : action x (proj y) = proj ⁅x, y⁆

structure Core where
  subcoalgebra : LieSubcoalgebra K g
  isMaximalIsotropic : subcoalgebra.IsMaximalIsotropic C
  reduction : C.Reduction subcoalgebra h

variable {C h}

def Core.outerImage (c : C.Core h) :
    LieSubalgebra K (LieDerivation K h h ⧸ (LieDerivation.ad K h).idealRange) :=
  let π : LieDerivation K h h →ₗ⁅K⁆ LieDerivation K h h ⧸ (LieDerivation.ad K h).idealRange :=
    { toLinearMap := (LieSubmodule.Quotient.mk' (LieDerivation.ad K h).idealRange).toLinearMap
      map_lie' := fun {_ _} => rfl }
  (π.comp c.reduction.action).range

end PreMetricLieCoalgebra
namespace CategoryTheory.BraidedCategory
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

def IsSimple [RightRigidCategory C] : Prop :=
  ¬ IsPointed C ∧ mugerCenter C ≠ ⊤ ∧ ∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) →
    ∀ Y : C, ObjectProperty.fusionJoin (fun Z => Nonempty (Z ≅ X)) (fun Z => Nonempty (Z ≅ X)) Y

variable {C}
def IsPointedCentral (X : C) : Prop :=
  (∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)) ∧ ∀ Y : C, Simple Y → (∃ Z : C, Nonempty (Y ⊗ Z ≅ 𝟙_ C)) →
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _

def IsSuperVecOn (P : C → Prop) : Prop :=
  ∃ δ : C, Simple δ ∧ P δ ∧ IsEmpty (δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ (β_ δ δ).hom = -𝟙 _ ∧
    ∀ X : C, Simple X → P X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ δ)

variable (C)
def IsOrdinaryType : Prop :=
  IsWeaklyAnisotropic k C ∧ (∀ X : C, Simple X → IsPointedCentral X → Nonempty (X ≅ 𝟙_ C)) ∧
    ∀ X : C, Simple X → IsTransparent X → Nonempty (X ≅ 𝟙_ C)

def IsIsingType : Prop :=
  IsWeaklyAnisotropic k C ∧ (∀ X : C, Simple X → IsTransparent X → Nonempty (X ≅ 𝟙_ C)) ∧
    IsSuperVecOn (IsPointedCentral (C := C))

end CategoryTheory.BraidedCategory

namespace CategoryTheory.BraidedCategory
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

def IsSimpleFusion : Prop :=
  IsFusionCategory k C ∧ IsSimple C

def IsOrdinaryTypeFusion : Prop :=
  IsFusionCategory k C ∧ IsOrdinaryType k C

def IsIsingTypeFusion : Prop :=
  IsFusionCategory k C ∧ IsIsingType k C

end CategoryTheory.BraidedCategory

def QuadraticMap.hyperbolic (p : ℕ) [Fact p.Prime] {k : Type w} [Field k] {ζ : kˣ}
    (hζ : IsPrimitiveRoot ζ p) : QuadraticMap ℤ (ZMod p × ZMod p) (Additive kˣ) :=
  let χ : ZMod p →+ Additive kˣ := AddMonoidHom.mk' (fun a => Additive.ofMul (ζ ^ a.val))
    fun a b => by
      have key : ∀ m : ℕ, ζ ^ (m % p) = ζ ^ m := fun m => by
        rw [hζ.eq_orderOf]; exact pow_mod_orderOf ζ m
      rw [ZMod.val_add, key, pow_add, ofMul_mul]
  LinearMap.BilinMap.toQuadraticMap ((LinearMap.mul ℤ (ZMod p)).compl₁₂ (LinearMap.fst ℤ _ _)
    (LinearMap.snd ℤ _ _) |>.compr₂ χ.toIntLinearMap)



@[simp] theorem QuadraticMap.hyperbolic_apply (p : ℕ) [Fact p.Prime] {k : Type w} [Field k]
    {ζ : kˣ} (hζ : IsPrimitiveRoot ζ p) (v : ZMod p × ZMod p) :
    hyperbolic p hζ v = .ofMul (ζ ^ (v.1 * v.2).val) := rfl
