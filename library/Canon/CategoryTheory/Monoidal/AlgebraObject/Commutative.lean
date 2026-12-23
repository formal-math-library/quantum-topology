import Canon.CategoryTheory.Monoidal.Fusion.ModularOperator
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Subobject.Lattice


noncomputable section

universe w v u

namespace CategoryTheory

open MonoidalCategory MonObj Limits

structure HaploidCommMon (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C] extends CommMon C where
  multiplicityPairing_unit : multiplicityPairing k (𝟙_ C) X = 1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace MonObj

variable {A : C} [MonObj A]

def IsIdeal (I : Subobject A) : Prop :=
  I.Factors (A ◁ I.arrow ≫ μ) ∧ I.Factors (I.arrow ▷ A ≫ μ)

def IsSubalgebra (S : Subobject A) : Prop :=
  S.Factors η[A] ∧ S.Factors ((S.arrow ⊗ₘ S.arrow) ≫ μ)

structure QuotientAlgebra [HasZeroMorphisms C] (I : Subobject A) where
  X : C
  [mon : MonObj X]
  π : A ⟶ X
  [isMonHom : IsMonHom π]
  condition : I.arrow ≫ π = 0
  isCokernel : IsColimit (CokernelCofork.ofπ π condition)

attribute [instance] QuotientAlgebra.mon QuotientAlgebra.isMonHom

variable [HasZeroMorphisms C] (A) in
/-- The counit `ε_A` of an algebra whose unit has exactly one left inverse, as every connected
semisimple algebra has: that left inverse.  Where the unit has none or several it is `0`. -/
def augmentation : A ⟶ 𝟙_ C := by
  classical
  exact if h : ∃! f : A ⟶ 𝟙_ C, η[A] ≫ f = 𝟙 (𝟙_ C) then h.exists.choose else 0

variable [HasZeroMorphisms C] (A) in
def pairing : A ⊗ A ⟶ 𝟙_ C := μ ≫ augmentation A

variable (A) in
def IsSemisimple : Prop :=
  ∀ ⦃M N : Mod C A⦄ (f : M ⟶ N), Mono f.hom → IsSplitMono f

end MonObj

namespace MonoidalCategory

def IsNondegeneratePairing {V W : C} (f : V ⊗ W ⟶ 𝟙_ C) : Prop :=
  ∃ P : ExactPairing W V, @ExactPairing.evaluation C _ _ W V P = f

end MonoidalCategory

variable [BraidedCategory C]

def Mod.localModules (A : C) [MonObj A] : ObjectProperty (Mod C A) := fun M =>
  (β_ A M.X).hom ≫ (β_ M.X A).hom ≫ ModObj.smul (M := A) (X := M.X) =
    ModObj.smul (M := A) (X := M.X)

abbrev LocalMod (A : C) [MonObj A] : Type _ := (Mod.localModules A).FullSubcategory

def CommMon.IsTransparent (A : CommMon C) : Prop := BraidedCategory.IsTransparent A.X

namespace MonObj

variable [RightRigidCategory C] [RibbonCategory C] [Preadditive C] (A : C) [MonObj A]

def IsRigid : Prop := IsNondegeneratePairing (pairing A) ∧ RibbonCategory.dim A ≠ 0

variable {A}

@[instance_reducible]
def IsRigid.exactPairing (h : IsRigid A) : ExactPairing A A := Classical.choose h.1

def IsRigid.copairing (h : IsRigid A) : 𝟙_ C ⟶ A ⊗ A :=
  @ExactPairing.coevaluation C _ _ A A h.exactPairing

def IsRigid.selfDualIso (h : IsRigid A) : A ≅ Aᘁ :=
  rightDualIso h.exactPairing HasRightDual.exact

end MonObj

end CategoryTheory
