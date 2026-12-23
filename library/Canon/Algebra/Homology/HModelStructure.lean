import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.HomotopyFiber
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

universe v u

open CategoryTheory Limits HomotopicalAlgebra ZeroObject

namespace HomologicalComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] {ι : Type*} {c : ComplexShape ι}

structure UnderHomotopy {A : HomologicalComplex V c} {X Y : Under A} (f g : X ⟶ Y)
    extends Homotopy f.right g.right where
  under : ∀ i j, X.hom.f i ≫ hom i j = 0

structure CofiberHomotopyEquiv {A : HomologicalComplex V c} (X Y : Under A) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  homotopyHomInvId : UnderHomotopy (hom ≫ inv) (𝟙 X)
  homotopyInvHomId : UnderHomotopy (inv ≫ hom) (𝟙 Y)

structure OverHomotopy {B : HomologicalComplex V c} {X Y : Over B} (f g : X ⟶ Y)
    extends Homotopy f.left g.left where
  over : ∀ i j, hom i j ≫ Y.hom.f j = 0

structure FiberHomotopyEquiv {B : HomologicalComplex V c} (X Y : Over B) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  homotopyHomInvId : OverHomotopy (hom ≫ inv) (𝟙 X)
  homotopyInvHomId : OverHomotopy (inv ≫ hom) (𝟙 Y)

def IsContractible [HasZeroObject V] (K : HomologicalComplex V c) : Prop :=
  Nonempty (HomotopyEquiv K 0)

variable [HasBinaryBiproducts V] [DecidableRel c.Rel]

variable (V c) in
def hCofibrations : MorphismProperty (HomologicalComplex V c) :=
  (MorphismProperty.ofHoms fun B : HomologicalComplex V c => pathObject.π₀ B).llp

variable (V c) in
def hFibrations : MorphismProperty (HomologicalComplex V c) :=
  (MorphismProperty.ofHoms fun A : HomologicalComplex V c => cylinder.ι₀ A).rlp

end HomologicalComplex

namespace ChainComplex

variable {R : Type u} [Ring R]

set_option hygiene false in local notation "Ch_R" => ChainComplex (ModuleCat.{u} R) ℤ

namespace modelCategoryClassical

scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences Ch_R :=
  ⟨HomologicalComplex.homotopyEquivalences _ _⟩

scoped instance categoryWithCofibrations : CategoryWithCofibrations Ch_R :=
  ⟨HomologicalComplex.hCofibrations _ _⟩

scoped instance categoryWithFibrations : CategoryWithFibrations Ch_R :=
  ⟨HomologicalComplex.hFibrations _ _⟩

end modelCategoryClassical

namespace modelCategoryProjective

scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences Ch_R :=
  ⟨HomologicalComplex.quasiIso _ _⟩

scoped instance categoryWithFibrations : CategoryWithFibrations Ch_R :=
  ⟨fun _ _ f => ∀ n, Epi (f.f n)⟩

scoped instance categoryWithCofibrations : CategoryWithCofibrations Ch_R :=
  ⟨(trivialFibrations _).llp⟩

end modelCategoryProjective

namespace modelCategoryInjective

scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences Ch_R :=
  ⟨HomologicalComplex.quasiIso _ _⟩

scoped instance categoryWithCofibrations : CategoryWithCofibrations Ch_R :=
  ⟨fun _ _ f => ∀ n, Mono (f.f n)⟩

scoped instance categoryWithFibrations : CategoryWithFibrations Ch_R :=
  ⟨(trivialCofibrations _).rlp⟩

end modelCategoryInjective

namespace modelCategoryMixed

scoped instance categoryWithWeakEquivalences : CategoryWithWeakEquivalences Ch_R :=
  ⟨HomologicalComplex.quasiIso _ _⟩

scoped instance categoryWithFibrations : CategoryWithFibrations Ch_R :=
  ⟨HomologicalComplex.hFibrations _ _⟩

scoped instance categoryWithCofibrations : CategoryWithCofibrations Ch_R :=
  ⟨(trivialFibrations _).llp⟩

end modelCategoryMixed

end ChainComplex
