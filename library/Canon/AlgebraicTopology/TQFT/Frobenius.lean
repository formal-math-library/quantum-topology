import Canon.Geometry.Manifold.Bordism.TwoCob
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold
open scoped TensorProduct ComplexOrder

noncomputable section

universe u v w p q

class BordismInterface.Elementary (I : BordismInterface.{q}) where
  IsConnected : I.Obj → Prop
  IsConnectedRep : ∀ {Y₀ Y₁ : I.Obj}, I.Rep Y₀ Y₁ → Prop
  IsElementary : ∀ {Y₀ Y₁ : I.Obj}, ℕ → ℕ → I.Rep Y₀ Y₁ → Prop

instance BordismInterface.smooth.elementary (n : ℕ) :
    BordismInterface.Elementary (BordismInterface.smooth.{u} n) where
  IsConnected (Y : ClosedOrientedManifold.{u} n) := ConnectedSpace Y
  IsConnectedRep {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) := ConnectedSpace W.W
  IsElementary j k W := ClosedOrientedManifold.Cobordism.IsElementary j k W

namespace ClosedOrientedManifold.DisjointUnionMonoidal

variable {I : BordismInterface.{q}} [BordismInterface.DisjointUnion.{p} I] {C : BordismCategory I}

def Cob (_ : DisjointUnionMonoidal C) : Type q := I.Obj

variable (S : DisjointUnionMonoidal C)

instance : Category S.Cob := C.toCategory

end ClosedOrientedManifold.DisjointUnionMonoidal

namespace ClosedOrientedManifold.DisjointUnionMonoidal

variable {I : BordismInterface.{q}} [BordismInterface.DisjointUnion.{p} I] {C : BordismCategory I}
  (S : DisjointUnionMonoidal C)

instance : MonoidalCategory S.Cob := S.monoidal

open scoped Manifold ContDiff

variable {n : ℕ} {C : OrientedBordismCategory.{u} n} {S : DisjointUnionMonoidal C} {X Y : S.Cob}

instance cobordismTopologicalSpace (W : Cobordism X Y) : TopologicalSpace W.W :=
  W.topologicalSpace

instance cobordismChartedSpace (W : Cobordism X Y) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W.W :=
  W.chartedSpace

instance cobordismIsManifold (W : Cobordism X Y) :
    IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W.W :=
  W.isManifold

instance cobordismCompactSpace (W : Cobordism X Y) : CompactSpace W.W :=
  W.compactSpace

instance cobordismT2Space (W : Cobordism X Y) : T2Space W.W :=
  W.t2Space

end ClosedOrientedManifold.DisjointUnionMonoidal

variable {I : BordismInterface.{q}} [BordismInterface.DisjointUnion.{p} I] {C : BordismCategory I}

structure TQFT (K : Type v) [Field K] (S : DisjointUnionMonoidal C) where
  toFunctor : S.Cob ⥤ ModuleCat.{v} K
  [monoidal : toFunctor.Monoidal]
  map_twist : ∀ (Y Y' : S.Cob) (W : I.Rep (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)), S.IsTwist W →
    ∀ (x : toFunctor.obj Y) (y : toFunctor.obj Y'),
      (μ toFunctor Y Y' ≫ toFunctor.map (I.cls W)).hom (x ⊗ₜ[K] y) =
        (μ toFunctor Y' Y).hom (y ⊗ₜ[K] x)

attribute [instance] TQFT.monoidal

namespace TQFT

variable {K : Type v} [Field K] {S : DisjointUnionMonoidal C}

def IsMonoidalFamily {Z Z' : TQFT K S} (φ : ∀ Y, Z.toFunctor.obj Y ⟶ Z'.toFunctor.obj Y) : Prop :=
  ε Z.toFunctor ≫ φ (𝟙_ S.Cob) = ε Z'.toFunctor ∧
    ∀ Y Y', μ Z.toFunctor Y Y' ≫ φ (Y ⊗ Y') = (φ Y ⊗ₘ φ Y') ≫ μ Z'.toFunctor Y Y'

variable [BordismInterface.Elementary I]

def IsDirectSum (Z₁ Z₂ Z : TQFT K S) : Prop :=
  ∃ (ι₁ : ∀ Y, Z₁.toFunctor.obj Y ⟶ Z.toFunctor.obj Y)
    (π₁ : ∀ Y, Z.toFunctor.obj Y ⟶ Z₁.toFunctor.obj Y)
    (ι₂ : ∀ Y, Z₂.toFunctor.obj Y ⟶ Z.toFunctor.obj Y)
    (π₂ : ∀ Y, Z.toFunctor.obj Y ⟶ Z₂.toFunctor.obj Y),
    IsMonoidalFamily ι₁ ∧ IsMonoidalFamily π₁ ∧ IsMonoidalFamily ι₂ ∧ IsMonoidalFamily π₂ ∧
    (∀ Y : I.Obj, BordismInterface.Elementary.IsConnected Y →
      ι₁ Y ≫ π₁ Y = 𝟙 _ ∧ ι₂ Y ≫ π₂ Y = 𝟙 _ ∧ ι₁ Y ≫ π₂ Y = 0 ∧ ι₂ Y ≫ π₁ Y = 0 ∧
        π₁ Y ≫ ι₁ Y + π₂ Y ≫ ι₂ Y = 𝟙 _) ∧
    ∀ (Y₀ Y₁ : I.Obj) (W : I.Rep Y₀ Y₁), BordismInterface.Elementary.IsConnectedRep W →
      Z.toFunctor.map (I.cls W) = π₁ Y₀ ≫ Z₁.toFunctor.map (I.cls W) ≫ ι₁ Y₁ +
        π₂ Y₀ ≫ Z₂.toFunctor.map (I.cls W) ≫ ι₂ Y₁

def IsBasedOn (Z : TQFT K S) (A : Type*) [CommRing A] [Algebra K A] (τ : A →ₗ[K] K) : Prop :=
  ∀ (Y : S.Cob) (m : I.Rep (Y ⊗ Y : S.Cob) Y) (e : I.Rep (𝟙_ S.Cob) Y)
    (c : I.Rep Y (𝟙_ S.Cob)),
    BordismInterface.Elementary.IsElementary 2 1 m →
    BordismInterface.Elementary.IsElementary 0 1 e →
    BordismInterface.Elementary.IsElementary 1 0 c →
    ∃ f : Z.toFunctor.obj Y ≃ₗ[K] A,
      (∀ x y : Z.toFunctor.obj Y,
        f ((μ Z.toFunctor Y Y ≫ Z.toFunctor.map (I.cls m)).hom (x ⊗ₜ[K] y)) = f x * f y) ∧
      f ((ε Z.toFunctor ≫ Z.toFunctor.map (I.cls e)).hom (1 : K)) = 1 ∧
      ∀ x, τ (f x) = (Z.toFunctor.map (I.cls c) ≫ η Z.toFunctor).hom x

def IsSimple (Z : TQFT K S) : Prop :=
  ∃ l : Kˣ, Z.IsBasedOn K (LinearMap.oneDimFrobeniusCounit l)

def IsNilpotent (Z : TQFT K S) : Prop :=
  ∃ (A : Type v) (_ : CommRing A) (_ : Algebra K A) (τ : A →ₗ[K] K),
    LinearMap.IsNilpotentFrobenius K τ ∧ Z.IsBasedOn A τ

end TQFT
