import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.AlgebraicTopology.TQFT.Frobenius
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

open Set Filter CategoryTheory Module Manifold ClosedOrientedManifold
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

universe u v

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [FiniteDimensional ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) {B : Type*}
  [TopologicalSpace B] [ChartedSpace HB B]

def IsIncreasingInward (f : M → ℝ) (x : M) : Prop :=
  ∃ v : E, (∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt I x x + t • v ∈ range I) ∧
    LT.lt (α := ℝ) 0 (mfderiv I 𝓘(ℝ) f x v)

structure IsConstrainedBoundary (ι : B → M) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding IB I ∞ ι
  range_subset_boundary : range ι ⊆ I.boundary M
  finrank_add_one : finrank ℝ EB + 1 = finrank ℝ E

def IsNondegenerateBoundaryCriticalPoint (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (ι : C^∞⟮IB, B; I, M⟯) (b : B) :
    Prop :=
  IsNondegenerateCriticalPoint IB (f.comp ι) b ∧ mfderiv I 𝓘(ℝ) f (ι b) ≠ 0

open scoped Classical in
def boundaryCriticalType (f : M → ℝ) (ι : B → M) (_hι : IsConstrainedBoundary I IB ι) (b : B) :
    ℕ × Bool :=
  (morseIndex IB (f ∘ ι) b, decide (IsIncreasingInward I f (ι b)))

end Manifold

namespace OpenClosedObject.HomRep

variable {S : Type v} {x y : OpenClosedObject.{v} S}

def IsOpenStringCreation (P : HomRep.{u, v} x y) : Prop :=
  x.length = 0 ∧ y.length = 1 ∧ (∀ j, y.seq j = 1) ∧ SimplyConnectedSpace P.cob.carrier

def IsOpenStringAnnihilation (P : HomRep.{u, v} x y) : Prop :=
  x.length = 1 ∧ (∀ j, x.seq j = 1) ∧ y.length = 0 ∧ SimplyConnectedSpace P.cob.carrier

def IsOpenStringJoin (P : HomRep.{u, v} x y) : Prop :=
  x.length = 2 ∧ (∀ j, x.seq j = 1) ∧ y.length = 1 ∧ (∀ j, y.seq j = 1) ∧
    SimplyConnectedSpace P.cob.carrier

def IsOpenStringSplit (P : HomRep.{u, v} x y) : Prop :=
  x.length = 1 ∧ (∀ j, x.seq j = 1) ∧ y.length = 2 ∧ (∀ j, y.seq j = 1) ∧
    SimplyConnectedSpace P.cob.carrier

def IsOpenStringClosing (P : HomRep.{u, v} x y) : Prop :=
  x.length = 1 ∧ (∀ j, x.seq j = 1) ∧ y.length = 1 ∧ (∀ j, y.seq j = 0) ∧
    PathConnectedSpace P.cob.carrier ∧
      ∀ p, Nonempty (FundamentalGroup P.cob.carrier p ≃* Multiplicative ℤ)

def IsClosedStringOpening (P : HomRep.{u, v} x y) : Prop :=
  x.length = 1 ∧ (∀ j, x.seq j = 0) ∧ y.length = 1 ∧ (∀ j, y.seq j = 1) ∧
    PathConnectedSpace P.cob.carrier ∧
      ∀ p, Nonempty (FundamentalGroup P.cob.carrier p ≃* Multiplicative ℤ)

end OpenClosedObject.HomRep

namespace MorseDecomposition

inductive ElementaryType
  | cap
  | cup
  | pants
  | copants

namespace ElementaryType

abbrev ends : ElementaryType → Type × Type
  | cap => (Empty, Unit) | cup => (Unit, Empty) | pants => (Unit ⊕ Unit, Unit)
  | copants => (Unit, Unit ⊕ Unit)

variable {K : Type v} [Field K] {A : Type*} [CommRing A] [Algebra K A] (τ : A →ₗ[K] K)

local notation "σ" => PiTensorProduct.subsingletonEquiv (R := K) (s := fun _ : Unit => A) ()
local notation "ε" => PiTensorProduct.isEmptyEquiv (R := K) (s := fun _ : Empty => A) Empty

def operator : (e : ElementaryType) → (⨂[K] _ : e.ends.1, A) →ₗ[K] ⨂[K] _ : e.ends.2, A
  | cap => (σ).symm.toLinearMap ∘ₗ Algebra.linearMap K A ∘ₗ (ε).toLinearMap
  | cup => (ε).symm.toLinearMap ∘ₗ τ ∘ₗ (σ).toLinearMap
  | pants => (σ).symm.toLinearMap ∘ₗ LinearMap.mul' K A ∘ₗ TensorProduct.map (σ).toLinearMap
      (σ).toLinearMap ∘ₗ (PiTensorProduct.tmulEquiv K A).symm.toLinearMap
  | copants => (PiTensorProduct.tmulEquiv K A).toLinearMap ∘ₗ TensorProduct.map (σ).symm.toLinearMap
      (σ).symm.toLinearMap ∘ₗ LinearMap.frobeniusComul τ ∘ₗ (σ).toLinearMap

end ElementaryType

structure Piece (ι κ : Type) where
  cyl : Type
  [finite_cyl : Finite cyl]
  type : ElementaryType
  inEquiv : ι ≃ cyl ⊕ type.ends.1
  outEquiv : κ ≃ cyl ⊕ type.ends.2

inductive Chain : Type → Type → Type 1
  | nil (ι : Type) : Chain ι ι
  | cons {ι κ ν : Type} : Piece ι κ → Chain κ ν → Chain ι ν

variable {K : Type v} [Field K] {A : Type*} [CommRing A] [Algebra K A] (τ : A →ₗ[K] K)

def Piece.operator {ι κ : Type} (P : Piece ι κ) : (⨂[K] _ : ι, A) →ₗ[K] ⨂[K] _ : κ, A :=
  (PiTensorProduct.reindex K (fun _ => A) P.outEquiv).symm.toLinearMap ∘ₗ
    (PiTensorProduct.tmulEquiv K A).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (P.type.operator τ) ∘ₗ
        (PiTensorProduct.tmulEquiv K A).symm.toLinearMap ∘ₗ
          (PiTensorProduct.reindex K (fun _ => A) P.inEquiv).toLinearMap

def Chain.operator : {ι κ : Type} → Chain ι κ → (⨂[K] _ : ι, A) →ₗ[K] ⨂[K] _ : κ, A
  | _, _, .nil _ => LinearMap.id
  | _, _, .cons P c => c.operator ∘ₗ P.operator τ

end MorseDecomposition

namespace TangentOrientation

variable {E H E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I : ModelWithCorners ℝ E H}
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂} {N M₁ M₂ : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ 1 M₂]

def IsProductOrientation {m₁ m₂ k : ℕ} (h : m₁ + m₂ = k) (o : TangentOrientation I N k)
    (o₁ : TangentOrientation I₁ M₁ m₁) (o₂ : TangentOrientation I₂ M₂ m₂) (φ : N → M₁ × M₂) :
    Prop :=
  ∀ y (c : Basis (Fin k) ℝ (TangentSpace I y)) (e₁ : Basis (Fin m₁) ℝ (TangentSpace I₁ (φ y).1))
    (e₂ : Basis (Fin m₂) ℝ (TangentSpace I₂ (φ y).2)),
    (∀ i, mfderiv I (I₁.prod I₂) φ y (c i) =
      (e₁.prod e₂).reindex (finSumFinEquiv.trans (finCongr h)) i) →
    (c.orientation = o.toFun y ↔ (e₁.orientation = o₁.toFun (φ y).1 ↔
      e₂.orientation = o₂.toFun (φ y).2))

end TangentOrientation

open Functor.LaxMonoidal MonoidalCategory in
structure TQFT.DimensionalReduction {K : Type v} [Field K] {m r : ℕ}
    {C : OrientedBordismCategory.{u} (m + r)} {C' : OrientedBordismCategory.{u} m}
    {S : DisjointUnionMonoidal C} {S' : DisjointUnionMonoidal C'} (Z : TQFT K S)
    (X : ClosedOrientedManifold.{u} r) (ZX : TQFT K S') where
  prod : ClosedOrientedManifold.{u} m → ClosedOrientedManifold.{u} (m + r)
  prodDiffeo : ∀ Y, Diffeomorph (𝓡 (m + r)) ((𝓡 r).prod (𝓡 m)) (prod Y) (X × Y) ∞
  isProductOrientation : ∀ Y, (prod Y).orientation.IsProductOrientation (add_comm r m)
    X.orientation Y.orientation (prodDiffeo Y)
  iso : ∀ Y, ZX.toFunctor.obj Y ≅ Z.toFunctor.obj (prod Y)
  map_eq : ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} m} (W : Cobordism Y₀ Y₁)
    (W' : Cobordism (prod Y₀) (prod Y₁))
    (φ : Diffeomorph (𝓑 (m + r)) ((𝓡 r).prod (𝓑 m)) W'.W (X × W.W) ∞),
    W'.orientation.IsProductOrientation (by omega) X.orientation W.orientation φ →
    (∀ y, φ (W'.inclIn y) = Prod.map id W.inclIn (prodDiffeo Y₀ y)) →
    (∀ y, φ (W'.inclOut y) = Prod.map id W.inclOut (prodDiffeo Y₁ y)) →
    ZX.toFunctor.map W.toClass ≫ (iso Y₁).hom = (iso Y₀).hom ≫ Z.toFunctor.map W'.toClass
  map_tensor : ∀ Y Y' : ClosedOrientedManifold.{u} m,
    ∃ (V : Cobordism (prod (S'.monoidal.tensorObj Y Y')) (S.monoidal.tensorObj (prod Y) (prod Y')))
      (φ : prod (S'.monoidal.tensorObj Y Y') → S.monoidal.tensorObj (prod Y) (prod Y')),
      V.IsMappingCylinderFun φ ∧
      (∀ x y, φ ((prodDiffeo (S'.monoidal.tensorObj Y Y')).symm (x, S'.inl Y Y' y)) =
        S.inl _ _ ((prodDiffeo Y).symm (x, y))) ∧
      (∀ x y, φ ((prodDiffeo (S'.monoidal.tensorObj Y Y')).symm (x, S'.inr Y Y' y)) =
        S.inr _ _ ((prodDiffeo Y').symm (x, y))) ∧
      μ ZX.toFunctor (Y : S'.Cob) Y' ≫ (iso (S'.monoidal.tensorObj Y Y')).hom ≫
          Z.toFunctor.map V.toClass =
        ((iso Y).hom ⊗ₘ (iso Y').hom) ≫ μ Z.toFunctor (prod Y : S.Cob) (prod Y')
  map_unit : ∃ (V : Cobordism (prod S'.monoidal.tensorUnit) S.monoidal.tensorUnit)
      (φ : prod S'.monoidal.tensorUnit → S.monoidal.tensorUnit), V.IsMappingCylinderFun φ ∧
    ε ZX.toFunctor ≫ (iso S'.monoidal.tensorUnit).hom ≫ Z.toFunctor.map V.toClass = ε Z.toFunctor
