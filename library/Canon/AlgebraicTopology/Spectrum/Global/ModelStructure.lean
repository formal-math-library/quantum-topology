import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer
import Canon.AlgebraicTopology.ModelCategory.Equivariant.FamilyPair
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Canon.AlgebraicTopology.Spectrum.HInfinity.Wreath
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.GroupTheory.SemidirectProduct


open CategoryTheory OnePoint
open scoped Matrix InnerProductSpace

universe u

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "𝕊" n:max => OnePoint (Fin n → ℝ)

namespace OrthogonalSpectrum

variable {G : Type} [Group G]

def levelFixedPoints (X : OrthogonalSpectrum.{u}) {m : ℕ} (ρ : G →* O(m)) : Set (X.X m) :=
  {x | ∀ g, X.act m (ρ g) x = x}

def levelFixedPointsMap {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) {m : ℕ} (ρ : G →* O(m)) :
    C(X.levelFixedPoints ρ, Y.levelFixedPoints ρ) where
  toFun x := ⟨f.f m x, fun g => (f.f_act m _ _).symm.trans (congrArg (f.f m) (x.2 g))⟩
  continuous_toFun := ((f.continuous_f m).comp continuous_subtype_val).subtype_mk _

def strongLevelFibrations : MorphismProperty OrthogonalSpectrum.{u} := fun _ _ f =>
  ∀ (m : ℕ) (H : Subgroup O(m)), IsClosed (H : Set O(m)) →
    TopCat.IsSerreFibration (TopCat.ofHom (levelFixedPointsMap f H.subtype))

def strongLevelEquivalences : MorphismProperty OrthogonalSpectrum.{u} := fun _ _ f =>
  ∀ (m : ℕ) (H : Subgroup O(m)), IsClosed (H : Set O(m)) →
    (levelFixedPointsMap f H.subtype).IsWeakHomotopyEquiv

def equivariantSphereMaps (X : OrthogonalSpectrum.{u}) {m n : ℕ} (ρW : G →* O(m))
    (ρV : G →* O(n)) : Set C(𝕊 n, X.X (m + n)) :=
  {φ | φ ∞ = X.base (m + n) ∧ ∀ (g : G) (C : O(m + n)),
    (C : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr rfl)) (finSumFinEquiv.trans (finCongr rfl))
        (Matrix.fromBlocks (ρW g).1 0 0 (ρV g).1) →
    ∀ v, φ (OnePoint.map (ρV g : Matrix (Fin n) (Fin n) ℝ).mulVec v) = X.act _ C (φ v)}

def adjointStructureMap (X : OrthogonalSpectrum.{u}) {m n : ℕ} (ρW : G →* O(m))
    (ρV : G →* O(n)) : C(X.levelFixedPoints ρW, X.equivariantSphereMaps ρW ρV) where
  toFun x := ⟨ContinuousMap.curry ⟨fun p => X.σ m n _ rfl p.1 p.2, X.continuous_σ m n _ rfl⟩ x,
    X.σ_infty m n _ rfl x, fun g C hC v => by
      show X.σ m n _ rfl x.1 _ = X.act _ C (X.σ m n _ rfl x.1 v)
      rw [← X.σ_equivariant m n _ rfl (ρW g) (ρV g) C hC, x.2 g]⟩
  continuous_toFun := ((ContinuousMap.curry _).continuous.comp continuous_subtype_val).subtype_mk _

def globalSquareComparison {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) {m n : ℕ} (ρW : G →* O(m))
    (ρV : G →* O(n)) : C(X.levelFixedPoints ρW,
      {p : Y.levelFixedPoints ρW × X.equivariantSphereMaps ρW ρV //
        ∀ v, Y.σ m n _ rfl p.1.1 v = f.f _ (p.2.1 v)}) where
  toFun x := ⟨(levelFixedPointsMap f ρW x, X.adjointStructureMap ρW ρV x),
    fun v => (f.f_σ m n _ rfl x.1 v).symm⟩
  continuous_toFun :=
    ((levelFixedPointsMap f ρW).continuous.prodMk
      (X.adjointStructureMap ρW ρV).continuous).subtype_mk _

def globalFibrations : MorphismProperty OrthogonalSpectrum.{u} := fun _ _ f =>
  strongLevelFibrations f ∧ ∀ (G : Type) [Group G] [TopologicalSpace G], IsCompactLieGroup G →
    ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
      Function.Injective ρW → (globalSquareComparison f ρW ρV).IsWeakHomotopyEquiv

def fGlobalFibrations (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop) :
    MorphismProperty OrthogonalSpectrum.{u} := fun _ _ f =>
  (∀ (m : ℕ), ∀ H ∈ GlobalFamily.orthogonal F m,
    TopCat.IsSerreFibration (TopCat.ofHom (levelFixedPointsMap f H.subtype))) ∧
  ∀ (G : Type) [Group G] [TopologicalSpace G], F G →
    ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
      Function.Injective ρW → (globalSquareComparison f ρW ρV).IsWeakHomotopyEquiv

def IsFOmegaSpectrum (F : ∀ (K : Type) [Group K] [TopologicalSpace K], Prop)
    (X : OrthogonalSpectrum.{u}) : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G], F G →
    ∀ (m n : ℕ) (ρW : G →* O(m)) (ρV : G →* O(n)), Continuous ρW → Continuous ρV →
      Function.Injective ρW → ∀ H : Subgroup G, IsClosed (H : Set G) →
        (X.adjointStructureMap (ρW.comp H.subtype) (ρV.comp H.subtype)).IsWeakHomotopyEquiv

end OrthogonalSpectrum

namespace Equiv.Perm

def wreathLex (k m : ℕ) :
    WreathProduct (Perm (Fin k)) (Fin k) (Perm (Fin m)) →* Perm (Fin (k * m)) :=
  (Equiv.permCongrHom finProdFinEquiv).toMonoidHom.comp WreathProduct.toPerm

end Equiv.Perm

namespace LinearIsometry

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

noncomputable def compactOperatorConj (φ : H →ₗᵢ[ℂ] H')
    (T : compactOperator (RingHom.id ℂ) H H) : compactOperator (RingHom.id ℂ) H' H' :=
  ⟨φ.toContinuousLinearMap ∘L T.1 ∘L ContinuousLinearMap.adjoint φ.toContinuousLinearMap,
    (T.2.comp_clm _).clm_comp _⟩

end LinearIsometry
