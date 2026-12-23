import Canon.Geometry.Diffeology.PlotTopology
import Canon.Topology.FiberBundle.Associated
import Canon.Topology.VectorBundle.Framing
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.Matrix

open Bundle Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def embeddedSubmanifolds (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (d : ℕ) :
    Set (Set M) :=
  {W | IsClosed W ∧ Disjoint W (I.boundary M) ∧
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) W,
      IsManifold (𝓡 d) ∞ W ∧ IsSmoothEmbedding (𝓡 d) I ∞ (Subtype.val : W → M)}

def IsSubmanifoldFamily (k d : ℕ) {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] (W : Set (U × M)) : Prop :=
  IsClosed W ∧
  ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (k + d))) W, IsManifold (𝓡 (k + d)) ∞ W ∧
    IsSmoothEmbedding (𝓡 (k + d)) ((𝓡 k).prod I) ∞ (Subtype.val : W → U × M) ∧
    IsSubmersion (𝓡 (k + d)) (𝓡 k) ∞ (fun w : W => w.1.1)

def IsEmbeddedPlot {k d : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) U] (p : U → embeddedSubmanifolds I M d) : Prop :=
  IsSubmanifoldFamily I k d {q : U × M | q.2 ∈ (p q.1 : Set M)}

structure EmbeddedPlot (d : ℕ) where
  dim : ℕ
  Dom : Type
  [top : TopologicalSpace Dom]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Dom]
  [manifold : IsManifold (𝓡 dim) ∞ Dom]
  toFun : Dom → embeddedSubmanifolds I M d
  isPlot : IsEmbeddedPlot I (k := dim) toFun

attribute [instance] EmbeddedPlot.top EmbeddedPlot.charted EmbeddedPlot.manifold

instance (d : ℕ) : TopologicalSpace (embeddedSubmanifolds I M d) :=
  TopologicalSpace.plotTopology fun p : EmbeddedPlot I (M := M) d => p.toFun

def tangentPlane (W : Set M) (x : M) : Submodule ℝ (TangentSpace I x) :=
  Submodule.span ℝ {v | ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ γ ∧ γ 0 = x ∧ (∀ t, γ t ∈ W) ∧
    mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) = v}

variable (M) in
abbrev TangentGrassmannian (d : ℕ) : Type _ :=
  {P : Σ x : M, Submodule ℝ (TangentSpace I x) // Module.rank ℝ P.2 = d}

instance tangentGrassmannianTopology [IsManifold I 1 M] (d : ℕ) :
    TopologicalSpace (TangentGrassmannian I M d) :=
  TopologicalSpace.coinduced
    (fun f : Σ x : M, {v : Fin d → TangentSpace I x // LinearIndependent ℝ v} =>
      (⟨⟨f.1, Submodule.span ℝ (range f.2.1)⟩, by
        rw [rank_span f.2.2]
        simpa only [Cardinal.lift_uzero, Cardinal.mk_fintype, Fintype.card_fin,
          Cardinal.lift_natCast] using Cardinal.mk_range_eq_of_injective f.2.2.injective⟩ :
        TangentGrassmannian I M d))
    (TopologicalSpace.induced
      (fun f : Σ x : M, {v : Fin d → TangentSpace I x // LinearIndependent ℝ v} =>
        (f.1, fun i => (⟨f.1, f.2.1 i⟩ : TangentBundle I M)))
      inferInstance)

def gaussMap (W : Set M) (w : W) : Σ x : M, Submodule ℝ (TangentSpace I x) :=
  ⟨w, tangentPlane I W w⟩

def relGaussMap {U : Type*} (W : Set (U × M)) (w : W) : Σ x : M, Submodule ℝ (TangentSpace I x) :=
  ⟨w.1.2, tangentPlane I {m | (w.1.1, m) ∈ W} w.1.2⟩

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}

structure TangentialStructure (ρ : Y → TangentGrassmannian I M d) (W : Set M) where
  toContinuousMap : C(W, Y)
  lift : ∀ w, (ρ (toContinuousMap w)).1 = gaussMap I W w

structure FamilyTangentialStructure {U : Type*} [TopologicalSpace U]
    (ρ : Y → TangentGrassmannian I M d) (W : Set (U × M)) where
  toContinuousMap : C(W, Y)
  lift : ∀ w, (ρ (toContinuousMap w)).1 = relGaussMap I W w

def StructuredSubmanifolds (ρ : Y → TangentGrassmannian I M d) : Type _ :=
  Σ W : embeddedSubmanifolds I M d, TangentialStructure I ρ W

structure StructuredPlot (ρ : Y → TangentGrassmannian I M d) where
  toEmbeddedPlot : EmbeddedPlot I (M := M) d
  toFun : ∀ u, TangentialStructure I ρ (toEmbeddedPlot.toFun u)
  family : ∃ θ : FamilyTangentialStructure I ρ {q : toEmbeddedPlot.Dom × M |
    q.2 ∈ (toEmbeddedPlot.toFun q.1 : Set M)}, ∀ q,
      θ.toContinuousMap q = (toFun q.1.1).toContinuousMap ⟨q.1.2, q.2⟩

instance (ρ : Y → TangentGrassmannian I M d) : TopologicalSpace (StructuredSubmanifolds I ρ) :=
  TopologicalSpace.plotTopology fun P : StructuredPlot I ρ => fun u =>
    (⟨P.toEmbeddedPlot.toFun u, P.toFun u⟩ : StructuredSubmanifolds I ρ)

def framePlane {d m : ℕ} (A : {A : Matrix (Fin m) (Fin d) ℝ // Function.Injective A.mulVec}) :
    {V : Submodule ℝ (Fin m → ℝ) // Module.finrank ℝ V = d} :=
  ⟨LinearMap.range A.1.mulVecLin, by
    rw [LinearMap.finrank_range_of_inj (by rw [Matrix.coe_mulVecLin]; exact A.2),
      Module.finrank_fin_fun]⟩

instance grassmannianTopology (d m : ℕ) :
    TopologicalSpace {V : Submodule ℝ (Fin m → ℝ) // Module.finrank ℝ V = d} :=
  TopologicalSpace.coinduced (framePlane (d := d) (m := m)) inferInstance

structure EquivariantGrassmannMap (d m : ℕ) (X : Type*) [TopologicalSpace X]
    [MulAction (GL (Fin m) ℝ) X] [ContinuousSMul (GL (Fin m) ℝ) X] where
  toFun : X → {V : Submodule ℝ (Fin m → ℝ) // Module.finrank ℝ V = d}
  map_smul : ∀ (g : GL (Fin m) ℝ) χ,
    (toFun (g • χ)).1 = (toFun χ).1.map (Matrix.GeneralLinearGroup.toLin g : _ →ₗ[ℝ] _)
  continuous_toFun : Continuous toFun

variable [FiniteDimensional ℝ E] {m : ℕ} [IsManifold I 1 M]

def EquivariantGrassmannMap.induced {X : Type*} [TopologicalSpace X]
    [MulAction (GL (Fin m) ℝ) X] [ContinuousSMul (GL (Fin m) ℝ) X]
    (ξ : EquivariantGrassmannMap d m X) (h : Module.finrank ℝ E = m) :
    (frameBundle E (TangentSpace I : M → Type _) h).Associated X → TangentGrassmannian I M d :=
  Quot.lift (fun p => ⟨⟨p.1.proj, (ξ.toFun p.2).1.map p.1.2.toLinearMap⟩,
      (Module.finrank_eq_rank ℝ ((ξ.toFun p.2).1.map p.1.2.toLinearMap)).symm.trans <|
        congrArg _ ((LinearEquiv.finrank_map_eq _ _).trans (ξ.toFun p.2).2)⟩) <| by
    rintro ⟨⟨x, e⟩, χ⟩ _ ⟨g, rfl⟩
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    change (ξ.toFun χ).1.map e.toLinearMap =
      (ξ.toFun (g⁻¹ • χ)).1.map (((FrameBundle.toGL m).symm g).trans e).toLinearMap
    symm
    have key : ((FrameBundle.toGL m).symm g : (Fin m → ℝ) →ₗ[ℝ] _) ∘ₗ
        (Matrix.GeneralLinearGroup.toLin g⁻¹ : (Fin m → ℝ) →ₗ[ℝ] _) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      change (Matrix.GeneralLinearGroup.toLin g : (Fin m → ℝ) →ₗ[ℝ] _)
        ((Matrix.GeneralLinearGroup.toLin g⁻¹ : (Fin m → ℝ) →ₗ[ℝ] _) v) = v
      rw [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
        Units.val_one, Module.End.one_apply]
    rw [ξ.map_smul, LinearEquiv.coe_trans, Submodule.map_comp]
    congr 1
    exact (Submodule.map_comp _ _ _).symm.trans (by rw [key, Submodule.map_id])

abbrev EquivariantStructuredSubmanifolds {X : Type*} [TopologicalSpace X]
    [MulAction (GL (Fin m) ℝ) X] [ContinuousSMul (GL (Fin m) ℝ) X]
    (ξ : EquivariantGrassmannMap d m X) (h : Module.finrank ℝ E = m) : Type _ :=
  StructuredSubmanifolds I (ξ.induced I (M := M) h)

end Manifold
