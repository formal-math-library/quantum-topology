import Canon.Geometry.Manifold.Bordism.Embedded
import Canon.AlgebraicTopology.TQFT.TwoDim.Classification
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Topology.VectorBundle.Basic


universe u

open CategoryTheory Set Bundle Manifold ClosedOrientedManifold AlgebraicTopology MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace ClosedOrientedManifold

/-- A smooth motion of `E`: bijections `Φ_s` of `E`, jointly smooth in `(s, x)` with their inverses.
The curves along which the topology of a classifying space of bordisms is final. -/
structure SmoothMotion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The bijections `Φ_s : E ≃ E`. -/
  toFun : ℝ → E ≃ E
  /-- `(s, x) ↦ Φ_s x` is smooth. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × E => toFun q.1 q.2
  /-- `(s, x) ↦ Φ_s⁻¹ x` is smooth. -/
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × E => (toFun q.1).symm q.2

variable {n : ℕ} {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W : Type u) [NormedAddCommGroup W]
  [NormedSpace ℝ W] (ι₀ : Y₀ → W) (ι₁ : Y₁ → W) (ι₂ : Y₂ → W)

def IsEmbeddedCobordism (B : Cobordism Y₀ Y₁) (e : B.W → W × ℝ) : Prop :=
  ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, W × ℝ) ∞ e ∧ Topology.IsClosedEmbedding e ∧
    (∀ x, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, W × ℝ) e x)) ∧
    (∀ y, e (B.inclIn y) = (ι₀ y, 0)) ∧ (∀ y, e (B.inclOut y) = (ι₁ y, 1)) ∧
    ∀ p, (e p).2 ∈ Icc (0 : ℝ) 1 ∧
      ((e p).2 = 0 → p ∈ range B.inclIn) ∧ ((e p).2 = 1 → p ∈ range B.inclOut)

abbrev EmbeddedCobordism : Type (u + 1) :=
  Σ B : Cobordism Y₀ Y₁, {e : B.W → W × ℝ // IsEmbeddedCobordism W ι₀ ι₁ B e}

def EmbeddedCobordism.Rel (a b : EmbeddedCobordism W ι₀ ι₁) : Prop :=
  ∃ φ : a.1.TwoMorphism b.1, b.2.1 ∘ φ.toDiffeomorph = a.2.1

variable {W ι₀ ι₁ ι₂}

def EmbeddedCobordism.IsCollared (a : EmbeddedCobordism W ι₀ ι₁) : Prop :=
  ∃ ε > (0 : ℝ), range a.2.1 ∩ {p | p.2 < ε} = range ι₀ ×ˢ Ico 0 ε ∧
    range a.2.1 ∩ {p | 1 - ε < p.2} = range ι₁ ×ˢ Ioc (1 - ε) 1

def EmbeddedCobordism.IsGluing (a : EmbeddedCobordism W ι₀ ι₁) (b : EmbeddedCobordism W ι₁ ι₂)
    (c : EmbeddedCobordism W ι₀ ι₂) : Prop :=
  ∃ (f : a.1.W → c.1.W) (g : b.1.W → c.1.W),
    c.2.1 ∘ f = (fun p : W × ℝ => (p.1, p.2 / 2)) ∘ a.2.1 ∧
    c.2.1 ∘ g = (fun p : W × ℝ => (p.1, (p.2 + 1) / 2)) ∘ b.2.1 ∧
    range f ∪ range g = univ ∧
    a.1.orientation.IsPreservedBy c.1.orientation f ∧
    b.1.orientation.IsPreservedBy c.1.orientation g

def EmbeddedCobordism.IsCylinder (a : EmbeddedCobordism W ι₀ ι₀) : Prop :=
  range a.2.1 = range ι₀ ×ˢ Icc 0 1

variable (W ι₀ ι₁)

def BordismClassifyingSpace (_hW : ¬ FiniteDimensional ℝ W) : Type (u + 1) :=
  Quot (EmbeddedCobordism.Rel W ι₀ ι₁)

variable {W ι₀ ι₁} (hW : ¬ FiniteDimensional ℝ W)

instance : TopologicalSpace (BordismClassifyingSpace W ι₀ ι₁ hW) :=
  TopologicalSpace.plotTopology fun q : {q : Σ B : Cobordism Y₀ Y₁,
      (B.W → W × ℝ) × SmoothMotion (W × ℝ) //
      ∀ s, IsEmbeddedCobordism W ι₀ ι₁ q.1 (q.2.2.toFun s ∘ q.2.1)} =>
    fun s : ℝ => (Quot.mk _ ⟨q.1.1, _, q.2 s⟩ : BordismClassifyingSpace W ι₀ ι₁ hW)

def BordismClassifyingSpace.toClass :
    BordismClassifyingSpace W ι₀ ι₁ hW → CobordismClass Y₀ Y₁ :=
  Quot.lift (fun a => a.1.toClass) fun _ _ ⟨φ, _⟩ =>
    Quot.sound ⟨φ.toDiffeomorph, φ.isPreservedBy, φ.comp_inclIn, φ.comp_inclOut⟩

end ClosedOrientedManifold

def TwoCobord.skeletonInclusion (C : OrientedBordismCategory.{u} 1) (c : StandardCircles.{u}) :
    @Functor (TwoCobord C c) _ (ClosedOrientedManifold.{u} 1) C.toCategory :=
  letI := C.toCategory
  { obj := c.obj, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }

namespace Bundle

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (E : X → Type*)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

structure TautologicalIsometry (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (_hW : ¬ FiniteDimensional ℝ W) where
  base : X
  plane : Submodule ℝ W
  finrank_plane : Module.finrank ℝ plane = n
  iso : E base ≃ₗᵢ[ℝ] plane

variable {n E} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (hW : ¬ FiniteDimensional ℝ W)

instance : TopologicalSpace (TautologicalIsometry n E W hW) :=
  TopologicalSpace.plotTopology fun p : {p : ℝ → TautologicalIsometry n E W hW //
      (Continuous fun q : {q : ℝ × W // q.2 ∈ (p q.1).plane} =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (p q.1.1).base
          ((p q.1.1).iso.symm ⟨q.1.2, q.2⟩)) ∧
      Continuous fun q : {q : ℝ × TotalSpace (EuclideanSpace ℝ (Fin n)) E //
          q.2.proj = (p q.1).base} =>
        ((p q.1.1).iso (cast (congrArg E q.2) q.1.2.2) : W)} =>
    p.1

def TautologicalIsometry.fiber (y : Submodule ℝ W) : Set (TautologicalIsometry n E W hW) :=
  {p | p.plane = y}

variable (n E) in
structure IsometricFrame (k : ℕ) (_hk : k ≤ n) where
  base : X
  frame : EuclideanSpace ℝ (Fin (n - k)) →ₗᵢ[ℝ] E base

variable {k : ℕ} {hk : k ≤ n}

instance : TopologicalSpace (IsometricFrame n E k hk) :=
  TopologicalSpace.plotTopology fun p : {p : ℝ → IsometricFrame n E k hk //
      Continuous fun q : ℝ × EuclideanSpace ℝ (Fin (n - k)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (p q.1).base ((p q.1).frame q.2)} => p.1

def IsometricFrame.complement (p : IsometricFrame n E k hk) : Submodule ℝ (E p.base) :=
  (LinearMap.range p.frame.toLinearMap)ᗮ

instance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin k))
    fun p : IsometricFrame n E k hk => p.complement) :=
  .induced (fun v => (v.proj,
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj.base (v.2 : E v.proj.base))) inferInstance

end Bundle

namespace Bundle

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]

def RankTwoThomSpace : Type :=
  Quot fun a b : {v : TotalSpace (EuclideanSpace ℝ (Fin 2)) E // ‖v.2‖ ≤ 1} =>
    ‖a.1.2‖ = 1 ∧ ‖b.1.2‖ = 1

instance : TopologicalSpace (RankTwoThomSpace E) := inferInstanceAs (TopologicalSpace (Quot _))

variable [FiberBundle (EuclideanSpace ℝ (Fin 2)) E]

def fiberThomMap (x : X) :
    C(Quot fun a b : Metric.closedBall (0 : E x) 1 => ‖(a : E x)‖ = 1 ∧ ‖(b : E x)‖ = 1,
      RankTwoThomSpace E) where
  toFun := Quot.lift (fun v => Quot.mk _ ⟨TotalSpace.mk' _ x v.1, mem_closedBall_zero_iff.mp v.2⟩)
    fun _ _ h => Quot.sound h
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (((FiberBundle.continuous_totalSpaceMk _ E x).comp continuous_subtype_val).subtype_mk _))

def IsThomClass (τ : Module.Dual (ZMod 2)
    (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj (ModuleCat.of (ZMod 2) (ZMod 2))).obj
      (TopCat.of (RankTwoThomSpace E)))) : Prop :=
  ∀ x, τ ∘ₗ (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
    (ModuleCat.of _ (ZMod 2))).map (TopCat.ofHom (fiberThomMap E x))).hom ≠ 0

end Bundle
