import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.Topology.Covering.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Covering.Basic
import Canon.Topology.ThreeManifold.Surgery
import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

open Set Bundle ClosedOrientedManifold QuantumSl2
open scoped Manifold ContDiff TensorProduct LaurentPolynomial

noncomputable section

universe u v

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
local notation "ℂ₂" => ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

namespace TangentOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M'] {m : ℕ}

def frames (o : TangentOrientation I M m) : Set (M × (Fin m → TangentBundle I M)) :=
  {f | ∃ b : Module.Basis (Fin m) ℝ (TangentSpace I f.1), b.orientation = o.toFun f.1 ∧
    ∀ i, (f.2 i).proj = f.1 ∧ b i = (f.2 i).2}

structure SpinStructure (o : TangentOrientation I M m) where
  P : Type u
  [topologicalSpace : TopologicalSpace P]
  proj : P → o.frames
  isDoubleCover : IsDoubleCover proj
  isConnected_fiber : 2 ≤ m → ∀ x : M, IsConnected {q : P | (proj q).1.1 = x}

attribute [instance] SpinStructure.topologicalSpace

def SpinStructure.IsLift {o : TangentOrientation I M m} {o' : TangentOrientation I M' m}
    (σ : SpinStructure.{u} o) (σ' : SpinStructure.{v} o') (j : M → M') (F : σ.P → σ'.P) :
    Prop :=
  Continuous F ∧ ∀ q q', ((σ'.proj (F q) : M' × _) =
    (j (σ.proj q).1.1, tangentMap I I j ∘ (σ.proj q).1.2)) ∧
    (σ.proj q = σ.proj q' → F q = F q' → q = q')

end TangentOrientation

variable {n : ℕ}

structure SpinClosedManifold (n : ℕ) where
  toClosedOrientedManifold : ClosedOrientedManifold.{u} n
  spin : toClosedOrientedManifold.orientation.SpinStructure.{u}

namespace ClosedOrientedManifold.Cobordism

variable {Y₀ Y₁ : ClosedOrientedManifold.{u} n}

def IsNormal {Y W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    (ι : Y → W) (s : ℝ) (y : Y) (w : TangentBundle (𝓑 n) W) : Prop :=
  w.proj = ι y ∧ 0 < s * WithLp.ofLp (Prod.snd w.snd) 0

def IsEndLift {Y : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) (ι : Y → W.W)
    (s : ℝ) (σ : Y.orientation.SpinStructure.{u}) (τ : W.orientation.SpinStructure.{u})
    (F : σ.P × TangentBundle (𝓑 n) W.W → τ.P) : Prop :=
  ContinuousOn F {x | IsNormal ι s (σ.proj x.1).1.1 x.2} ∧
    ∀ x x', IsNormal ι s (σ.proj x.1).1.1 x.2 →
    ((τ.proj (F x) : W.W × _) = (ι (σ.proj x.1).1.1,
      Fin.snoc (α := fun _ => TangentBundle (𝓑 n) W.W)
        (tangentMap (𝓡 n) (𝓑 n) ι ∘ (σ.proj x.1).1.2) x.2)) ∧
    (σ.proj x.1 = σ.proj x'.1 → x.2 = x'.2 → F x = F x' → x = x')

structure SpinStructure (W : Cobordism Y₀ Y₁) (σ₀ : Y₀.orientation.SpinStructure.{u})
    (σ₁ : Y₁.orientation.SpinStructure.{u}) where
  toSpinStructure : W.orientation.SpinStructure.{u}
  liftIn : σ₀.P × TangentBundle (𝓑 n) W.W → toSpinStructure.P
  liftOut : σ₁.P × TangentBundle (𝓑 n) W.W → toSpinStructure.P
  isEndLift_in : W.IsEndLift W.inclIn 1 σ₀ toSpinStructure liftIn
  isEndLift_out : W.IsEndLift W.inclOut (-1) σ₁ toSpinStructure liftOut

variable {σ₀ : Y₀.orientation.SpinStructure.{u}} {σ₁ : Y₁.orientation.SpinStructure.{u}}

def SpinStructure.IsHomVia {W W' : Cobordism Y₀ Y₁} (s : W.SpinStructure σ₀ σ₁)
    (s' : W'.SpinStructure σ₀ σ₁) (φ : W.W → W'.W) : Prop :=
  ∃ F, s.toSpinStructure.IsLift s'.toSpinStructure φ F ∧
    (∀ x, IsNormal W.inclIn 1 (σ₀.proj x.1).1.1 x.2 →
      F (s.liftIn x) = s'.liftIn (x.1, tangentMap (𝓑 n) (𝓑 n) φ x.2)) ∧
    ∀ x, IsNormal W.inclOut (-1) (σ₁.proj x.1).1.1 x.2 →
      F (s.liftOut x) = s'.liftOut (x.1, tangentMap (𝓑 n) (𝓑 n) φ x.2)

end ClosedOrientedManifold.Cobordism

structure SpinCobordism (Y₀ Y₁ : SpinClosedManifold.{u} n) where
  toCobordism : Cobordism Y₀.toClosedOrientedManifold Y₁.toClosedOrientedManifold
  spin : toCobordism.SpinStructure Y₀.spin Y₁.spin

namespace SpinCobordism

variable {Y₀ Y₁ Y₂ : SpinClosedManifold.{u} n}

def Equiv (W W' : SpinCobordism Y₀ Y₁) : Prop :=
  ∃ φ : Diffeomorph (𝓑 n) (𝓑 n) W.toCobordism.W W'.toCobordism.W ∞,
    φ ∘ W.toCobordism.inclIn = W'.toCobordism.inclIn ∧
    φ ∘ W.toCobordism.inclOut = W'.toCobordism.inclOut ∧ W.spin.IsHomVia W'.spin φ

/-- The spin bordism `W` is glued from `W₁` and `W₂` along `Y₁`: the maps `j₁` and `j₂` embed the
pieces, and `F₁` and `F₂` map their spin structures to that of `W` over `j₁` and `j₂`. These maps
keep the spin structures of the ends `Y₀` and `Y₂` and agree over `Y₁`. -/
def IsGluing (W₁ : SpinCobordism Y₀ Y₁) (W₂ : SpinCobordism Y₁ Y₂)
    (W : SpinCobordism Y₀ Y₂) : Prop :=
  ∃ j₁ j₂ F₁ F₂, W₁.toCobordism.IsGluedVia W₂.toCobordism W.toCobordism j₁ j₂ ∧
    W₁.spin.toSpinStructure.IsLift W.spin.toSpinStructure j₁ F₁ ∧
    W₂.spin.toSpinStructure.IsLift W.spin.toSpinStructure j₂ F₂ ∧
    (∀ x, Cobordism.IsNormal W₁.toCobordism.inclIn 1 (Y₀.spin.proj x.1).1.1 x.2 →
      F₁ (W₁.spin.liftIn x) = W.spin.liftIn (x.1, tangentMap (𝓑 n) (𝓑 n) j₁ x.2)) ∧
    (∀ x, Cobordism.IsNormal W₂.toCobordism.inclOut (-1) (Y₂.spin.proj x.1).1.1 x.2 →
      F₂ (W₂.spin.liftOut x) = W.spin.liftOut (x.1, tangentMap (𝓑 n) (𝓑 n) j₂ x.2)) ∧
    ∀ q w w', Cobordism.IsNormal W₁.toCobordism.inclOut (-1) (Y₁.spin.proj q).1.1 w →
      Cobordism.IsNormal W₂.toCobordism.inclIn 1 (Y₁.spin.proj q).1.1 w' →
      tangentMap (𝓑 n) (𝓑 n) j₁ w = tangentMap (𝓑 n) (𝓑 n) j₂ w' →
      F₁ (W₁.spin.liftOut (q, w)) = F₂ (W₂.spin.liftIn (q, w'))

end SpinCobordism

def SpinCobordismClass (Y₀ Y₁ : SpinClosedManifold.{u} n) : Type (u + 1) :=
  Quot (SpinCobordism.Equiv (Y₀ := Y₀) (Y₁ := Y₁))

def SpinClosedManifold.IsDisjointUnion {Y₁ Y₂ Y : SpinClosedManifold.{u} n}
    (i₁ : Y₁.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (i₂ : Y₂.toClosedOrientedManifold → Y.toClosedOrientedManifold)
    (F₁ : Y₁.spin.P → Y.spin.P) (F₂ : Y₂.spin.P → Y.spin.P) : Prop :=
  ClosedOrientedManifold.IsDisjointUnion i₁ i₂ ∧ Y₁.spin.IsLift Y.spin i₁ F₁ ∧
    Y₂.spin.IsLift Y.spin i₂ F₂

def SpinCobordism.IsDisjointUnion {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : SpinClosedManifold.{u} n}
    (V : SpinCobordism Z₀ Z₁) (W : SpinCobordism Y₀ Y₁) (W' : SpinCobordism Y₀' Y₁')
    (a : Y₀.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (a' : Y₀'.toClosedOrientedManifold → Z₀.toClosedOrientedManifold)
    (b : Y₁.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (b' : Y₁'.toClosedOrientedManifold → Z₁.toClosedOrientedManifold)
    (G₀ : Y₀.spin.P → Z₀.spin.P) (G₀' : Y₀'.spin.P → Z₀.spin.P)
    (G₁ : Y₁.spin.P → Z₁.spin.P) (G₁' : Y₁'.spin.P → Z₁.spin.P) : Prop :=
  ∃ (k : W.toCobordism.W → V.toCobordism.W) (k' : W'.toCobordism.W → V.toCobordism.W),
    ∃ F F',
    Manifold.IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k ∧
    Manifold.IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k' ∧
    W.toCobordism.orientation.IsPreservedBy V.toCobordism.orientation k ∧
    W'.toCobordism.orientation.IsPreservedBy V.toCobordism.orientation k' ∧
    IsCompl (range k) (range k') ∧
    k ∘ W.toCobordism.inclIn = V.toCobordism.inclIn ∘ a ∧
    k' ∘ W'.toCobordism.inclIn = V.toCobordism.inclIn ∘ a' ∧
    k ∘ W.toCobordism.inclOut = V.toCobordism.inclOut ∘ b ∧
    k' ∘ W'.toCobordism.inclOut = V.toCobordism.inclOut ∘ b' ∧
    W.spin.toSpinStructure.IsLift V.spin.toSpinStructure k F ∧
    W'.spin.toSpinStructure.IsLift V.spin.toSpinStructure k' F' ∧
    (∀ x, Cobordism.IsNormal W.toCobordism.inclIn 1 (Y₀.spin.proj x.1).1.1 x.2 →
      F (W.spin.liftIn x) = V.spin.liftIn (G₀ x.1, tangentMap (𝓑 n) (𝓑 n) k x.2)) ∧
    (∀ x, Cobordism.IsNormal W'.toCobordism.inclIn 1 (Y₀'.spin.proj x.1).1.1 x.2 →
      F' (W'.spin.liftIn x) = V.spin.liftIn (G₀' x.1, tangentMap (𝓑 n) (𝓑 n) k' x.2)) ∧
    (∀ x, Cobordism.IsNormal W.toCobordism.inclOut (-1) (Y₁.spin.proj x.1).1.1 x.2 →
      F (W.spin.liftOut x) = V.spin.liftOut (G₁ x.1, tangentMap (𝓑 n) (𝓑 n) k x.2)) ∧
    ∀ x, Cobordism.IsNormal W'.toCobordism.inclOut (-1) (Y₁'.spin.proj x.1).1.1 x.2 →
      F' (W'.spin.liftOut x) = V.spin.liftOut (G₁' x.1, tangentMap (𝓑 n) (𝓑 n) k' x.2)

