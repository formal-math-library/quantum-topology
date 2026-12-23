import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Geometry.Manifold.Diffeomorph.DiskBundle
import Canon.Geometry.Manifold.Chain.Intersection
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Topology.ExtendFrom


open Set Filter Metric Topology Manifold
open scoped ContDiff ENNReal

noncomputable section

local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)
local notation "𝕊" d:max => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

attribute [local instance] Manifold.RealBlowUp.topologicalSpace Manifold.RealBlowUp.chartedSpace

abbrev SphereConfigurationSpace (d n : ℕ) : Type :=
  TopCat.configurationSpace (Fin n) ({EuclideanSpace.northPole d}ᶜ : Set (𝕊 d))

def EuclideanSpace.sphereOrientationForm (d : ℕ) (x : 𝔼 (d + 1)) : 𝔼 (d + 1) [⋀^Fin d]→ₗ[ℝ] ℝ :=
  AlternatingMap.curryLeft (n := d) (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det x

namespace SphereConfigurationSpace

variable {d n : ℕ}

def withInfty (c : SphereConfigurationSpace d n) (o : Option (Fin n)) : 𝕊 d :=
  o.elim (EuclideanSpace.northPole d) fun k => (c.1 k).1

def fmCoord (x : Option (Fin n) → 𝕊 d) :
    (Option (Fin n) → 𝕊 d) × (Option (Fin n) → Option (Fin n) → 𝔼 (d + 1)) ×
      (Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ≥0∞) :=
  (x, fun i j => ‖(x j : 𝔼 (d + 1)) - x i‖⁻¹ • ((x j : 𝔼 (d + 1)) - x i),
    fun i j k => edist (x i) (x j) / edist (x i) (x k))

abbrev FultonMacPherson (d n : ℕ) : Type :=
  ↥(closure (range fun c : SphereConfigurationSpace d n => fmCoord (withInfty c)))

namespace FultonMacPherson

def boundary : Set (FultonMacPherson d n) := {p | ¬ Function.Injective p.1.1}

def face (A : Finset (Option (Fin n))) : Set (FultonMacPherson d n) :=
  closure {p | ∀ i j, p.1.1 i = p.1.1 j ↔ i = j ∨ (i ∈ A ∧ j ∈ A)}

def anomalousFace (d n : ℕ) : Set (FultonMacPherson d n) :=
  face (Finset.univ.map Function.Embedding.some)

def gauss (p : FultonMacPherson (d + 1) 2) : 𝕊 d :=
  let v := EuclideanSpace.stereoEquator (d + 1) (p.1.1 (some 1)) -
    EuclideanSpace.stereoEquator (d + 1) (p.1.1 (some 0))
  if h : v = 0 then EuclideanSpace.northPole d else
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩

def gaussMap (p : (boundary : Set (FultonMacPherson (d + 1) 2))) : 𝕊 d :=
  extendFrom (boundary : Set (FultonMacPherson (d + 1) 2))ᶜ gauss p.1

end FultonMacPherson

def sigmaZero (d : ℕ) : Set (𝕊 d × 𝕊 d) :=
  {(EuclideanSpace.northPole d, EuclideanSpace.northPole d)}

def sigmaOne (d : ℕ) : Set (𝕊 d × 𝕊 d) :=
  {p | p.1 = p.2 ∨ p.2 = EuclideanSpace.northPole d ∨ p.1 = EuclideanSpace.northPole d}

def IsPositiveFrame (c : SphereConfigurationSpace d n) (v : Fin n → Fin d → 𝔼 (d + 1)) : Prop :=
  (∀ k a, inner ℝ ((c.1 k).1 : 𝔼 (d + 1)) (v k a) = 0) ∧
    0 < ∏ k, EuclideanSpace.sphereOrientationForm d ((c.1 k).1 : 𝔼 (d + 1)) (v k)

end SphereConfigurationSpace

structure DiskBundle.FultonMacPhersonBundleCore {d : ℕ} {EB HB : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] {J : ModelWithCorners ℝ EB HB} {B : Type*}
    [TopologicalSpace B] [ChartedSpace HB B] (Z : DiskBundle J B d) (n : ℕ) extends
    FiberBundleCore Z.ι B (SphereConfigurationSpace.FultonMacPherson d n) where
  baseSet_eq : baseSet = Z.baseSet
  indexAt_eq : indexAt = Z.indexAt
  coordChange_position : ∀ i j b p k, (coordChange i j b p).1.1 (some k) =
    diffDiskBoundary.sphereAct (Z.coordChange i j b) (p.1.1 (some k))

abbrev NormalizedConfigurationSpace (d n : ℕ) : Type :=
  {y : TopCat.configurationSpace (Fin n) (𝔼 d) //
    (∀ i : Fin n, (i : ℕ) = 0 → y.1 i = 0) ∧ ∑ i, ‖y.1 i‖ ^ 2 = 1}

def NormalizedConfigurationSpace.closureFM (d n : ℕ) :
    Set (SphereConfigurationSpace.FultonMacPherson d n) :=
  closure {p | ∃ y : NormalizedConfigurationSpace d n,
    ∀ k, p.1.1 (some k) = EuclideanSpace.stereoEquatorSymm d (y.1.1 k)}
