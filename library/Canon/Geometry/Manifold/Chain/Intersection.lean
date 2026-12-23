import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.BigOperators.Finprod
import Canon.Geometry.Manifold.Chain.Intersection.RealBlowUp


open Set Filter
open scoped Manifold ContDiff Topology Bundle

universe u

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

section Transversal

variable {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {G : ι → Type*} [∀ i, TopologicalSpace (G i)] (K : ∀ i, ModelWithCorners ℝ (F i) (G i))
  {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace (G i) (A i)]
  [Bundle.RiemannianBundle (fun x : X ↦ TangentSpace I x)]

def IsTransverseIntersection (f : ∀ i, A i → X) : Prop :=
  (∀ i, IsSmoothEmbedding (K i) I ∞ (f i)) ∧ ∀ (p : ∀ i, A i) (x : X), (∀ i, f i (p i) = x) →
    (∀ i, MDifferentiableAt (K i) I (f i) (p i)) ∧
      iSupIndep fun i ↦
        (LinearMap.range (mfderiv (K i) I (f i) (p i) : TangentSpace (K i) (p i) →ₗ[ℝ]
          TangentSpace I (f i (p i))) : Submodule ℝ (TangentSpace I x))ᗮ

end Transversal

noncomputable def cornerTangent {n : ℕ} (x : EuclideanQuadrant n) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ⨅ (i : Fin n) (_ : x.1 i = 0), LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) i)

variable (X) in
structure OrientedCornerMap (n : ℕ) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanQuadrant n) carrier]
  [isManifold : IsManifold (modelWithCornersEuclideanQuadrant n) ∞ carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  orientation : carrier → Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)
  orientation_coordChange : ∀ p : carrier, ∀ᶠ y in 𝓝 p,
    ∀ e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ⇑e = tangentCoordChange (modelWithCornersEuclideanQuadrant n) y p y →
        Orientation.map (Fin n) e (orientation y) = orientation p
  toFun : carrier → X
  contMDiff_toFun : ContMDiff (modelWithCornersEuclideanQuadrant n) I ∞ toFun

variable (X) in
abbrev GeometricChain (n : ℕ) : Type _ := OrientedCornerMap.{u} I X n →₀ ℚ

namespace OrientedCornerMap

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space
variable {I} {ι : Type*} {m : ι → ℕ}

def IsStrataTransverse (σ : ∀ i, OrientedCornerMap I X (m i)) : Prop :=
  ∀ (p : ∀ i, (σ i).carrier) (x : X), (∀ i, (σ i).toFun (p i) = x) →
    (∀ i, MDifferentiableAt (modelWithCornersEuclideanQuadrant (m i)) I (σ i).toFun (p i)) ∧
      iSupIndep fun i ↦ (Submodule.map (ContinuousLinearMap.toLinearMap
        (@id (EuclideanSpace ℝ (Fin (m i)) →L[ℝ] E)
          (mfderiv (modelWithCornersEuclideanQuadrant (m i)) I (σ i).toFun (p i))))
          (cornerTangent (chartAt (EuclideanQuadrant (m i)) (p i) (p i)))).dualAnnihilator

open Classical in
noncomputable def intersectionSign {a b : ℕ} (oX : X → Orientation ℝ E (Fin (a + b)))
    (σ : OrientedCornerMap I X a) (τ : OrientedCornerMap I X b) (p : σ.carrier) (q : τ.carrier) :
    ℤ :=
  (if σ.orientation p = (EuclideanSpace.basisFun (Fin a) ℝ).toBasis.orientation then 1 else -1) *
    (if τ.orientation q = (EuclideanSpace.basisFun (Fin b) ℝ).toBasis.orientation then 1 else -1) *
      ((SignType.sign (Module.Ray.someVector (oX (σ.toFun p)) (Fin.append
        (fun i ↦ (mfderiv (modelWithCornersEuclideanQuadrant a) I σ.toFun p
          (EuclideanSpace.basisFun (Fin a) ℝ i) : E))
        (fun j ↦ (mfderiv (modelWithCornersEuclideanQuadrant b) I τ.toFun q
          (EuclideanSpace.basisFun (Fin b) ℝ j) : E)))) : SignType) : ℤ)

noncomputable def intersectionNumber {a b : ℕ} (oX : X → Orientation ℝ E (Fin (a + b)))
    (σ : OrientedCornerMap I X a) (τ : OrientedCornerMap I X b) : ℤ :=
  ∑ᶠ (pq : σ.carrier × τ.carrier) (_ : σ.toFun pq.1 = τ.toFun pq.2),
    intersectionSign oX σ τ pq.1 pq.2

end OrientedCornerMap

namespace GeometricChain

variable {I} {ι : Type*} {m : ι → ℕ}

def IsStrataTransverse (c : ∀ i, GeometricChain.{u} I X (m i)) : Prop :=
  ∀ σ : ∀ i, OrientedCornerMap I X (m i), (∀ i, σ i ∈ (c i).support) →
    OrientedCornerMap.IsStrataTransverse σ

noncomputable def intersectionNumber {a b : ℕ} (oX : X → Orientation ℝ E (Fin (a + b)))
    (c : GeometricChain.{u} I X a) (d : GeometricChain.{u} I X b) : ℚ :=
  c.sum fun σ r ↦ d.sum fun τ s ↦ r * s * σ.intersectionNumber oX τ

end GeometricChain

end Manifold
