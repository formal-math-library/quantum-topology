import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Homotopy.Basic

open scoped Manifold ContDiff
open Set Topology

universe u v

noncomputable section

namespace HQFT

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

structure ManifoldOrientation (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] where
  sign : M → ℤˣ
  eventually_coherent : ∀ x : M, ∀ᶠ y in 𝓝 x,
    0 < (((sign x * sign y : ℤˣ) : ℤ) : ℝ) * LinearMap.det (tangentCoordChange I x y y : E →ₗ[ℝ] E)

namespace ManifoldOrientation

variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} {N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

def reverse (o : ManifoldOrientation I M) : ManifoldOrientation I M where
  sign y := -o.sign y
  eventually_coherent y := by
    simpa only [mul_neg, neg_mul, neg_neg] using o.eventually_coherent y

def IsPreserving (o : ManifoldOrientation I M) (o' : ManifoldOrientation I N) (f : M → N) : Prop :=
  ∀ m, 0 < (((o.sign m * o'.sign (f m) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show E →L[ℝ] E from mfderiv I I f m).toLinearMap

end ManifoldOrientation

structure PointedClosedManifold (n : ℕ) where
  M : Type u
  [topologicalSpace : TopologicalSpace M]
  [t2Space : T2Space M]
  [compactSpace : CompactSpace M]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [isManifold : IsManifold (𝓡 n) ∞ M]
  orientation : ManifoldOrientation (𝓡 n) M
  basepoints : Set M
  existsUnique_basepoint : ∀ m : M, ∃! p, p ∈ basepoints ∧ p ∈ connectedComponent m

attribute [instance] PointedClosedManifold.topologicalSpace PointedClosedManifold.t2Space
  PointedClosedManifold.compactSpace PointedClosedManifold.chartedSpace
  PointedClosedManifold.isManifold

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

variable (X x n) in
structure XManifold extends PointedClosedManifold.{u} n where
  charMap : C(M, X)
  charMap_basepoint : ∀ p ∈ basepoints, charMap p = x

structure XManifold.XHomeomorph (M N : XManifold.{u} X x n) where
  toDiffeomorph : M.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N.M
  isPreserving : M.orientation.IsPreserving N.orientation toDiffeomorph
  image_basepoints : toDiffeomorph '' M.basepoints = N.basepoints
  charMap_comp : ∀ m, N.charMap (toDiffeomorph m) = M.charMap m

noncomputable def boundaryOrientationDet
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  Matrix.det (Matrix.of fun i : Fin (n + 1) =>
    Fin.cons (-EuclideanSpace.single 0 1 i : ℝ) fun k => A (EuclideanSpace.single k 1) i)

variable (n) in
structure Cobordism where
  W : Type u
  [topologicalSpace : TopologicalSpace W]
  [t2Space : T2Space W]
  [compactSpace : CompactSpace W]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [isManifold : IsManifold (𝓡∂ (n + 1)) ∞ W]
  orientation : ManifoldOrientation (𝓡∂ (n + 1)) W
  base₀ : PointedClosedManifold.{u} n
  base₁ : PointedClosedManifold.{u} n
  incl₀ : base₀.M → W
  incl₁ : base₁.M → W
  isClosedEmbedding₀ : IsClosedEmbedding incl₀
  isClosedEmbedding₁ : IsClosedEmbedding incl₁
  contMDiff₀ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl₀
  contMDiff₁ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incl₁
  disjoint_range : Disjoint (range incl₀) (range incl₁)
  range_union : range incl₀ ∪ range incl₁ = (𝓡∂ (n + 1)).boundary W
  orientation₀ : ∀ m, (((orientation.sign (incl₀ m) * base₀.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
    boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) incl₀ m) < 0
  orientation₁ : ∀ m, 0 < (((orientation.sign (incl₁ m) * base₁.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
    boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) incl₁ m)

attribute [instance] Cobordism.topologicalSpace Cobordism.t2Space Cobordism.compactSpace
  Cobordism.chartedSpace Cobordism.isManifold

variable (X x n) in
structure XCobordism extends Cobordism.{u} n where
  charMap : C(W, X)
  charMap_basepoint₀ : ∀ p ∈ base₀.basepoints, charMap (incl₀ p) = x
  charMap_basepoint₁ : ∀ p ∈ base₁.basepoints, charMap (incl₁ p) = x

namespace XCobordism

def xBase₀ (W : XCobordism.{u} X x n) : XManifold.{u} X x n :=
  { W.base₀ with
    charMap := W.charMap.comp ⟨W.incl₀, W.isClosedEmbedding₀.continuous⟩
    charMap_basepoint := W.charMap_basepoint₀ }

def xBase₁ (W : XCobordism.{u} X x n) : XManifold.{u} X x n :=
  { W.base₁ with
    charMap := W.charMap.comp ⟨W.incl₁, W.isClosedEmbedding₁.continuous⟩
    charMap_basepoint := W.charMap_basepoint₁ }

def reverse (W : XCobordism.{u} X x n) : XCobordism.{u} X x n where
  W := W.W
  orientation := W.orientation.reverse
  base₀ := W.base₁
  base₁ := W.base₀
  incl₀ := W.incl₁
  incl₁ := W.incl₀
  isClosedEmbedding₀ := W.isClosedEmbedding₁
  isClosedEmbedding₁ := W.isClosedEmbedding₀
  contMDiff₀ := W.contMDiff₁
  contMDiff₁ := W.contMDiff₀
  disjoint_range := W.disjoint_range.symm
  range_union := (Set.union_comm _ _).trans W.range_union
  orientation₀ m := by
    simpa only [ManifoldOrientation.reverse, neg_mul, Units.val_neg, Units.val_mul, Int.cast_neg,
      Int.cast_mul, Left.neg_neg_iff] using W.orientation₁ m
  orientation₁ m := by
    simpa only [ManifoldOrientation.reverse, neg_mul, Units.val_neg, Units.val_mul, Int.cast_neg,
      Int.cast_mul, Left.neg_pos_iff] using W.orientation₀ m
  charMap := W.charMap
  charMap_basepoint₀ := W.charMap_basepoint₁
  charMap_basepoint₁ := W.charMap_basepoint₀

structure XHomeomorph (W W' : XCobordism.{u} X x n) where
  toDiffeomorph : W.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W'.W
  isPreserving : W.orientation.IsPreserving W'.orientation toDiffeomorph
  base₀ : W.xBase₀.XHomeomorph W'.xBase₀
  base₁ : W.xBase₁.XHomeomorph W'.xBase₁
  incl₀_comp : ∀ m, toDiffeomorph (W.incl₀ m) = W'.incl₀ (base₀.toDiffeomorph m)
  incl₁_comp : ∀ m, toDiffeomorph (W.incl₁ m) = W'.incl₁ (base₁.toDiffeomorph m)
  charMap_comp : ∀ w, W'.charMap (toDiffeomorph w) = W.charMap w

structure Gluing (W₀ W₁ W : XCobordism.{u} X x n) (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) where
  j₀ : W₀.W → W.W
  j₁ : W₁.W → W.W
  isClosedEmbedding₀ : IsClosedEmbedding j₀
  isClosedEmbedding₁ : IsClosedEmbedding j₁
  contMDiff₀ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j₀
  contMDiff₁ : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j₁
  isPreserving₀ : W₀.orientation.IsPreserving W.orientation j₀
  isPreserving₁ : W₁.orientation.IsPreserving W.orientation j₁
  glue : ∀ m, j₀ (W₀.incl₁ m) = j₁ (W₁.incl₀ (f.toDiffeomorph m))
  range_inter : range j₀ ∩ range j₁ = range (j₀ ∘ W₀.incl₁)
  range_union : range j₀ ∪ range j₁ = univ
  base₀ : W₀.xBase₀.XHomeomorph W.xBase₀
  base₁ : W₁.xBase₁.XHomeomorph W.xBase₁
  incl₀_comp : ∀ m, j₀ (W₀.incl₀ m) = W.incl₀ (base₀.toDiffeomorph m)
  incl₁_comp : ∀ m, j₁ (W₁.incl₁ m) = W.incl₁ (base₁.toDiffeomorph m)
  charMap₀ : ∀ w, W.charMap (j₀ w) = W₀.charMap w
  charMap₁ : ∀ w, W.charMap (j₁ w) = W₁.charMap w

def basepoints (W : XCobordism.{u} X x n) : Set W.W :=
  W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints

end XCobordism

def Cobordism.CharMapEquiv (W : Cobordism.{u} n) (g g' : C(W.W, X)) : Prop :=
  ∃ (k : ℕ) (e : Fin k → EuclideanSpace ℝ (Fin (n + 1)) → W.W),
    (∀ i, IsOpenEmbedding (e i) ∧ ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 1)) ∞ (e i) ∧
      (∀ v, Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡∂ (n + 1)) (e i) v)) ∧
      range (e i) ⊆ (𝓡∂ (n + 1)).interior W.W) ∧
    Pairwise (fun i j => Disjoint (e i '' Metric.closedBall 0 1) (e j '' Metric.closedBall 0 1)) ∧
    (g.restrict (⋃ i, e i '' Metric.ball 0 1)ᶜ).HomotopicRel
      (g'.restrict (⋃ i, e i '' Metric.ball 0 1)ᶜ) (Subtype.val ⁻¹' (𝓡∂ (n + 1)).boundary W.W)

structure XManifold.Transport {y : X} (α : Path x y) (M : XManifold.{u} X x n) where
  homotopy : C(M.M × unitInterval, X)
  homotopy_zero : ∀ m, homotopy (m, 0) = M.charMap m
  homotopy_basepoint : ∀ p ∈ M.basepoints, ∀ t, homotopy (p, t) = α t

def XManifold.Transport.result {y : X} {α : Path x y} {M : XManifold.{u} X x n}
    (F : M.Transport α) : XManifold.{u} X y n :=
  { M.toPointedClosedManifold with
    charMap := F.homotopy.comp ⟨fun m => (m, 1), by fun_prop⟩
    charMap_basepoint := fun p hp => by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.target] using
        F.homotopy_basepoint p hp 1 }

structure XCobordism.Transport {y : X} (α : Path x y) (W : XCobordism.{u} X x n) where
  homotopy : C(W.W × unitInterval, X)
  homotopy_zero : ∀ w, homotopy (w, 0) = W.charMap w
  homotopy_basepoint : ∀ p ∈ W.basepoints, ∀ t, homotopy (p, t) = α t

def XCobordism.Transport.result {y : X} {α : Path x y} {W : XCobordism.{u} X x n}
    (F : W.Transport α) : XCobordism.{u} X y n :=
  { W.toCobordism with
    charMap := F.homotopy.comp ⟨fun w => (w, 1), by fun_prop⟩
    charMap_basepoint₀ := fun p hp => by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.target] using
        F.homotopy_basepoint _ (Or.inl ⟨p, hp, rfl⟩) 1
    charMap_basepoint₁ := fun p hp => by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Path.target] using
        F.homotopy_basepoint _ (Or.inr ⟨p, hp, rfl⟩) 1 }

variable (X x) in
abbrev XSurface := XCobordism.{u} X x 1

namespace XSurface

def IsDisc (W : XSurface.{u} X x) : Prop :=
  Nonempty (W.W ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

def IsAnnulus (W : XSurface.{u} X x) : Prop :=
  Nonempty (W.W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval)

def IsDiscWithHoles (W : XSurface.{u} X x) : Prop :=
  ∃ (k : ℕ) (c : Fin k → EuclideanSpace ℝ (Fin 2)) (r : Fin k → ℝ),
    (∀ i, 0 < r i ∧ Metric.closedBall (c i) (r i) ⊆ Metric.ball 0 1) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (c i) (r i)) (Metric.closedBall (c j) (r j))) ∧
    Nonempty (W.W ≃ₜ
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, Metric.ball (c i) (r i)))

end XSurface

end HQFT

end
