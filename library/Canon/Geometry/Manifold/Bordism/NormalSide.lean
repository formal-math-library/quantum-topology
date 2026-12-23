import Canon.Geometry.Manifold.Bordism.NormalSide.Sign
import Canon.Geometry.Manifold.Bordism.NormalSide.Cobordism

noncomputable section

universe u

namespace NormalSide

open Set Topology Filter
open scoped Manifold ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- On connected `Y`, along a smooth embedding with continuous orientations, a positive normal
pointing inward at one point gives one pointing inward at every point. -/
theorem positiveNormalPointsInward_of_normalIn [ConnectedSpace Y]
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (y₀ : Y)
    (h₀ : ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y₀ w ∧
      PointsOutward (𝓑 n) (ι y₀) (-w)) :
    PositiveNormalPointsInward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι :=
  lemmaIn_of_outLocallyConstant outLocallyConstant ‹_› o σ ι hι y₀ h₀

/-- On connected `Y`, along a smooth embedding with continuous orientations, a positive normal
pointing inward at one point makes every positive normal at every point point inward. -/
theorem pointsOutward_neg_of_normalIn [ConnectedSpace Y]
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (y₀ : Y)
    (h₀ : ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y₀ w ∧
      PointsOutward (𝓑 n) (ι y₀) (-w)) (y : Y) (w : TangentSpace (𝓑 n) (ι y))
    (hw : IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w) :
    PointsOutward (𝓑 n) (ι y) (-w) :=
  lemmaInEvery_of (lemmaIn_of_outLocallyConstant outLocallyConstant) inAtPoint ‹_› o σ ι hι y₀
    h₀ y w hw

/-- Along a smooth embedding onto a union of boundary components, with continuous orientations, a
positive normal pointing outward at one point gives, at every point of the same boundary
component, one pointing outward, and every positive normal there points outward. -/
theorem normalOut_of_mem_connectedComponentIn
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι)
    (hcomp : ∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) (y₀ : Y)
    (h₀ : ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y₀ w ∧
      PointsOutward (𝓑 n) (ι y₀) w) (y : Y)
    (hy : ι y ∈ connectedComponentIn ((𝓑 n).boundary M) (ι y₀)) :
    (∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w ∧ PointsOutward (𝓑 n) (ι y) w) ∧
      ∀ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) w :=
  lemmaOut_of_outLocallyConstant outLocallyConstant o σ ι hι hcomp y₀ h₀ y hy

/-- On connected `Y`, along a smooth embedding with continuous orientations, a positive normal
pointing outward at one point gives one pointing outward at every point. -/
theorem positiveNormalPointsOutward_of_normalOut [ConnectedSpace Y]
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (y₀ : Y)
    (h₀ : ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y₀ w ∧
      PointsOutward (𝓑 n) (ι y₀) w) :
    PositiveNormalPointsOutward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι :=
  lemmaOutConn_of_outLocallyConstant outLocallyConstant ‹_› o σ ι hι y₀ h₀

/-- For connected closed `Y`, along a smooth embedding onto a union of boundary components, `ι`
is an in-boundary iff some positive normal at some point points inward, iff every positive
normal at every point does. -/
theorem isInBoundary_iff [ConnectedSpace Y]
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    [CompactSpace Y] (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι)
    (hcomp : ∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) :
    (IsInBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∃ y, ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w ∧
        PointsOutward (𝓑 n) (ι y) (-w)) ∧
    (IsInBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∀ y w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) (-w)) :=
  (boundaryIff_of_outLocallyConstant outLocallyConstant).1 ‹_› o σ ι ‹_› hι hcomp

/-- For connected closed `Y`, along a smooth embedding onto a union of boundary components, `ι`
is an out-boundary iff some positive normal at some point points outward, iff every positive
normal at every point does. -/
theorem isOutBoundary_iff [ConnectedSpace Y]
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    [CompactSpace Y] (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι)
    (hcomp : ∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) :
    (IsOutBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∃ y, ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w ∧
        PointsOutward (𝓑 n) (ι y) w) ∧
    (IsOutBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∀ y w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) w) :=
  (boundaryIff_of_outLocallyConstant outLocallyConstant).2 ‹_› o σ ι ‹_› hι hcomp

/-- Along a smooth embedding into the boundary, some positive normal points outward at every
point iff `σ` is the boundary orientation of `Cobordism` (outward normal last). -/
theorem positiveNormalPointsOutward_iff_isBoundaryOrientation
    (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M)
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (hr : range ι ⊆ (𝓑 n).boundary M) :
    PositiveNormalPointsOutward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      o.IsBoundaryOrientation ι σ.toFun :=
  lemmaCobOut o σ ι hι hr

/-- The outgoing end of every cobordism is an out-boundary for the orientations carried. -/
theorem isOutBoundary_inclOut {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) :
    IsOutBoundary (𝓑 n) (𝓡 n) W.orientation.toFun Y₁.orientation.toFun W.inclOut :=
  cobOut W

end NormalSide
