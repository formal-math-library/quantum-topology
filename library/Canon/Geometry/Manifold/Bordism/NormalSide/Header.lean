import Canon.Geometry.Manifold.Bordism.NormalSide.Prelude
import Canon.Geometry.Manifold.Bordism.DisjointUnion

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

universe u

namespace NormalSide

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- Some positive normal to `ι` at `y` points outward. -/
def NormalOut (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) (y : Y) : Prop :=
  ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w ∧ PointsOutward (𝓑 n) (ι y) w

/-- Some positive normal to `ι` at `y` points inward. -/
def NormalIn (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) (y : Y) : Prop :=
  ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w ∧ PointsOutward (𝓑 n) (ι y) (-w)

variable (n M Y)

/-- On connected `Y` with continuous orientations, along a smooth embedding, a positive normal
pointing inward at one point gives one pointing inward at every point. A smooth embedding is a
slice in charts of `M`, so it cannot touch the boundary at a single point: one that meets the
boundary lies in it, by `forall_mem_boundary`. -/
def LemmaIn : Prop :=
  ConnectedSpace Y → ∀ (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M), Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    ∀ y₀, NormalIn o.toFun σ.toFun ι y₀ → PositiveNormalPointsInward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι

/-- The same with every positive normal at every point: all of them point inward. -/
def LemmaInEvery : Prop :=
  ConnectedSpace Y → ∀ (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M), Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    ∀ y₀, NormalIn o.toFun σ.toFun ι y₀ →
    ∀ y w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) (-w)

/-- At every point of the component some positive
normal points outward, and every one does. -/
def LemmaOut : Prop :=
  ∀ (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n)
    (ι : Y → M), Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    (∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) →
    ∀ y₀, NormalOut o.toFun σ.toFun ι y₀ →
    ∀ y, ι y ∈ connectedComponentIn ((𝓑 n).boundary M) (ι y₀) →
      NormalOut o.toFun σ.toFun ι y ∧
      ∀ w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) w

/-- The mirror of the in-boundary lemma: on connected `Y` with continuous orientations, along a
smooth embedding, a positive normal pointing outward at one point gives one pointing outward at
every point. -/
def LemmaOutConn : Prop :=
  ConnectedSpace Y → ∀ (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M), Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    ∀ y₀, NormalOut o.toFun σ.toFun ι y₀ →
      PositiveNormalPointsOutward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι

/-- In-boundaries of connected closed `Y`: under the printed clauses, `ι` is an in-boundary iff
some positive normal at some point points inward, iff every positive normal at every point
does. -/
def InBoundaryIff : Prop :=
  ConnectedSpace Y → ∀ (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M), CompactSpace Y →
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    (∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) →
    (IsInBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔ ∃ y, NormalIn o.toFun σ.toFun ι y) ∧
    (IsInBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∀ y w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) (-w))

/-- Out-boundaries of connected closed `Y`: under the printed clauses, `ι` is an out-boundary
iff some positive normal at some point points outward, iff every positive normal at every point
does. -/
def OutBoundaryIff : Prop :=
  ConnectedSpace Y → ∀ (o : TangentOrientation (𝓑 n) M (n + 1))
    (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M), CompactSpace Y →
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι →
    (∀ y, connectedComponentIn ((𝓑 n).boundary M) (ι y) ⊆ range ι) →
    (IsOutBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔ ∃ y, NormalOut o.toFun σ.toFun ι y) ∧
    (IsOutBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∀ y w, IsPositiveNormal (𝓑 n) (𝓡 n) o.toFun σ.toFun ι y w → PointsOutward (𝓑 n) (ι y) w)

/-- Out-boundaries against the boundary orientation of `Cobordism`: along a smooth embedding
into the boundary, some positive normal points outward at every point iff `σ` is the boundary
orientation (outward normal last). -/
def LemmaCobOut : Prop :=
  ∀ (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → range ι ⊆ (𝓑 n).boundary M →
    (PositiveNormalPointsOutward (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      o.IsBoundaryOrientation ι σ.toFun)

/-- The outgoing end of every cobordism is an out-boundary for the orientations carried. -/
def CobOut : Prop :=
  ∀ {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : ClosedOrientedManifold.Cobordism Y₀ Y₁),
    IsOutBoundary (𝓑 n) (𝓡 n) W.orientation.toFun Y₁.orientation.toFun W.inclOut

/-- Header, first: a point at which some vector points outward lies on the boundary. -/
def BoundaryOfOutward : Prop :=
  ∀ (x : M) (w : TangentSpace (𝓑 n) x), PointsOutward (𝓑 n) x w → x ∈ (𝓑 n).boundary M

/-- Header, second: at one point, if one positive normal points outward, every one does. -/
def OutAtPoint : Prop :=
  ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) (y : Y)
    (w w' : TangentSpace (𝓑 n) (ι y)), IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w →
    IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w' → PointsOutward (𝓑 n) (ι y) w →
    PointsOutward (𝓑 n) (ι y) w'

/-- Header, third: at one point, if one positive normal points inward, every one does. -/
def InAtPoint : Prop :=
  ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) (y : Y)
    (w w' : TangentSpace (𝓑 n) (ι y)), IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w →
    IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w' → PointsOutward (𝓑 n) (ι y) (-w) →
    PointsOutward (𝓑 n) (ι y) (-w')

/-- Header, fourth: at one point, no positive normal points outward while another points
inward. -/
def NotOutAndIn : Prop :=
  ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M) (y : Y)
    (w w' : TangentSpace (𝓑 n) (ι y)), IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w →
    IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w' → PointsOutward (𝓑 n) (ι y) w →
    PointsOutward (𝓑 n) (ι y) (-w') → False

/-- Header, fifth (first half): along a smooth embedding, at every point some positive normal
exists, for any orientations. -/
def PositiveNormalExists : Prop :=
  ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → ∀ y, ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w

/-- Header, fifth (its first step): a smooth embedding has injective derivative at every point. -/
def MfderivInjective : Prop :=
  ∀ ι : Y → M, Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → ∀ y,
    Function.Injective (mfderiv (𝓡 n) (𝓑 n) ι y)

/-- Header, fifth: along a smooth embedding, at a point landing on the boundary some positive
normal points outward or inward, for any orientations. -/
def NormalExists : Prop :=
  ∀ (o : ∀ x : M, Orientation ℝ (TangentSpace (𝓑 n) x) (Fin (n + 1)))
    (σ : ∀ y : Y, Orientation ℝ (TangentSpace (𝓡 n) y) (Fin n)) (ι : Y → M),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → ∀ y, ι y ∈ (𝓑 n).boundary M →
    ∃ w, IsPositiveNormal (𝓑 n) (𝓡 n) o σ ι y w ∧
      (PointsOutward (𝓑 n) (ι y) w ∨ PointsOutward (𝓑 n) (ι y) (-w))

/-- Header, sixth: along a smooth embedding, with continuous orientations, whether a positive
normal points outward is locally constant on the points that land on the boundary. -/
def OutLocallyConstant : Prop :=
  ∀ (o : TangentOrientation (𝓑 n) M (n + 1)) (σ : TangentOrientation (𝓡 n) Y n) (ι : Y → M),
    Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → ∀ y₀, ι y₀ ∈ (𝓑 n).boundary M →
    ∀ᶠ y in 𝓝 y₀, ι y ∈ (𝓑 n).boundary M →
      (NormalOut o.toFun σ.toFun ι y ↔ NormalOut o.toFun σ.toFun ι y₀)

/-- Header, seventh: along a smooth embedding, the points that land on the boundary form an open
set, as the embedding is a slice in charts of `M`. -/
def BoundaryPreimageOpen : Prop :=
  ∀ ι : Y → M, Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι → IsOpen (ι ⁻¹' (𝓑 n).boundary M)

variable {n M Y}

/-- Along a smooth embedding into a manifold modelled on the half-space, the points that land on
the boundary form a closed set. -/
theorem isClosed_boundary_preimage {ι : Y → M} (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) :
    IsClosed (ι ⁻¹' (𝓑 n).boundary M) :=
  ((𝓑 n).isClosed_boundary (M := M) (n := ∞) (by simp)).preimage hι.contMDiff.continuous

/-- On connected `Y`, along a smooth embedding that lands on the boundary at one point, every point
lands on the boundary. -/
theorem forall_mem_boundary (h7 : BoundaryPreimageOpen n M Y) [ConnectedSpace Y] {ι : Y → M}
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) {y₀ : Y} (hb₀ : ι y₀ ∈ (𝓑 n).boundary M) :
    ∀ z, ι z ∈ (𝓑 n).boundary M :=
  eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨isClosed_boundary_preimage hι, h7 ι hι⟩ ⟨y₀, hb₀⟩)

/-- On connected `Y` landing on the boundary, some positive normal points outward at one point iff
it does at every point. -/
theorem normalOut_const (h6 : OutLocallyConstant n M Y) [ConnectedSpace Y]
    {o : TangentOrientation (𝓑 n) M (n + 1)} {σ : TangentOrientation (𝓡 n) Y n} {ι : Y → M}
    (hι : Manifold.IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ ι) (hbd : ∀ z, ι z ∈ (𝓑 n).boundary M)
    {y₀ y : Y} (h : NormalOut o.toFun σ.toFun ι y₀) : NormalOut o.toFun σ.toFun ι y :=
  const_of_locally isPreconnected_univ (NormalOut o.toFun σ.toFun ι)
    (fun z _ => by
      filter_upwards [h6 o σ ι hι z (hbd z)] with z' hz' _
      exact hz' (hbd z'))
    (mem_univ y₀) (mem_univ y) h

/-- The out-boundary lemma from the header. -/
theorem lemmaOut_of_header (h1 : BoundaryOfOutward n M) (h2 : OutAtPoint n M Y)
    (h6 : OutLocallyConstant n M Y) : LemmaOut n M Y := by
  intro o σ ι hι hcomp y₀ ⟨w₀, hpos₀, hout₀⟩ y hy
  have hb₀ : ι y₀ ∈ (𝓑 n).boundary M := h1 _ _ hout₀
  have hsub : ι ⁻¹' connectedComponentIn ((𝓑 n).boundary M) (ι y₀) ⊆
      ι ⁻¹' (𝓑 n).boundary M := preimage_mono (connectedComponentIn_subset _ _)
  have hs := preimage_preconnected hι.isEmbedding isPreconnected_connectedComponentIn
    (hcomp y₀)
  have hy₀ : y₀ ∈ ι ⁻¹' connectedComponentIn ((𝓑 n).boundary M) (ι y₀) :=
    mem_connectedComponentIn hb₀
  have hN : NormalOut o.toFun σ.toFun ι y :=
    const_of_locally hs (NormalOut o.toFun σ.toFun ι)
      (fun z hz => by
        filter_upwards [h6 o σ ι hι z (hsub hz)] with z' hz' hz's
        exact hz' (hsub hz's))
      hy₀ hy ⟨w₀, hpos₀, hout₀⟩
  obtain ⟨w', hpos', hout'⟩ := hN
  exact ⟨⟨w', hpos', hout'⟩, fun w hpos => h2 o.toFun σ.toFun ι y w' w hpos' hpos hout'⟩

/-- The connected out-boundary lemma from the header. -/
theorem lemmaOutConn_of_header (h1 : BoundaryOfOutward n M) (h6 : OutLocallyConstant n M Y)
    (h7 : BoundaryPreimageOpen n M Y) : LemmaOutConn n M Y := by
  intro hY o σ ι hι y₀ h₀ y
  obtain ⟨w₀, hpos₀, hout₀⟩ := h₀
  have hbd := forall_mem_boundary h7 hι (h1 _ _ hout₀)
  exact normalOut_const h6 hι hbd ⟨w₀, hpos₀, hout₀⟩

/-- The in-boundary lemma from the header. -/
theorem lemmaIn_of_header (h1 : BoundaryOfOutward n M) (h4 : NotOutAndIn n M Y)
    (h5 : NormalExists n M Y) (h6 : OutLocallyConstant n M Y)
    (h7 : BoundaryPreimageOpen n M Y) : LemmaIn n M Y := by
  intro hY o σ ι hι y₀ ⟨w₀, hpos₀, hin₀⟩ y
  have hbd := forall_mem_boundary h7 hι (h1 _ _ hin₀)
  have hnot₀ : ¬ NormalOut o.toFun σ.toFun ι y₀ := fun ⟨w, hpos, hout⟩ =>
    h4 o.toFun σ.toFun ι y₀ w w₀ hpos hpos₀ hout hin₀
  have hnot : ¬ NormalOut o.toFun σ.toFun ι y := fun hy => hnot₀ (normalOut_const h6 hι hbd hy)
  obtain ⟨w, hpos, hout | hin⟩ := h5 o.toFun σ.toFun ι hι y (hbd y)
  · exact absurd ⟨w, hpos, hout⟩ hnot
  · exact ⟨w, hpos, hin⟩

/-- The every-normal form of the in-boundary lemma, from the in-boundary lemma. -/
theorem lemmaInEvery_of (hIn : LemmaIn n M Y) (h3 : InAtPoint n M Y) : LemmaInEvery n M Y := by
  intro hY o σ ι hι y₀ h₀ y w hpos
  obtain ⟨w', hpos', hin'⟩ := hIn hY o σ ι hι y₀ h₀ y
  exact h3 o.toFun σ.toFun ι y w' w hpos' hpos hin'

/-- The in-boundary characterisation from the in-boundary lemmas and the existence of normals. -/
theorem inBoundaryIff_of (hIn : LemmaIn n M Y) (hEv : LemmaInEvery n M Y)
    (h5a : PositiveNormalExists n M Y) : InBoundaryIff n M Y := by
  intro hY o σ ι hK hι hcomp
  obtain ⟨y₀⟩ := hY.toNonempty
  have hsome : IsInBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∃ y, NormalIn o.toFun σ.toFun ι y :=
    ⟨fun h => ⟨y₀, h.2.2.2.2 y₀⟩, fun ⟨y, hy⟩ =>
      ⟨hK, inferInstance, hι, hcomp, hIn hY o σ ι hι y hy⟩⟩
  refine ⟨hsome, ?_⟩
  rw [hsome]
  constructor
  · rintro ⟨y, hy⟩
    exact hEv hY o σ ι hι y hy
  · intro h
    obtain ⟨w, hw⟩ := h5a o.toFun σ.toFun ι hι y₀
    exact ⟨y₀, w, hw, h y₀ w hw⟩

/-- The out-boundary characterisation from the connected out-boundary lemma, the pointwise step
and the existence of normals. -/
theorem outBoundaryIff_of (hOut : LemmaOutConn n M Y) (h2 : OutAtPoint n M Y)
    (h5a : PositiveNormalExists n M Y) : OutBoundaryIff n M Y := by
  intro hY o σ ι hK hι hcomp
  obtain ⟨y₀⟩ := hY.toNonempty
  have hsome : IsOutBoundary (𝓑 n) (𝓡 n) o.toFun σ.toFun ι ↔
      ∃ y, NormalOut o.toFun σ.toFun ι y :=
    ⟨fun h => ⟨y₀, h.2.2.2.2 y₀⟩, fun ⟨y, hy⟩ =>
      ⟨hK, inferInstance, hι, hcomp, hOut hY o σ ι hι y hy⟩⟩
  refine ⟨hsome, ?_⟩
  rw [hsome]
  constructor
  · rintro ⟨y, hy⟩ z w hw
    obtain ⟨w', hw', hout'⟩ := hOut hY o σ ι hι y hy z
    exact h2 o.toFun σ.toFun ι z w' w hw' hw hout'
  · intro h
    obtain ⟨w, hw⟩ := h5a o.toFun σ.toFun ι hι y₀
    exact ⟨y₀, w, hw, h y₀ w hw⟩

end NormalSide
