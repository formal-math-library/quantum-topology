/-
Pieces of a surface with boundary whose edges cross the boundary.
-/
import Canon.Lemmas.Checks.Manifold.NeatCurve
import Canon.Lemmas.Checks.OpenClosed.TwoFaces
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Lemmas.Manifold.RegularCut

/-!
# Neat pieces of surfaces

A neat piece of a surface with boundary is a subset which in suitable charts is the part of the half
plane where the second coordinate is nonnegative.  It is a surface with corners, and the curve along
which it is cut out is a one-manifold with boundary.

## Main definitions

* `Checks.NeatPiece N`: the neat pieces of the surface `N`.
* `Checks.NeatPiece.Surface`: a neat piece as a surface with corners.
* `Checks.NeatPiece.Edge`: its edge as a one-manifold with boundary.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- A chart of the surface `N` in which the set `K` is the part where the second coordinate is
nonnegative. -/
structure NeatChart (K : Set N) extends
    PartialDiffeomorph (𝓡∂ 2) (𝓡∂ 2) N (EuclideanHalfSpace 2) ∞ where
  mem_iff : ∀ y ∈ source, y ∈ K ↔ 0 ≤ (toFun y).1 1

namespace NeatChart

variable {K : Set N} (c : NeatChart K)

/-- The coordinates of a point. -/
def coord (y : N) : EuclideanSpace ℝ (Fin 2) := (c.toFun y).1

/-- The point with given coordinates. -/
def point (z : EuclideanSpace ℝ (Fin 2)) : N := c.invFun ((𝓡∂ 2).symm z)

/-- The coordinates of the chart. -/
def domain : Set (EuclideanSpace ℝ (Fin 2)) := (𝓡∂ 2).symm ⁻¹' c.target

theorem isOpen_domain : IsOpen c.domain := c.open_target.preimage (𝓡∂ 2).continuous_symm

theorem zero_le_coord (y : N) : 0 ≤ c.coord y 0 := (c.toFun y).2

variable {c}

theorem coord_mem {y : N} (hy : y ∈ c.source) : c.coord y ∈ c.domain := by
  have h : (𝓡∂ 2).symm (c.coord y) = c.toFun y := (𝓡∂ 2).left_inv _
  rw [domain, mem_preimage, h]
  exact c.map_source hy

theorem point_coord {y : N} (hy : y ∈ c.source) : c.point (c.coord y) = y := by
  have h : (𝓡∂ 2).symm (c.coord y) = c.toFun y := (𝓡∂ 2).left_inv _
  rw [point, h]
  exact c.left_inv hy

theorem point_mem {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ c.domain) : c.point z ∈ c.source :=
  c.map_target hz

theorem coord_point {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ c.domain) (h0 : 0 ≤ z 0) :
    c.coord (c.point z) = z := by
  have h : c.toFun (c.invFun ((𝓡∂ 2).symm z)) = (𝓡∂ 2).symm z := c.right_inv hz
  rw [coord, point, h]
  exact HalfSpace.val_symm h0

theorem contMDiffOn_coord :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c.coord c.source :=
  (𝓡∂ 2).contMDiff.comp_contMDiffOn c.contMDiffOn_toFun

theorem contMDiffOn_point :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ c.point (c.domain ∩ range (𝓡∂ 2)) :=
  c.contMDiffOn_invFun.comp ((𝓡∂ 2).contMDiffOn_symm.mono inter_subset_right) fun _ hz => hz.1

theorem continuousOn_coord : ContinuousOn c.coord c.source := contMDiffOn_coord.continuousOn

theorem mdifferentiableAt_coord {y : N} (hy : y ∈ c.source) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c.coord y :=
  (contMDiffOn_coord.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)

/-- The differentials of the coordinates are bijective. -/
theorem bijective_mfderiv_coord {y : N} (hy : y ∈ c.source) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c.coord y) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c.coord y
  have h1 := (contMDiffOn_point (c := c)).mdifferentiableOn (by simp) (c.coord y)
    ⟨coord_mem hy, mem_range_self _⟩
  have h2 := h1.hasMFDerivWithinAt.comp y
    (mdifferentiableAt_coord hy).hasMFDerivAt.hasMFDerivWithinAt (s := c.source)
    fun z hz => ⟨coord_mem hz, mem_range_self _⟩
  have h3 : c.point ∘ c.coord =ᶠ[𝓝 y] id :=
    eventually_of_mem (c.open_source.mem_nhds hy) fun z hz => point_coord hz
  have h4 := (h2.hasMFDerivAt (c.open_source.mem_nhds hy)).congr_of_eventuallyEq h3.symm
  have h5 : Injective L := fun v w hvw => by
    have h6 := hasMFDerivAt_unique h4 (hasMFDerivAt_id y)
    exact (DFunLike.congr_fun h6 v).symm.trans ((congrArg _ hvw).trans (DFunLike.congr_fun h6 w))
  exact ⟨h5, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h5⟩

theorem mem_range_iff {z : EuclideanSpace ℝ (Fin 2)} : z ∈ range (𝓡∂ 2) ↔ 0 ≤ z 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The boundary of the surface is where the first coordinate vanishes. -/
theorem isBoundaryPoint_iff {y : N} (hy : y ∈ c.source) :
    (𝓡∂ 2).IsBoundaryPoint y ↔ c.coord y 0 = 0 := by
  have h : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ c.toFun y :=
    ⟨c.toPartialDiffeomorph, hy, fun _ _ => rfl⟩
  exact (h.isBoundaryPoint_iff (by simp)).trans HalfSpace.mem_boundary_iff

/-- Close to a point on the line where the second coordinate vanishes there are points where it is
negative. -/
theorem notMem_nhds {y : N} (hy : y ∈ c.source) (h : c.coord y 1 = 0) : K ∉ 𝓝 y := by
  intro hK
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c.coord y - t • EuclideanSpace.single 1 1
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = c.coord y := by simp [g]
  have hgr : ∀ t, g t ∈ range (𝓡∂ 2) := fun t => by
    rw [mem_range_iff]
    simpa [g] using c.zero_le_coord y
  have h1 : Tendsto (fun t => c.point (g t)) (𝓝 0) (𝓝 y) := by
    have h2 : ContinuousWithinAt c.point (c.domain ∩ range (𝓡∂ 2)) (g 0) := by
      rw [hg0]
      exact contMDiffOn_point.continuousOn _ ⟨coord_mem hy, mem_range_self _⟩
    have h3 : Tendsto g (𝓝 0) (𝓝[c.domain ∩ range (𝓡∂ 2)] (g 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hg.tendsto 0, ?_⟩
      filter_upwards [hg.continuousAt.eventually (c.isOpen_domain.mem_nhds
        (show g 0 ∈ c.domain by rw [hg0]; exact coord_mem hy))] with t ht
      exact ⟨ht, hgr t⟩
    have h4 := h2.tendsto.comp h3
    rwa [hg0, point_coord hy] at h4
  have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ c.domain :=
    nhdsWithin_le_nhds (hg.continuousAt.eventually (c.isOpen_domain.mem_nhds
      (show g 0 ∈ c.domain by rw [hg0]; exact coord_mem hy)))
  obtain ⟨t, ⟨ht, htK⟩, ht0⟩ := ((h5.and (nhdsWithin_le_nhds (h1.eventually hK))).and
    self_mem_nhdsWithin).exists
  have h6 := (c.mem_iff _ (point_mem ht)).1 htK
  have h7 : c.coord (c.point (g t)) = g t := coord_point ht (mem_range_iff.1 (hgr t))
  change 0 ≤ c.coord (c.point (g t)) 1 at h6
  rw [h7] at h6
  have h8 : g t 1 = -t := by simp [g, h]
  rw [h8] at h6
  exact absurd h6 (not_le.2 (neg_neg_of_pos ht0))

/-- The set is a neighbourhood of the points where the second coordinate is positive. -/
theorem mem_nhds {y : N} (hy : y ∈ c.source) (h : 0 < c.coord y 1) : K ∈ 𝓝 y := by
  have h1 : ContinuousAt (fun z => c.coord z 1) y :=
    (continuous_apply 1 |>.comp (PiLp.continuous_ofLp 2 _)).continuousAt.comp
      (continuousOn_coord.continuousAt (c.open_source.mem_nhds hy))
  filter_upwards [c.open_source.mem_nhds hy, h1.eventually (lt_mem_nhds h)] with z hz hz'
  exact (c.mem_iff z hz).2 hz'.le

variable (c) in
/-- The chart of the piece. -/
def pieceChart : PieceChart (𝓠 2) (𝓡∂ 2) K where
  source := c.source
  domain := c.domain
  coord := c.coord
  param := c.point
  isOpen_source := c.open_source
  isOpen_domain := c.isOpen_domain
  contMDiffOn_coord := contMDiffOn_coord
  contMDiffOn_param := contMDiffOn_point.mono fun _ hz =>
    ⟨hz.1, mem_range_iff.2 (mem_range_quadrant.1 hz.2 0)⟩
  coord_mem x hx := ⟨coord_mem hx.2, mem_range_quadrant.2 (Fin.forall_fin_two.2
    ⟨c.zero_le_coord x, (c.mem_iff x hx.2).1 hx.1⟩)⟩
  param_mem z hz := by
    refine ⟨(c.mem_iff _ (point_mem hz.1)).2 ?_, point_mem hz.1⟩
    change 0 ≤ c.coord (c.point z) 1
    rw [coord_point hz.1 (mem_range_quadrant.1 hz.2 0)]
    exact mem_range_quadrant.1 hz.2 1
  param_coord x hx := point_coord hx.2
  coord_param z hz := coord_point hz.1 (mem_range_quadrant.1 hz.2 0)

end NeatChart

/-- The edge of a subset: its points of which it is no neighbourhood. -/
def edge (K : Set N) : Set N := {x ∈ K | K ∉ 𝓝 x}

namespace NeatChart

open NeatCurve

variable {K : Set N} {c : NeatChart K}

/-- The edge is where the second coordinate vanishes. -/
theorem mem_edge_iff {y : N} (hy : y ∈ c.source) : y ∈ edge K ↔ c.coord y 1 = 0 := by
  refine ⟨fun h => ?_, fun h => ⟨(c.mem_iff y hy).2 h.ge, notMem_nhds hy h⟩⟩
  exact le_antisymm (not_lt.1 fun h' => h.2 (mem_nhds hy h')) ((c.mem_iff y hy).1 h.1)

/-- The coordinates of the points of the first axis. -/
theorem firstAxis_apply (t : EuclideanSpace ℝ (Fin 1)) :
    firstAxis 2 t 0 = t 0 ∧ firstAxis 2 t 1 = 0 := by
  simp [firstAxis]

/-- A point of the edge has the coordinates of its first coordinate. -/
theorem firstAxis_firstCoord {z : EuclideanSpace ℝ (Fin 2)} (h : z 1 = 0) :
    firstAxis 2 (firstCoord 2 z) = z := by
  ext i
  fin_cases i
  · exact (firstAxis_apply _).1.trans (firstCoord_apply_zero z)
  · exact (firstAxis_apply _).2.trans h.symm

variable (c) in
/-- The chart of the edge. -/
def edgeChart : PieceChart (𝓡∂ 1) (𝓡∂ 2) (edge K) where
  source := c.source
  domain := firstAxis 2 ⁻¹' c.domain
  coord y := firstCoord 2 (c.coord y)
  param t := c.point (firstAxis 2 t)
  isOpen_source := c.open_source
  isOpen_domain := c.isOpen_domain.preimage (firstAxis 2).continuous
  contMDiffOn_coord := (firstCoord 2).contMDiff.comp_contMDiffOn contMDiffOn_coord
  contMDiffOn_param := contMDiffOn_point.comp (firstAxis 2).contMDiff.contMDiffOn fun t ht =>
    ⟨ht.1, mem_range_iff.2 ((firstAxis_apply t).1.symm ▸ mem_range_halfLine.1 ht.2)⟩
  coord_mem x hx := by
    have h := firstAxis_firstCoord ((mem_edge_iff hx.2).1 hx.1)
    refine ⟨?_, mem_range_halfLine.2 ?_⟩
    · rw [mem_preimage, h]
      exact coord_mem hx.2
    · rw [firstCoord_apply_zero]
      exact c.zero_le_coord x
  param_mem t ht := by
    have h0 : 0 ≤ firstAxis 2 t 0 := (firstAxis_apply t).1.symm ▸ mem_range_halfLine.1 ht.2
    refine ⟨(mem_edge_iff (point_mem ht.1)).2 ?_, point_mem ht.1⟩
    rw [coord_point ht.1 h0]
    exact (firstAxis_apply t).2
  param_coord x hx := by
    rw [firstAxis_firstCoord ((mem_edge_iff hx.2).1 hx.1)]
    exact point_coord hx.2
  coord_param t ht := by
    rw [coord_point ht.1 ((firstAxis_apply t).1.symm ▸ mem_range_halfLine.1 ht.2)]
    exact firstCoord_firstAxis t
where
  /-- The range of the model of the half line. -/
  mem_range_halfLine {t : EuclideanSpace ℝ (Fin 1)} : t ∈ range (𝓡∂ 1) ↔ 0 ≤ t 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl

end NeatChart

variable (N) in
/-- A **neat piece** of a surface with boundary: a closed subset which in suitable charts is the
part of the half plane where the second coordinate is nonnegative. -/
structure NeatPiece where
  /-- The points of the piece. -/
  carrier : Set N
  isClosed_carrier : IsClosed carrier
  exists_chart : ∀ x ∈ carrier, ∃ c : NeatChart carrier, x ∈ c.source

namespace NeatPiece

variable (K : NeatPiece N)

/-- A neat piece as a surface with corners. -/
def Surface : Type _ := K.carrier

/-- The edge of a neat piece as a one-manifold with boundary. -/
def Edge : Type _ := edge K.carrier

instance : TopologicalSpace K.Surface := inferInstanceAs (TopologicalSpace K.carrier)

instance [T2Space N] : T2Space K.Surface := inferInstanceAs (T2Space K.carrier)

instance [CompactSpace N] : CompactSpace K.Surface :=
  isCompact_iff_compactSpace.1 K.isClosed_carrier.isCompact

instance : TopologicalSpace K.Edge := inferInstanceAs (TopologicalSpace (edge K.carrier))

instance [T2Space N] : T2Space K.Edge := inferInstanceAs (T2Space (edge K.carrier))

theorem isClosed_edge : IsClosed (edge K.carrier) := by
  have h : edge K.carrier = K.carrier \ interior K.carrier := by
    ext x
    rw [Set.mem_sdiff, mem_interior_iff_mem_nhds]
    rfl
  rw [h]
  exact K.isClosed_carrier.sdiff isOpen_interior

instance [CompactSpace N] : CompactSpace K.Edge :=
  isCompact_iff_compactSpace.1 K.isClosed_edge.isCompact

theorem exists_pieceChart (x : K.carrier) :
    ∃ c : PieceChart (𝓠 2) (𝓡∂ 2) K.carrier, (x : N) ∈ c.source :=
  let ⟨c, hc⟩ := K.exists_chart x x.2
  ⟨c.pieceChart, hc⟩

theorem exists_edgeChart (x : edge K.carrier) :
    ∃ c : PieceChart (𝓡∂ 1) (𝓡∂ 2) (edge K.carrier), (x : N) ∈ c.source :=
  let ⟨c, hc⟩ := K.exists_chart x x.2.1
  ⟨c.edgeChart, hc⟩

instance : ChartedSpace (EuclideanQuadrant 2) K.Surface :=
  PieceChart.chartedSpace K.exists_pieceChart

instance : ChartedSpace (EuclideanHalfSpace 1) K.Edge :=
  PieceChart.chartedSpace K.exists_edgeChart

instance : IsManifold (𝓠 2) ∞ K.Surface := PieceChart.isManifold K.exists_pieceChart

instance : IsManifold (𝓡∂ 1) ∞ K.Edge := PieceChart.isManifold K.exists_edgeChart

/-- The inclusion of a neat piece. -/
def val (x : K.Surface) : N := Subtype.val x

/-- The inclusion of the edge in the surface. -/
def edgeVal (x : K.Edge) : N := Subtype.val x

/-- The inclusion of the edge in the piece. -/
def edgeIncl (x : K.Edge) : K.Surface := ⟨Subtype.val x, x.2.1⟩

variable {K}

theorem val_mem (x : K.Surface) : K.val x ∈ K.carrier := x.2

theorem injective_val : Injective K.val := Subtype.val_injective

theorem injective_edgeVal : Injective K.edgeVal := Subtype.val_injective

theorem injective_edgeIncl : Injective K.edgeIncl := fun _ _ h =>
  injective_edgeVal (congrArg K.val h)

theorem contMDiff_val : ContMDiff (𝓠 2) (𝓡∂ 2) ∞ K.val :=
  PieceChart.contMDiff_val K.exists_pieceChart

theorem contMDiff_edgeVal : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ K.edgeVal :=
  PieceChart.contMDiff_val K.exists_edgeChart

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- A map into a neat piece is smooth if it is smooth as a map into the surface. -/
theorem contMDiffAt_of_val {f : P → K.Surface} {p : P}
    (h : ContMDiffAt J (𝓡∂ 2) ∞ (fun q => K.val (f q)) p) : ContMDiffAt J (𝓠 2) ∞ f p :=
  PieceChart.contMDiffWithinAt_of_comp_val K.exists_pieceChart h

/-- A map into the edge is smooth if it is smooth as a map into the surface. -/
theorem contMDiffAt_of_edgeVal {f : P → K.Edge} {p : P}
    (h : ContMDiffAt J (𝓡∂ 2) ∞ (fun q => K.edgeVal (f q)) p) : ContMDiffAt J (𝓡∂ 1) ∞ f p :=
  PieceChart.contMDiffWithinAt_of_comp_val K.exists_edgeChart h

end Maps

theorem contMDiff_edgeIncl : ContMDiff (𝓡∂ 1) (𝓠 2) ∞ K.edgeIncl := fun x =>
  contMDiffAt_of_val (contMDiff_edgeVal x)

theorem injective_mfderiv_val (x : K.Surface) : Injective (mfderiv (𝓠 2) (𝓡∂ 2) K.val x) :=
  PieceChart.injective_mfderiv_val K.exists_pieceChart x

theorem injective_mfderiv_edgeVal (x : K.Edge) :
    Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) K.edgeVal x) :=
  PieceChart.injective_mfderiv_val K.exists_edgeChart x

theorem injective_mfderiv_edgeIncl (x : K.Edge) :
    Injective (mfderiv (𝓡∂ 1) (𝓠 2) K.edgeIncl x) := by
  have h := mfderiv_comp x ((contMDiff_val (K.edgeIncl x)).mdifferentiableAt (by simp))
    ((contMDiff_edgeIncl x).mdifferentiableAt (by simp))
  exact fun v w hvw => injective_mfderiv_edgeVal x ((DFunLike.congr_fun h v).trans
    ((congrArg (mfderiv (𝓠 2) (𝓡∂ 2) K.val (K.edgeIncl x)) hvw).trans
      (DFunLike.congr_fun h w).symm))

/-- The differentials of the inclusion are bijective. -/
theorem bijective_mfderiv_val (x : K.Surface) : Bijective (mfderiv (𝓠 2) (𝓡∂ 2) K.val x) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓠 2) (𝓡∂ 2) K.val x
  have h : Injective L := injective_mfderiv_val x
  exact ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩

/-- Off the edge the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {x : K.Surface} (hx : K.carrier ∈ 𝓝 (K.val x)) :
    IsLocalDiffeomorphAt (𝓠 2) (𝓡∂ 2) ∞ K.val x := by
  classical
  let g : N → K.Surface := fun y => if h : y ∈ K.carrier then ⟨y, h⟩ else x
  have hg : ∀ y ∈ K.carrier, K.val (g y) = y := fun y hy => congrArg K.val (dif_pos hy)
  have hgv : ∀ z : K.Surface, g (K.val z) = z := fun z => injective_val (hg _ (val_mem z))
  refine ⟨{
    toFun := K.val
    invFun := g
    source := K.val ⁻¹' interior K.carrier
    target := interior K.carrier
    map_source' := fun _ h => h
    map_target' := fun y hy => show K.val (g y) ∈ interior K.carrier by
      rwa [hg y (interior_subset hy)]
    left_inv' := fun z _ => hgv z
    right_inv' := fun y hy => hg y (interior_subset hy)
    open_source := isOpen_interior.preimage contMDiff_val.continuous
    open_target := isOpen_interior
    contMDiffOn_toFun := contMDiff_val.contMDiffOn
    contMDiffOn_invFun := fun y hy => (contMDiffAt_of_val ?_).contMDiffWithinAt },
    mem_interior_iff_mem_nhds.2 hx, fun _ _ => rfl⟩
  exact contMDiffAt_id.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_interior.mem_nhds hy) fun z hz => hg z (interior_subset hz))

end NeatPiece

end Checks
