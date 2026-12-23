/-
Semilocal simple connectedness through loops at a point and through pairs of paths.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Topology.Covering.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Two forms of semilocal simple connectedness

The class `SemilocallySimplyConnectedSpace X` asks each point `x` for an open set `U ∋ x` whose
inclusion kills the fundamental group of `U` at `x`.  The lemmas on covering spaces use the
predicate `SemilocallySimplyConnected X`: each point has a neighbourhood in which two paths with
the same end points are homotopic in `X`.  For a locally path-connected space the two agree.

## Main results

* `SemilocallySimplyConnectedSpace.semilocallySimplyConnected`: from the class to the predicate,
  for a locally path-connected space.
* `SemilocallySimplyConnected.semilocallySimplyConnectedSpace`: from the predicate to the class.
* `Circle.semilocallySimplyConnectedSpace`: the circle is semilocally simply connected.
-/

open Set Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- A locally path-connected space in which each point `x` has an open neighbourhood whose loops
at `x` are null-homotopic in the space is semilocally simply connected in the sense of pairs of
paths. -/
theorem SemilocallySimplyConnectedSpace.semilocallySimplyConnected [LocallyPathConnectedSpace X]
    [h : SemilocallySimplyConnectedSpace X] : SemilocallySimplyConnected X := by
  refine SemilocallySimplyConnected.of_loops fun x => ?_
  obtain ⟨U, hxU, hU, h1⟩ := h.exists_isOpen_map_eq_one x
  refine ⟨U, hU.mem_nhds hxU, fun γ hγ => ?_⟩
  let γU : Path (⟨x, hxU⟩ : U) ⟨x, hxU⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk hγ
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have h2 := congrArg MulOpposite.unop (DFunLike.congr_fun h1 (FundamentalGroup.Concat.mk γU))
  change FundamentalGroup.mapOfEq _ _
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γU)) = 1 at h2
  rw [FundamentalGroup.mapOfEq_apply] at h2
  exact Path.Homotopic.Quotient.eq.mp h2

/-- A space in which each point has a neighbourhood where two paths with the same end points
are homotopic in the space is semilocally simply connected: the interior of the neighbourhood is
an open set whose loops are null-homotopic in the space. -/
theorem SemilocallySimplyConnected.semilocallySimplyConnectedSpace
    (h : SemilocallySimplyConnected X) : SemilocallySimplyConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, hsc⟩ := h x
  refine ⟨interior U, mem_interior_iff_mem_nhds.mpr hU, isOpen_interior,
    MonoidHom.ext fun g => MulOpposite.unop_injective ?_⟩
  change FundamentalGroup.mapOfEq _ _ g.unop = 1
  rw [FundamentalGroup.mapOfEq_apply]
  induction g.unop using Path.Homotopic.Quotient.ind with | mk γ =>
  exact Path.Homotopic.Quotient.eq.mpr
    (hsc _ _ (fun t => interior_subset (γ t).2) fun _ => mem_of_mem_nhds hU)

/-- For a locally path-connected space the two forms of semilocal simple connectedness agree. -/
theorem semilocallySimplyConnectedSpace_iff [LocallyPathConnectedSpace X] :
    SemilocallySimplyConnectedSpace X ↔ SemilocallySimplyConnected X :=
  ⟨fun _ => SemilocallySimplyConnectedSpace.semilocallySimplyConnected,
    fun h => h.semilocallySimplyConnectedSpace⟩

/-- The circle is semilocally simply connected. -/
theorem Circle.semilocallySimplyConnectedSpace : SemilocallySimplyConnectedSpace Circle :=
  (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 1))
    Circle).semilocallySimplyConnectedSpace
