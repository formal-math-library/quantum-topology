/-
Tests for lattices with smooth boundary.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SmoothBoundary
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Basic
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.PlaquetteCurvesExamples
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.FurtherTheorems.WalkerWang.SolidTorusCount
import Canon.Lemmas.FurtherNotions.BoundaryStrings.KeptBoundary
import Canon.Lemmas.FurtherNotions.BoundaryStrings.Region
import Canon.Models.FurtherNotions.BoundaryStrings.BallLattice
import Canon.Models.FurtherNotions.BoundaryStrings.TorusLattice
import Canon.FurtherNotions.BoundaryStrings.Region

/-!
# Tests for lattices with smooth boundary

* The piece of a flag depends only on its three-cell (`flagCell_change`).
* All edges and two-cells belong to the region, those in the boundary too, and so do the
  three-cells that do not face the outside (`toCellulatedSpace_mem_region`, `centre_mem_region_iff`).
* The region is a compact three-manifold, and its boundary consists of the two-cells that face the
  outside (`isTopologicalManifold`, `mem_boundary_iff`).
* In the solid torus the numbers of the cells are those of a bounded cellulation of genus one
  (`isBoundedCellulation`).
* Without boundary the lattices are the cellulations of closed three-manifolds in which no two-cell
  runs along an edge twice (`exists_outside_eq_empty_iff`).
* The theta graph on the boundary sphere, with its three faces, is a lattice in the ball
  (`nonempty_latticeIn_ball`), and a torus cut into hexagons, with round discs inside, is one in the
  solid torus (`nonempty_latticeIn_solidTorus`).
-/

namespace FurtherNotions.BoundaryStrings.RegionTest

open CombinatorialMapB LatticeConjectures SimplexGluing Set TopManifold Metric

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-! ### The region -/

/-- Flags with the same three-cell have the same piece: it does not change with the vertex, the
edge or the two-cell. -/
theorem flagCell_change {i : Fin 4} (hi : i ≠ 3) (f : L.Flag) :
    flagCell L (L.change i f) = flagCell L f :=
  BoundaryStrings.flagCell_change L hi f

/-- All two-cells belong to the region, those in the boundary too. -/
theorem toCellulatedSpace_mem_region (outside : Set (Quot L.AreAdjacent)) (f : L.Flag)
    {t : stdSimplex ℝ (Fin 4)} (ht : t.1 3 = 0) : L.toCellulatedSpace f t ∈ region L outside :=
  (toCellulatedSpace_mem_region_iff L outside f t).2 fun _ => ht

/-- The centre of a three-cell is in the region unless its piece faces the outside. -/
theorem centre_mem_region_iff (outside : Set (Quot L.AreAdjacent)) (f : L.Flag) :
    L.toCellulatedSpace f ⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩ ∈ region L outside ↔
      flagCell L f ∉ outside := by
  rw [toCellulatedSpace_mem_region_iff]
  exact imp_congr_right fun _ => by simp

/-- Where no piece faces the outside, the region is the whole space. -/
theorem region_empty : region L ∅ = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨f, t, rfl⟩ := exists_mk_eq L.change y
  exact ⟨f, t, rfl, fun h => h.elim⟩

/-! ### Lattices in a region -/

variable {L} {X : Type*} [TopologicalSpace X]

/-- A lattice fills a compact three-manifold with boundary. -/
theorem isTopologicalManifold (S : LatticeIn L X) : CompactSpace X ∧ IsTopologicalManifold 3 X := by
  have : CompactSpace (Space L.change) := Quot.compactSpace
  have hclosed : IsClosed (region L S.outside) :=
    isClosed_keptPart L.change {f | flagCell L f ∈ S.outside}
  have := isCompact_iff_compactSpace.1 hclosed.isCompact
  obtain ⟨e⟩ := S.fills
  obtain ⟨_⟩ := S.isManifold
  have := e.symm.compactSpace
  have := e.isEmbedding.t2Space
  exact ⟨inferInstance, isTopologicalManifold_of_compactSpace fun x =>
    ⟨_, mem_chart_source (EuclideanHalfSpace 3) x⟩⟩

/-- The boundary of the region consists of the two-cells on the pieces that face the outside. -/
theorem mem_boundary_iff (S : LatticeIn L X) (e : X ≃ₜ region L S.outside) (x : X) :
    x ∈ boundary 3 X ↔ ∃ f, flagCell L f ∈ S.outside ∧ ∃ t : stdSimplex ℝ (Fin 4), t.1 3 = 0 ∧
      (e x : L.cellulatedSpace) = L.toCellulatedSpace f t := by
  rw [← preimage_boundary e]
  exact mem_boundary_keptPart_iff L S.hasPassage (O := {f | flagCell L f ∈ S.outside})
    (fun _ hi f => iff_of_eq (congrArg (· ∈ S.outside) (flagCell_change L hi f)))
    ((isTopologicalManifold S).2.of_homeomorph e) (e x)

/-- A lattice of which no piece faces the outside is the same as a cellulation of a closed
three-manifold in which no two-cell runs along an edge twice. -/
theorem exists_outside_eq_empty_iff :
    (∃ S : LatticeIn L X, S.outside = ∅) ↔ L.IsCellulation ∧ Nonempty (X ≃ₜ L.cellulatedSpace) ∧
      ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
        Γ.edge x.1 = Γ.edge y.1 → x = y := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  have := Fintype.ofSurjective Γ.edge Γ.edge_surjective
  have huniv : region L ∅ ≃ₜ L.cellulatedSpace :=
    (Homeomorph.setCongr (region_empty L)).trans (Homeomorph.Set.univ _)
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨e⟩ := S.fills
    have e' : X ≃ₜ L.cellulatedSpace := (e.trans (Homeomorph.setCongr (by rw [hS]))).trans huniv
    refine ⟨(Checks.CellulationManifold.isCellulation_iff_forall_exists_chart L S.hasPassage).2
      fun y => ?_, ⟨e'⟩, S.once⟩
    have hX := (isTopologicalManifold S).2
    have h0 : boundary 3 X = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨f, hf, -⟩ := (mem_boundary_iff S e x).1 hx
      exact (hS ▸ hf : flagCell L f ∈ (∅ : Set _))
    choose Φ hΦ using hX.boundary_eq_empty_iff.1 h0
    obtain ⟨b, hb, hy⟩ := FurtherTheory.GluedManifold.exists_isOpenEmbedding_euclidean
      ⟨hX.t2Space, hX.secondCountableTopology, ⟨{
        atlas := range Φ
        chartAt := Φ
        mem_chart_source := hΦ
        chart_mem_atlas := mem_range_self }⟩⟩ (e'.symm y)
    exact ⟨e' ∘ b, e'.isOpenEmbedding.comp hb, 0, by simp [hy]⟩
  · rintro ⟨hL, ⟨e⟩, once⟩
    obtain ⟨j, hj⟩ := Manifold.exists_isOpenEmbedding_halfSpace 2
    choose b hb hy using L.exists_chart hL
    let φ : X → OpenPartialHomeomorph X (EuclideanHalfSpace 3) := fun x =>
      e.toOpenPartialHomeomorph.trans (((hb (e x)).toOpenPartialHomeomorph (b (e x))).symm.trans
        (hj.toOpenPartialHomeomorph j))
    exact ⟨⟨∅, ⟨{
      atlas := range φ
      chartAt := φ
      mem_chart_source := fun x => by simpa [φ] using hy (e x)
      chart_mem_atlas := mem_range_self }⟩, ⟨e.trans huniv.symm⟩, hL.1, once⟩, rfl⟩

/-- In the solid torus the vertices, edges, two-cells and pieces have the numbers of a bounded
cellulation with a boundary of genus one. -/
theorem isBoundedCellulation (S : LatticeIn L X)
    (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) :
    WalkerWang.IsBoundedCellulation L 1 :=
  ⟨S.hasPassage, FurtherTheorems.WalkerWang.card_add_one_eq L S e⟩

/-! ### Examples -/

/-- The theta graph on the boundary sphere, with its three faces, is a lattice in the ball. -/
theorem nonempty_latticeIn_ball :
    Nonempty (LatticeIn BallLattice.curves (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  ⟨BallLattice.lattice⟩

/-- The hexagons on the boundary torus and three or more round discs are a lattice in the solid
torus. -/
theorem nonempty_latticeIn_solidTorus (n : ℕ) :
    Nonempty (LatticeIn (TorusLattice.curves n)
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle)) :=
  ⟨TorusLattice.lattice n⟩

/-- A lattice has a two-cell. -/
theorem isEmpty_of_isEmpty [Nonempty D] [IsEmpty P] : IsEmpty (LatticeIn L X) :=
  ⟨fun S => by
    obtain ⟨x, -⟩ := S.hasPassage (Classical.arbitrary D)
    exact isEmptyElim (L.cover x).exists.choose⟩

/-- In the cellulation `bridge` of the three-sphere a two-cell passes the bridge in both directions,
so it is no lattice. -/
theorem isEmpty_bridge : IsEmpty (LatticeIn DumbbellCurves.bridge X) :=
  ⟨fun S => absurd (S.once 1
    (DumbbellCurves.bridge.next^[1] (DumbbellCurves.bridge.start 1))
    (DumbbellCurves.bridge.mem_loop_iff_iterate.2 ⟨1, rfl⟩)
    (DumbbellCurves.bridge.next^[3] (DumbbellCurves.bridge.start 1))
    (DumbbellCurves.bridge.mem_loop_iff_iterate.2 ⟨3, rfl⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)⟩

end FurtherNotions.BoundaryStrings.RegionTest
