import Canon.DefectTQFT.RTDefect.Clauses
import Canon.DefectTQFT.RTDefect.Clauses.Witnesses.EulerFusion
import Canon.DefectTQFT.RTDefect.Clauses.Witnesses.WallByWall
import Canon.DefectTQFT.RTDefect.Data
import Canon.DefectTQFT.RTDefect.Data.Sides.Sanity
import Canon.DefectTQFT.RT.Theory.Sanity
import Canon.Lemmas.Checks.WallPoints
import Canon.Lemmas.Checks.WallUnion.Graph
import Canon.Lemmas.DGGPR.TorusCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.AvoidingTheory
import Canon.Lemmas.DefectTQFT.RTDefect.PointSigns
import Canon.Lemmas.DefectTQFT.RTDefect.SlabWallSimplices
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallParametrisation
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSimplices
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSmooth
import Canon.Lemmas.DefectTQFT.RTDefect.TwoWallData
import Canon.Lemmas.DefectTQFT.RTDefect.UnitEvaluation
import Canon.Lemmas.DefectTQFT.RTDefect.UnitTheory
import Canon.Lemmas.DefectTQFT.RTDefect.WallData
import Canon.Lemmas.DefectTQFT.RTDefect.WallSides
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.Lemmas.DefectTQFT.RTDefect.EquatorPush
import Canon.Lemmas.DefectTQFT.RTDefect.TetrahedralDualGraph
import Canon.Lemmas.DefectTQFT.RTDefect.TetrahedralRibbonGraph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FurtherTheory.UnitColours.Theory
import Canon.Lemmas.FurtherNotions.RTDefect.EulerSpheres
import Canon.Lemmas.FurtherNotions.RTDefect.WalledSphere
import Canon.Lemmas.StatementNotions.DefectTQFT.SlabBetweenRegions
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.TensorCat.SymmetricFrobenius
import Canon.TensorCat.SymmetricFrobenius.Sanity
import Canon.DefectTQFT.RTDefect.Clauses.Witnesses.ReversedWall

/-!
# Tests of the comparisons with the theories of the regions

* **Invisible walls**: a spherical wall in the 3-sphere can be deleted; the theory that vanishes on
  the wall sees it, the trivial theory does not, and walls between different regions are never
  invisible.  All surface strata that can be deleted are closed walls, and several can be deleted
  at once.
* **Fusion**: walls that fuse have the sides named, and in the 3-sphere there are parallel spheres
  of them that one sphere replaces, with the square of the factor; an invisible wall is neutral,
  and the two ways to fuse three walls have the same values up to the factors.
  Walls weighed by their Euler characteristic fuse with the quotient of their weights.
* **Agreement with a region**: the trivial theory agrees with that of vector spaces and with no
  theory that gives the 3-sphere another value than one.
* **Graphs**: the tetrahedral sphere has a drawing of its dual graph and, pushed along the equator
  of the 3-sphere, a graph, with the coproduct at a positive triangle and framed along the normal.
  The middle of a parametrisation is the union of the walls, with their orientation.  A bordism with
  one evaluated wall has the value of each graph of the wall, and several walls are evaluated at
  once, as in two 3-spheres side by side.  The graphs of the unit algebra evaluate the
  walls of the trivial theory.
-/

noncomputable section

universe v u w

namespace DefectTQFT.RTDefect.ClausesSanity

open CategoryTheory MonoidalCategory DGGPR TensorCat StratifiedComplex
open IsEvaluatedByGraphs (IsDualGraphDrawing IsWallGraph IsWallParametrisation)

/-- The sphere has Euler characteristic two. -/
theorem wallEulerChar_wallSimplices : wallEulerChar wallSimplices = 2 := by
  decide +kernel

/-- The torus has Euler characteristic zero. -/
theorem wallEulerChar_torusSimplices : wallEulerChar torusSimplices = 0 := by
  decide +kernel

/-- The slab over an edge `ab` with `a < b` is cut by the edge from `a` to the copy of `b`, not by
that from `b` to the copy of `a`. -/
theorem diagonal_of_isStaircase {G : Finset (Finset ℕ)}
    (h : IsStaircase {{0}, {2}, {0, 2}} (· + 1) G) :
    ({0, 3} : Finset ℕ) ∈ G ∧ ({2, 1} : Finset ℕ) ∉ G := by
  refine ⟨(h _).2 ⟨{0}, {2}, by simp, by simp, by decide, by simp, by decide⟩, fun hG => ?_⟩
  obtain ⟨A, B, hA, hB, hF, hle, he⟩ := (h _).1 hG
  have key : ∀ F ∈ ({{0}, {2}, {0, 2}} : Finset (Finset ℕ)), ∀ A ∈ F.powerset, ∀ B ∈ F.powerset,
      (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → A ∪ B.image (· + 1) ≠ {2, 1} := by decide +kernel
  exact key _ hF A (Finset.mem_powerset.2 Finset.subset_union_left) B
    (Finset.mem_powerset.2 Finset.subset_union_right) hle he.symm

/-- The prism over an edge is a staircase. -/
theorem isStaircase_edge : IsStaircase {{0}, {2}, {0, 2}} (· + 1)
    {{0, 1}, {2, 3}, {0, 3}, {0, 1, 3}, {0, 2, 3}} := fun s => by
  constructor
  · intro hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0}, {0}, by decide⟩
    · exact ⟨{2}, {2}, by decide⟩
    · exact ⟨{0}, {2}, by decide⟩
    · exact ⟨{0}, {0, 2}, by decide⟩
    · exact ⟨{0, 2}, {2}, by decide⟩
  · rintro ⟨A, B, hA, hB, hF, hle, rfl⟩
    have key : ∀ F ∈ ({{0}, {2}, {0, 2}} : Finset (Finset ℕ)), ∀ A ∈ F.powerset,
        ∀ B ∈ F.powerset, A.Nonempty → B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) →
        A ∪ B.image (· + 1) ∈
          ({{0, 1}, {2, 3}, {0, 3}, {0, 1, 3}, {0, 2, 3}} : Finset (Finset ℕ)) := by
      decide +kernel
    exact key _ hF A (Finset.mem_powerset.2 Finset.subset_union_left) B
      (Finset.mem_powerset.2 Finset.subset_union_right) hA hB hle

/-- Over a positive triangle the simplex with the copy of its last vertex is positive; nothing is
asked of the one with the copy of its first. -/
theorem isProductOriented_triangle :
    IsProductOriented {{0, 2, 4}} (· + 6) fun s => if s = {0, 2, 4, 6} then -1 else 1 := by
  intro s hs
  obtain rfl := Finset.mem_singleton.1 hs
  refine fun _ => ⟨by decide +kernel, fun c hc hmax => ?_⟩
  revert hmax
  revert c
  decide +kernel

/-- A negative simplex with the copy of the last vertex over a positive triangle is refused. -/
theorem not_isProductOriented_triangle :
    ¬ IsProductOriented {{0, 2, 4}} (· + 6) fun s => if s = {0, 2, 4, 10} then -1 else 1 :=
  fun h => absurd ((h _ (Finset.mem_singleton_self _) (by decide)).2 4 (by decide) (by decide))
    (by decide +kernel)

section WallGraphs

open BordismB Module Set
open scoped Manifold MonObj ComonObj

/-- Exchanging the coordinates reverses the plane. -/
theorem planeOrientation_swap :
    Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) (LinearEquiv.prodComm ℝ ℝ ℝ) planeOrientation =
      -planeOrientation := by
  rw [Orientation.map_eq_neg_iff_det_neg _ _ (by simp),
    ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
  norm_num [LinearMap.toMatrix_apply]

variable {F : BordismB.ClosedOrientedManifold 2}

/-- An ordered triangle has at most one sign. -/
theorem hasTriangleSign_unique {T : TriangulationB F.carrier} {a b c : Fin T.numVertices}
    {σ τ : ℤˣ} (h : HasTriangleSign T a b c σ) (h' : HasTriangleSign T a b c τ) : σ = τ := by
  by_contra hne
  obtain ⟨-, _, G, hG, hGp⟩ := h.2.2
  obtain ⟨-, _, G', hG', hGp'⟩ := h'.2.2
  obtain rfl : G = G' := funext fun t => (hG t).trans (hG' t).symm
  let t : TriangulationB.openSimplex 2 := ⟨WithLp.toLp 2 fun _ => 1 / (3 : ℝ),
    fun i => (by norm_num : (0 : ℝ) < 1 / 3),
    by show ∑ _i : Fin 2, (1 / (3 : ℝ)) < 1; norm_num⟩
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl
  · exact hne rfl
  · exact (hGp t).not_neg (hGp' t)
  · exact (hGp' t).not_neg (hGp t)
  · exact hne rfl

/-- The open simplices of different faces are disjoint. -/
theorem disjoint_openFace {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    {s t : Finset (Fin T.numVertices)} (hst : s ≠ t) :
    Disjoint (openFace T s) (openFace T t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
  obtain rfl := T.toHomeomorph.injective hzy
  exact hst (Finset.ext fun i => (hy i).symm.trans (hz i))

/-- **The dual graph**: the ribbon of an edge crosses the edges of the triangulation once, in its
middle, and there it crosses its own edge. -/
theorem core_mem_openFace_iff {T : TriangulationB F.carrier}
    {square : Fin T.numVertices → Fin T.numVertices → Fin T.numVertices → ℝ × ℝ → F.carrier}
    {core : Fin T.numVertices → Fin T.numVertices → ℝ → F.carrier}
    (h : IsDualGraphDrawing T square core) {i j : Fin T.numVertices} (hij : i < j)
    (he : {i, j} ∈ T.faces) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {e : Finset (Fin T.numVertices)}
    (hcard : e.card ≤ 2) : core i j s ∈ openFace T e ↔ s = 1 / 2 ∧ e = {i, j} := by
  obtain ⟨-, -, -, hmid, hoff⟩ := h.2.1 i j hij he
  refine ⟨fun hse => ?_, by rintro ⟨rfl, rfl⟩; exact hmid⟩
  obtain rfl : s = 1 / 2 := by_contra fun hne => by
    obtain ⟨t, -, ht, -, -, hst⟩ := hoff s hs hne
    exact (disjoint_openFace T (by rintro rfl; omega)).notMem_of_mem_left hst hse
  exact ⟨rfl, by_contra fun hne => (disjoint_openFace T hne).notMem_of_mem_left hse hmid⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) (↑(⊤ : ℕ∞)) X]

/-- The ribbons of a graph of a surface lie on the surface and are coloured by the algebra. -/
theorem ribbon_of_isWallGraph {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {Φ : F.carrier × ℝ → X} {T : TriangulationB F.carrier} {G : DGGPR.BordismFigure C X}
    (h : IsWallGraph A o Φ T G) : ∀ z ∈ G.1, (∃ y, z.1 = Φ (y, 0)) ∧ z.2.2.2 = A := by
  obtain ⟨-, square, core, -, hG, -⟩ := h
  intro z hz
  rw [hG] at hz
  obtain ⟨i, j, -, -, s, -, a, -, b, -, c, rfl⟩ := hz
  exact ⟨⟨core i j s, rfl⟩, rfl⟩

/-- Its coupons are the product and the coproduct. -/
theorem coupon_of_isWallGraph {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {Φ : F.carrier × ℝ → X} {T : TriangulationB F.carrier} {G : DGGPR.BordismFigure C X}
    (h : IsWallGraph A o Φ T G) :
    ∀ w ∈ G.2, w.2 = Arrow.mk Δ[A] ∨ w.2 = Arrow.mk μ[A] := by
  obtain ⟨-, square, core, -, -, hG⟩ := h
  intro w hw
  rw [hG] at hw
  obtain ⟨i, j, l, σ, -, -, hw⟩ := hw
  split_ifs at hw
  exacts [Or.inl hw, Or.inr hw]

open Manifold in
/-- The triangle `1 < 2 < 3` of the tetrahedral sphere is positive, so that each graph on this
sphere has a coproduct. -/
theorem hasTriangleSign_tetrahedral :
    HasTriangleSign (F := ClosedOrientedManifold.sphere 2) (sphereTriangulation 2) (1 : Fin 4)
        (2 : Fin 4) (3 : Fin 4) 1 ∧
      ∀ {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
        {Φ : (ClosedOrientedManifold.sphere 2).carrier × ℝ → X} {G : DGGPR.BordismFigure C X},
        IsWallGraph A o Φ (sphereTriangulation 2) G → ∃ w ∈ G.2, w.2 = Arrow.mk Δ[A] := by
  have h : HasTriangleSign (F := ClosedOrientedManifold.sphere 2) (sphereTriangulation 2)
      (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) 1 :=
    ⟨by decide, by decide, TetrahedralGraph.hasSimplexSign_top⟩
  refine ⟨h, fun {o Φ G} ⟨_, square, _, _, _, hG⟩ =>
    ⟨((fun q => Φ (square (1 : Fin 4) (2 : Fin 4) (3 : Fin 4) q, 0)), Arrow.mk Δ[A]), ?_, rfl⟩⟩
  rw [hG]
  exact ⟨_, _, _, 1, h, RibbonGraphB.IsSameCoupon.refl _, by simp⟩

/-- The empty surface has the empty graph and no other. -/
theorem isWallGraph_empty_iff (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
    (G : DGGPR.BordismFigure C X) :
    haveI : IsEmpty (ExtendedSurface.empty.surface.carrier × ℝ) :=
      ⟨fun p => ExtendedSurface.isEmpty_surface_empty.false p.1⟩
    IsWallGraph A o (fun p : ExtendedSurface.empty.surface.carrier × ℝ => isEmptyElim p)
      (emptyTriangulation _) G ↔ G = (∅, ∅) := by
  have := ExtendedSurface.isEmpty_surface_empty
  constructor
  · rintro ⟨-, square, core, -, h1, h2⟩
    refine Prod.ext ?_ ?_
    · rw [h1]
      exact Set.eq_empty_of_forall_notMem fun z ⟨i, _⟩ => i.elim0
    · rw [h2]
      exact Set.eq_empty_of_forall_notMem fun z ⟨i, _⟩ => i.elim0
  · rintro rfl
    refine ⟨⟨fun p => isEmptyElim p.1, fun p => isEmptyElim p, fun p => isEmptyElim p⟩,
      fun i => i.elim0, fun i => i.elim0, ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
        fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩, ?_, ?_⟩
    · exact (Set.eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨i, -⟩ := hz
        exact i.elim0).symm
    · exact (Set.eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨i, -⟩ := hz
        exact i.elim0).symm

open Manifold in
/-- The squares and the segments of the tetrahedral sphere are a drawing of its dual graph. -/
theorem isDualGraphDrawing_tetrahedral :
    IsDualGraphDrawing (F := ClosedOrientedManifold.sphere 2) (sphereTriangulation 2)
      TetrahedralGraph.square TetrahedralGraph.core := by
  have hpair : ∀ i j : Fin 4, i < j → ({i, j} : Finset (Fin 4)).Nonempty ∧
      ({i, j} : Finset (Fin 4)) ≠ Finset.univ := by decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := TetrahedralGraph.attached
  have att : ∀ {i j a b c : Fin 4} {s x : ℝ} (top : Bool),
      TetrahedralGraph.Attached i j a b c s x (RibbonGraphB.level top) →
      IsAttachedAt (F := ClosedOrientedManifold.sphere 2) (TetrahedralGraph.core i j)
        (TetrahedralGraph.square a b c) s x top := fun _ h => ⟨h.1, h.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a : Fin 4) (b : Fin 4) (c : Fin 4) σ ⟨hab, hbc, -⟩
    refine ⟨TetrahedralGraph.contMDiff_square a b c,
      (TetrahedralGraph.square_injective hab hbc).injOn, ?_, fun q _ =>
        TetrahedralGraph.preservesAt_square hab hbc q _⟩
    rintro _ ⟨q, hq, rfl⟩
    exact TetrahedralGraph.square_mem_face hab hbc hq.1 hq.2
  · intro (i : Fin 4) (j : Fin 4) hij _
    refine ⟨TetrahedralGraph.contMDiff_core i j, (TetrahedralGraph.core_regular hij).1.injOn,
      fun s _ => (TetrahedralGraph.core_regular hij).2 s,
      TetrahedralGraph.core_half_mem_face hij, fun s hs hne => ?_⟩
    obtain ⟨t, ht, hi, hj, hmem⟩ := TetrahedralGraph.core_mem_triangle hij hs hne
    exact ⟨t, ⟨Finset.card_pos.1 (by omega), fun h => by simp [h] at ht⟩, ht, hi, hj, hmem⟩
  · exact fun i j i' j' hij hij' _ _ s hs s' hs' h =>
      TetrahedralGraph.edge_eq_of_core_eq hij hij' hs hs' h
  · rintro (i : Fin 4) (j : Fin 4) (a : Fin 4) (b : Fin 4) (c : Fin 4) σ hij - ⟨hab, hbc, -⟩ s hs
      ⟨q, hq, h⟩
    exact TetrahedralGraph.eq_end_of_core_eq_square hij hab hbc hs hq.1 hq.2 h.symm
  · rintro (a : Fin 4) (b : Fin 4) (c : Fin 4) ⟨hab, hbc, h⟩
    rcases TetrahedralGraph.signedTriangle_cases hab hbc h with ⟨-, e | e⟩ | ⟨hσ, -⟩
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, att false h1, att true h2, att true h3⟩ <;> norm_num
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, att false h7, att true h8, att true h9⟩ <;> norm_num
    · exact absurd hσ (by decide)
  · rintro (a : Fin 4) (b : Fin 4) (c : Fin 4) ⟨hab, hbc, h⟩
    rcases TetrahedralGraph.signedTriangle_cases hab hbc h with ⟨hσ, -⟩ | ⟨-, e | e⟩
    · exact absurd hσ (by decide)
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, att true h4, att false h5, att false h6⟩ <;> norm_num
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      refine ⟨_, _, _, ?_, ?_, ?_, ?_, att true h10, att false h11, att false h12⟩ <;> norm_num

open Manifold in
/-- Non-example. A ribbon may not stop on its way: the drawing on the tetrahedral sphere is none
once its ribbons come to rest at the edges, though they keep their points, ends and directions. -/
theorem not_isDualGraphDrawing_resting :
    ¬ IsDualGraphDrawing (F := ClosedOrientedManifold.sphere 2) (sphereTriangulation 2)
      TetrahedralGraph.square
      fun i j s => TetrahedralGraph.core i j (1 / 2 + 4 * (s - 1 / 2) ^ 3) := fun h => by
  refine (h.2.1 (1 : Fin 4) (2 : Fin 4) (show (1 : Fin 4) < 2 by decide)
    ⟨Finset.insert_nonempty _ _, show ({1, 2} : Finset (Fin 4)) ≠ Finset.univ by decide⟩).2.2.1
      (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  have hd : HasDerivAt (fun s : ℝ => 1 / 2 + 4 * (s - 1 / 2) ^ 3) 0 (1 / 2) := by
    have := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3).const_mul 4).const_add (1 / 2)
    simpa using this
  have hm := ((TetrahedralGraph.contMDiff_core 1 2).mdifferentiable (by simp)
    (1 / 2 + 4 * ((1 / 2 : ℝ) - 1 / 2) ^ 3)).hasMFDerivAt.comp (1 / 2 : ℝ)
      hd.hasFDerivAt.hasMFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (TetrahedralGraph.core 1 2) (1 / 2 + 4 * ((1 / 2 : ℝ) - 1 / 2) ^ 3)
  have hL : L (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) (1 : ℝ)) = 0 := by simp
  exact (DFunLike.congr_fun hm.mfderiv (1 : ℝ)).trans hL

open Manifold in
/-- On the equator of the 3-sphere the tetrahedral sphere has a graph of `A`, with the coproduct
on the square of the positive triangle `123`, and across the edge `12` a ribbon framed along
the normal. -/
theorem exists_isWallGraph_tetrahedral :
    ∃ G : DGGPR.BordismFigure C (BordismB.sphere 2).carrier,
      IsWallGraph (F := ClosedOrientedManifold.sphere 2) A (BordismB.sphere 2).orientation
        equatorThickening (sphereTriangulation 2) G ∧
      ((fun q : RibbonGraphB.unitSquare =>
          equatorThickening (TetrahedralGraph.square 1 2 3 q, 0)), Arrow.mk Δ[A]) ∈ G.2 ∧
      (⟨equatorThickening (TetrahedralGraph.core 1 2 (1 / 2), 0),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun r => equatorThickening (TetrahedralGraph.core 1 2 r, 0)) (1 / 2) (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun r => equatorThickening (TetrahedralGraph.core 1 2 (1 / 2), r)) 0 (1 : ℝ), A⟩ :
        Σ x : (BordismB.sphere 2).carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ G.1 := by
  refine ⟨(_, _), ⟨⟨contMDiff_equatorThickening.1, equatorThickening_injective,
    contMDiff_equatorThickening.2⟩, _, _, isDualGraphDrawing_tetrahedral, rfl, rfl⟩, ?_, ?_⟩
  · exact ⟨(1 : Fin 4), (2 : Fin 4), (3 : Fin 4), 1,
      ⟨by decide, by decide, TetrahedralGraph.hasSimplexSign_top⟩,
      RibbonGraphB.IsSameCoupon.refl _, by simp⟩
  · refine ⟨(1 : Fin 4), (2 : Fin 4), by decide, ⟨Finset.insert_nonempty _ _,
      show ({1, 2} : Finset (Fin 4)) ≠ Finset.univ by decide⟩, 1 / 2, by norm_num, 1,
      one_pos, 1, one_pos, 0, ?_⟩
    simp
    exact ⟨rfl, rfl⟩

open Manifold in
/-- The equator is no thickened surface in the 3-sphere with the reversed orientation, so no graph
lies on it there. -/
theorem not_isWallGraph_equatorThickening_neg :
    ¬ IsThickening (F := ClosedOrientedManifold.sphere 2) (-(BordismB.sphere 2).orientation)
        equatorThickening ∧
      ∀ T G, ¬ IsWallGraph (F := ClosedOrientedManifold.sphere 2) A
        (-(BordismB.sphere 2).orientation) equatorThickening T G := by
  have h : ¬ IsThickening (F := ClosedOrientedManifold.sphere 2)
      (-(BordismB.sphere 2).orientation) equatorThickening := fun h => by
    obtain ⟨x⟩ := ClosedOrientedManifold.nonempty_sphere_carrier 2
    exact (contMDiff_equatorThickening.2 x).not_neg (h.2.2 x)
  exact ⟨h, fun T G hG => h hG.1⟩

end WallGraphs

variable {D : DefectData.{u} 3} {x y z : D.Label 2} {r q r' a b : D.Label 3}

/-- The boundary of the tetrahedron is a closed wall of the sphere. -/
theorem isClosedWall_wallSimplices (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    IsClosedWall (wallBordism hx) wallSimplices x := by
  refine ⟨⟨{0}, by decide⟩, fun s hs => (label_wallBordism_eq_iff hx).2 ⟨hs, rfl⟩,
    fun s hs t ht hne => ?_, fun s _ t ht _ => ((label_wallBordism_eq_iff hx).1 ht).1,
    fun v _ => ?_, fun v w hv hw => ?_⟩
  · obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (ht.trans (Finset.mem_powerset.1 h1)), hne, lt_of_le_of_lt ht h2⟩
  · simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  · have key : ∀ v ∈ ({0, 2, 4, 6} : Finset ℕ), ∀ w ∈ ({0, 2, 4, 6} : Finset ℕ),
        ({v, w} : Finset ℕ) ∈ wallSimplices := by decide +kernel
    exact Relation.ReflTransGen.single (key v
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hv).1 (Finset.mem_singleton_self v)) w
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hw).1 (Finset.mem_singleton_self w)))

/-- A part of a wall is not a closed wall. -/
theorem not_isClosedWall_vertex (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    ¬ IsClosedWall (wallBordism hx) {{0}} x := fun h => by
  have := h.2.2.2.1 {0} (Finset.mem_singleton_self _) {0, 2}
    ((label_wallBordism_eq_iff hx).2 ⟨by decide, rfl⟩) (by simp)
  revert this
  decide

/-- A closed wall that stands alone in a region has it on both sides.  So the law of graphs is about
the labels that lead from the region to itself. -/
theorem leadsBetween_of_isClosedWall {M N : DefectObj D} {P : DefectBordism M N}
    {W : Finset (Finset ℕ)} (hW : IsClosedWall P W x)
    (hreg : ∀ s y, P.complex.label s = some y → s ∈ W ∨ y = ⟨3, r⟩) : LeadsBetween x r r := by
  obtain ⟨⟨a, b⟩, hx, -⟩ := SidesSanity.existsUnique_leadsBetween x
  obtain ⟨⟨s, hs⟩, hl, hdown, -, hends, -⟩ := hW
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (P := P.complex) (mem_faces.2 (by rw [hl s hs]; rfl))
  have hvW : ({v} : Finset ℕ) ∈ W :=
    hdown s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have key : ∀ c : D.Label 3, (∃ t, v ∈ t ∧ P.complex.label t = some ⟨3, c⟩) → c = r := by
    rintro c ⟨t, -, ht⟩
    rcases hreg t _ ht with h | h
    · simp [hl t h] at ht
    · simpa using h
  obtain rfl := key a (exists_label_side P hx (hl _ hvW) (hends v hvW).1 (hends v hvW).2)
  obtain rfl := key b (exists_label_secondSide P hx (hl _ hvW) (hends v hvW).1 (hends v hvW).2)
  exact hx

/-- What is deleted is a closed wall with regions of the label `r` around it. -/
theorem isWallDeletion_iff {M N : DefectObj D} {W W' : DefectBordism M N} :
    IsWallDeletion W W' x r ↔ ∃ (P P' : DefectBordism M N) (F : Finset (Finset ℕ)),
      W.Equivalent P ∧ W'.Equivalent P' ∧ IsClosedWall P F x ∧
        (∀ t ∈ P.complex.faces, t ∉ F → (∃ s ∈ F, s ⊆ t) → P.complex.label t = some ⟨3, r⟩) ∧
        IsFilling P P' F r := by
  constructor
  · rintro ⟨P, P', F, e, e', ⟨hne, hl, hdown, hends, hconn⟩, hside, h⟩
    refine ⟨P, P', F, e, e', ⟨hne, hl, hdown, fun s hs t ht hst => ?_, fun v hv => ⟨?_, ?_⟩, hconn⟩,
      fun t ht hn ⟨s, hs, hst⟩ => ?_, h⟩
    · by_contra hn
      simpa using congrArg Sigma.fst
        (hside _ (hdown s hs _ Finset.inter_subset_left hst) t hn Finset.inter_subset_right _ ht)
    · rintro ⟨w, hw, rfl⟩
      simp [vertices, mem_faces, (hends w).1 hv] at hw
    · rintro ⟨w, hw, rfl⟩
      simp [vertices, mem_faces, (hends w).2 hv] at hw
    · obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ht)
      rw [hl', hside s hs t hn hst l hl']
  · rintro ⟨P, P', F, e, e', ⟨hne, hl, hdown, -, hends, hconn⟩, hside, h⟩
    refine ⟨P, P', F, e, e', ⟨hne, hl, hdown, fun v => ⟨fun hv => ?_, fun hv => ?_⟩, hconn⟩,
      fun s hs t hn hst l hl' => ?_, h⟩
    · by_contra hn
      exact (hends _ hv).1 ⟨v, mem_faces.2 (Option.isSome_iff_ne_none.2 hn), rfl⟩
    · by_contra hn
      exact (hends _ hv).2 ⟨v, mem_faces.2 (Option.isSome_iff_ne_none.2 hn), rfl⟩
    · exact Option.some.inj (hl'.symm.trans
        (hside t (mem_faces.2 (by rw [hl']; rfl)) hn ⟨s, hs, hst⟩))

/-- Deleting the wall of the sphere gives the sphere in one region. -/
theorem isWallDeletion_sphere (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    IsWallDeletion (wallBordism hx) (plainBordism x r) x r := by
  refine isWallDeletion_iff.2 ⟨_, _, wallSimplices,
    Prebordism.IsoRelEnds.refl (wallBordism hx).hasEnds.collared,
    Prebordism.IsoRelEnds.refl (plainBordism x r).hasEnds.collared, isClosedWall_wallSimplices hx,
    fun t ht hn _ => label_wallBordism_of_notMem hx hn ht, rfl, rfl, label_plainBordism hx, ?_⟩
  rintro s (hs | hs)
  · exact orient_plainBordism hx hs
  · refine orient_plainBordism hx fun h => ?_
    have h4 : ∀ s ∈ wallSimplices, s.card < 4 := by decide +kernel
    exact absurd hs (h4 s h).ne

/-- There is a deletion of a wall. -/
theorem exists_isWallDeletion : ∃ (D : DefectData.{0} 3) (M N : DefectObj D)
    (W W' : DefectBordism M N) (x : D.Label 2) (r : D.Label 3), IsWallDeletion W W' x r :=
  ⟨wallData, _, _, _, _, _, _, isWallDeletion_sphere wallData.adjacency_wall⟩

/-- Without a stratum labelled `x` there is no wall `x` to delete. -/
theorem not_isWallDeletion {M N : DefectObj D} {W W' : DefectBordism M N}
    (h : ∀ s, W.complex.label s ≠ some ⟨2, x⟩) : ¬ IsWallDeletion W W' x r := by
  rintro ⟨P, P', F, e, -, ⟨⟨s, hs⟩, hl, -⟩, -⟩
  obtain ⟨t, ht⟩ := occurs_of_isoRelEnds_symm (x := x) P.hasEnds e ⟨s, hl s hs⟩
  exact h t ht

/-- The sphere in one region has no wall to delete. -/
theorem not_isWallDeletion_plain {W' : DefectBordism (emptyDefectObj D) (emptyDefectObj D)} :
    ¬ IsWallDeletion (plainBordism x r) W' x r :=
  not_isWallDeletion (label_plainBordism_ne x)

/-- The region of a deletion lies on both sides of the wall. -/
theorem leadsBetween_of_isWallDeletion {M N : DefectObj D} {W W' : DefectBordism M N}
    (h : IsWallDeletion W W' x r) : LeadsBetween x r r := by
  obtain ⟨P, -, F, -, -, ⟨⟨s, hs⟩, hl, hdown, -, hends, -⟩, hside, -⟩ := isWallDeletion_iff.1 h
  obtain ⟨⟨a, b⟩, hx, -⟩ := SidesSanity.existsUnique_leadsBetween x
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (P := P.complex) (mem_faces.2 (by rw [hl s hs]; rfl))
  have hvF : ({v} : Finset ℕ) ∈ F :=
    hdown s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have key : ∀ c : D.Label 3, (∃ t, v ∈ t ∧ P.complex.label t = some ⟨3, c⟩) → c = r := by
    rintro c ⟨t, hvt, ht⟩
    have h' := hside t (mem_faces.2 (by rw [ht]; rfl)) (fun hF => by simp [hl t hF] at ht)
      ⟨{v}, hvF, Finset.singleton_subset_iff.2 hvt⟩
    simpa using ht.symm.trans h'
  obtain rfl := key a (exists_label_side P hx (hl _ hvF) (hends v hvF).1 (hends v hvF).2)
  obtain rfl := key b (exists_label_secondSide P hx (hl _ hvF) (hends v hvF).1 (hends v hvF).2)
  exact hx

/-- A wall with a side in another region cannot be deleted in the region `r`. -/
theorem not_isWallDeletion_of_side_ne (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b))
    (ha : a ≠ r) {M N : DefectObj D} {W W' : DefectBordism M N} :
    ¬ IsWallDeletion W W' x r := fun h =>
  ha (twoPointSphere_eq_iff.1 (hx.symm.trans (leadsBetween_of_isWallDeletion h))).1

/-- The wall of the round sphere is parametrised by the thickening of the equator. -/
theorem isWallParametrisation_equatorThickening
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ) :
    IsWallParametrisation (wallCobordism hx n) (BordismB.ClosedOrientedManifold.sphere 2)
      equatorThickening := by
  refine ⟨⟨contMDiff_equatorThickening.1, equatorThickening_injective,
    contMDiff_equatorThickening.2⟩, Manifold.sphereTriangulation 2, equatorVertex,
    isOfClass_tetrahedralSphere,
    fun (a b : Fin 4) h => Fin.ext (congrArg (fun v : Fin 6 => (v : ℕ)) h :), fun t => ?_,
    fun s y hs => ?_, fun y z h => toHomeomorph_equator y z h,
    fun c hc _ => hasSimplexSign_equator hx n c hc⟩
  · refine Iff.trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ ((equator_faces t).trans
      (and_congr_right fun _ => ⟨fun h => ⟨x, (label_wallBordism_eq_iff hx).2 ⟨h, rfl⟩⟩,
        fun ⟨_, h⟩ => ((label_wallBordism_eq_iff hx).1 h).1⟩))
  · intro w hw
    have h := Finset.mem_powerset.1
      (Finset.mem_filter.1 ((label_wallBordism_eq_iff hx).1 hs).1).1 (Finset.mem_coe.1 hw)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨(⟨w / 2, show w / 2 < 4 by omega⟩ : Fin 4), by show 2 * (w / 2) = w; omega⟩

/-- **The middle** of a parametrisation is the union of the walls. -/
theorem range_of_isWallParametrisation {S T : DefectSurface D} {M : DefectCobordism S T}
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → M.toBordismB.carrier}
    (h : IsWallParametrisation M F Φ) :
    Set.range (fun p => Φ (p, 0)) = FieldTheoryResults.RTDefect.bordismSpace M ''
      {q | ∃ x, M.shape.complex.labelAt q = some ⟨2, x⟩} :=
  Checks.WallPoints.range_eq_of_isWallParametrisation h

open Checks.WallPoints in
/-- **The orientation** of a parametrisation is that of the walls: the equator with its sides
exchanged thickens the sphere with the other orientation, but does not parametrise the wall. -/
theorem not_isWallParametrisation_oppositeThickening
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ) :
    IsThickening (wallCobordism hx n).toBordismB.orientation oppositeThickening ∧
      ¬ IsWallParametrisation (wallCobordism hx n) oppositeSphere oppositeThickening :=
  ⟨isThickening_opposite, not_isWallParametrisation_opposite hx n⟩

open Manifold in
/-- A cobordism graph of every algebra is a graph on the spherical wall of the 3-sphere, for the
tetrahedral triangulation. -/
theorem exists_isWallGraphIn_tetrahedral {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (A : C) [FrobeniusObj A]
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ) :
    ∃ G : CobordismGraph (S := (emptyDefectSurface D).plain C)
        (S' := (emptyDefectSurface D).plain C) (wallCobordism hx n).toBordismB,
      IsWallGraph A (wallCobordism hx n).toBordismB.orientation
        (F := BordismB.ClosedOrientedManifold.sphere 2)
        equatorThickening (sphereTriangulation 2) G.figure :=
  ⟨TetrahedralGraph.cobordismGraph A, ⟨contMDiff_equatorThickening.1, equatorThickening_injective,
    contMDiff_equatorThickening.2⟩, _, _, isDualGraphDrawing_tetrahedral,
    TetrahedralGraph.figure_cobordismGraph A⟩

section GraphsOfWalls

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DefectSurface D}

/-- The bordism `M` with the ribbon graph `G` in place of its strata. -/
abbrev withGraph (M : DefectCobordism S T)
    (G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB) :
    DecoratedCobordism (S.plain C) (T.plain C) :=
  ⟨M.toBordismB, G, M.weight⟩

/-- The bordism `M` has one wall, of label `x`, in regions of label `r`. -/
def HasOneWall (M : DefectCobordism S T) (x : D.Label 2) (r : D.Label 3) : Prop :=
  ∃ W, IsClosedWall M.shape W x ∧ ∀ s y, M.shape.complex.label s = some y → s ∈ W ∨ y = ⟨3, r⟩

/-- Only walls `x` and regions `r` occur in such a bordism. -/
theorem label_of_hasOneWall {M : DefectCobordism S T} (h : HasOneWall M x r) (s : Finset ℕ)
    (y : Σ i, D.Label i) (hs : M.shape.complex.label s = some y) : y = ⟨2, x⟩ ∨ y = ⟨3, r⟩ :=
  let ⟨_, hW, hreg⟩ := h
  (hreg s y hs).imp_left fun hsW => Option.some.inj (hs.symm.trans (hW.2.1 s hsW))

open scoped Manifold in
/-- `G` is a graph of `A` dual to some triangulation of the wall of `M`. -/
def IsGraphOfWall (A : C) [FrobeniusObj A] (M : DefectCobordism S T)
    (G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB) : Prop :=
  ∃ (F : BordismB.ClosedOrientedManifold 2) (Φ : F.carrier × ℝ → M.toBordismB.carrier)
    (τ : TriangulationB F.carrier), IsWallParametrisation M F Φ ∧
      TriangulationB.IsOfClass (𝓡 2) 1 τ ∧ IsWallGraph A M.toBordismB.orientation Φ τ G.figure

/-- The surfaces at the ends of a bordism with one wall lie in the region. -/
theorem isBulk_of_hasOneWall {M : DefectCobordism S T} (h : HasOneWall M x r) :
    S.IsBulk r ∧ T.IsBulk r := by
  obtain ⟨W, ⟨-, -, hdown, -, hends, -⟩, hreg⟩ := h
  have key : ∀ {N : DefectObj D} (f : ℕ → ℕ), (∀ v, {v} ∈ W → v ∉ f '' N.complex.vertices) →
      (∀ s ∈ N.complex.faces, M.shape.complex.label (s.image f) = N.complex.label s) →
      ∀ s y, N.complex.label s = some y → y = ⟨3, r⟩ := fun {N} f hf hl s y hy => by
    have hs : s ∈ N.complex.faces := mem_faces.2 (by rw [hy]; rfl)
    refine (hreg _ y ((hl s hs).trans hy)).resolve_left fun hW => ?_
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    exact hf (f v) (hdown _ hW _ (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem f hv))
      (Finset.singleton_nonempty _)) ⟨v, N.complex.isSome_of_subset hs
        (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v), rfl⟩
  exact ⟨key M.shape.inMap (fun v hv => (hends v hv).1) M.shape.label_in,
    key M.shape.outMap (fun v hv => (hends v hv).2) M.shape.label_out⟩

/-- Whenever `x` leads from `r` to itself, the sphere that divides the 3-sphere is its one wall, and
every algebra has a graph on it, that dual to the tetrahedron, which is not empty. -/
theorem exists_isGraphOfWall (A : C) [FrobeniusObj A] (hx : LeadsBetween x r r) (n : ℤ) :
    HasOneWall (wallCobordism hx n) x r ∧
      ∃ G, IsGraphOfWall A (wallCobordism hx n) G ∧ G.figure.2.Nonempty := by
  refine ⟨⟨wallSimplices, isClosedWall_wallSimplices hx, fun s _ hw => or_iff_not_imp_left.2
    fun hs => Option.some.inj (hw.symm.trans (label_wallBordism_of_notMem hx hs
      (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hw⟩))))⟩, ?_⟩
  obtain ⟨G, hG⟩ := exists_isWallGraphIn_tetrahedral A hx n
  refine ⟨G, ⟨_, _, _, isWallParametrisation_equatorThickening hx n, isOfClass_tetrahedralSphere,
    hG⟩, ?_⟩
  obtain ⟨-, square, core, -, -, hG2⟩ := hG
  refine ⟨((fun q : RibbonGraphB.unitSquare => equatorThickening (square (1 : Fin 4)
    (2 : Fin 4) (3 : Fin 4) q, 0)), Arrow.mk (ComonObj.comul (X := A))), ?_⟩
  rw [hG2]
  exact ⟨(1 : Fin 4), (2 : Fin 4), (3 : Fin 4), 1,
    ⟨by decide, by decide, TetrahedralGraph.hasSimplexSign_top⟩,
    RibbonGraphB.IsSameCoupon.refl _, by simp⟩

open FurtherTheory.RTDefect (sumCobordism) in
/-- Graphs of the walls of two bordisms, side by side, are one of all walls of their disjoint
union. -/
theorem exists_isGraphOfWall_sum {S' T' : DefectSurface D} {A : C} [FrobeniusObj A]
    {M : DefectCobordism S T} {N : DefectCobordism S' T'}
    {P : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB}
    {Q : CobordismGraph (S := S'.plain C) (S' := T'.plain C) N.toBordismB}
    (hP : IsGraphOfWall A M P) (hQ : IsGraphOfWall A N Q) :
    ∃ K, IsGraphOfWall A (sumCobordism M N) K ∧
      K.figure = P.figure.map Sum.inl ⊔ Q.figure.map Sum.inr := by
  obtain ⟨F, Φ, τ, hΦ, hτ, hP⟩ := hP
  obtain ⟨F', Ψ, τ', hΨ, hτ', hQ⟩ := hQ
  obtain ⟨K, hK⟩ := Checks.WallUnion.exists_graph_sumCobordism P Q
  exact ⟨K, ⟨F.sum F', _, τ.sum τ', Checks.WallUnion.isWallParametrisation_sumCobordism hΦ hΨ,
    FurtherTheory.RTDefect.isOfClass_sum hτ hτ', hK ▸ Checks.WallUnion.isWallGraph_sum hP hQ⟩, hK⟩

/-- The law of graphs gives a bordism with one wall the value of each graph of the wall. -/
theorem map_eq_of_evaluatesWallsByGraphs {k : Type v} [Field k] {Zd : DefectTheory k D}
    {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C))} {A : C}
    [FrobeniusObj A] (h : EvaluatesWallsByGraphs Zd obj map r app A x) {M : DefectCobordism S T}
    (hM : HasOneWall M x r) {G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB}
    (hG : IsGraphOfWall A M G) (hS : S.IsBulk r) (hT : T.IsBulk r) :
    Zd.map M ≫ (app T hT).hom = (app S hS).hom ≫ map (withGraph M G) := by
  obtain ⟨F, Φ, τ, hΦ, hτ, hG⟩ := hG
  exact (h S T hS hT M (label_of_hasOneWall hM) F Φ hΦ τ hτ).2 G hG

open scoped Manifold in
/-- Where no wall occurs, the law says what the agreement in the region says: the value is that of
the bordism without ribbons. -/
theorem map_eq_of_evaluatesWallsByGraphs_bulk {k : Type v} [Field k] {Zd : DefectTheory k D}
    {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C))} {A : C}
    [FrobeniusObj A] (h : EvaluatesWallsByGraphs Zd obj map r app A x) {M : DefectCobordism S T}
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨3, r⟩)
    {G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB} (hG : G.figure = (∅, ∅))
    (hS : S.IsBulk r) (hT : T.IsBulk r) :
    Zd.map M ≫ (app T hT).hom = (app S hS).hom ≫ map (withGraph M G) := by
  have := BordismB.ExtendedSurface.isEmpty_surface_empty
  have hne : ∀ s y, M.shape.complex.label s ≠ some ⟨2, y⟩ := fun s y hs =>
    absurd (congrArg Sigma.fst (hM s _ hs)) (show ¬ (2 : Fin 4) = 3 by decide)
  have hcl : (emptyTriangulation BordismB.ExtendedSurface.empty.surface.carrier).IsOfClass
      (𝓡 2) 1 := ⟨le_rfl, fun s hs => hs.elim⟩
  exact (h S T hS hT M (fun s y hs => Or.inr (hM s y hs)) BordismB.ExtendedSurface.empty.surface
    (fun p => isEmptyElim p.1) ⟨⟨fun p => isEmptyElim p.1, fun p => isEmptyElim p,
      fun p => isEmptyElim p⟩, emptyTriangulation _, Fin.elim0, hcl, fun a => a.elim0,
      fun t => ⟨fun h => h.elim, fun h => absurd h.2.choose_spec (hne _ _)⟩,
      fun s y hs => absurd hs (hne s y),
      fun y => isEmptyElim ((emptyTriangulation _).toHomeomorph y), fun a => (a 0).elim0⟩
    (emptyTriangulation _) hcl).2 G ((isWallGraph_empty_iff A _ _).2 hG)

end GraphsOfWalls

/-- A domain wall, one with another region on either side, is invisible to no theory, although
no bordism has such a wall to delete. -/
theorem not_isInvisibleWall_of_side_ne {k : Type v} [Field k] (Zd : DefectTheory k D)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (hab : a ≠ r ∨ b ≠ r) :
    ¬ IsInvisibleWall Zd r x := fun h =>
  hab.elim (fun ha => ha ((twoPointSphere_eq_iff).1 (hx.symm.trans h.1)).1)
    fun hb => hb ((twoPointSphere_eq_iff).1 (hx.symm.trans h.1)).2

section Invisible

variable (k : Type v) [Field k]

/-- The trivial theory sees no wall between two sides of one region. -/
theorem isInvisibleWall_unitTheory (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    IsInvisibleWall (unitTheory k D) r x :=
  ⟨hx, fun _ _ _ _ _ _ => rfl⟩

/-- The theory that vanishes on the wall sees it. -/
theorem not_isInvisibleWall_avoidingTheory
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    ¬ IsInvisibleWall (avoidingTheory (k := k) x) r x := fun h => by
  have h1 := h.2 _ _ (wallCobordism hx 0) (plainCobordism x r 0) (isWallDeletion_sphere hx) rfl
  have hw : Occurs x (wallCobordism hx 0).shape.complex :=
    ⟨{0}, (label_wallBordism_eq_iff hx).2 ⟨by decide, rfl⟩⟩
  have hp : ¬ Occurs x (plainCobordism x r 0).shape.complex :=
    fun ⟨s, hs⟩ => label_plainBordism_ne x s hs
  have he : ¬ Occurs x (emptyDefectSurface D).shape.complex := fun ⟨s, hs⟩ => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hs
  change avoidingMap (x := x) (k := k) _ = avoidingMap _ at h1
  rw [avoidingMap_of hw, avoidingMap_of_not hp] at h1
  have h2 : (𝟙 (avoidingObj x k (emptyDefectSurface D)) : _) = 0 := by
    rw [h1]
    exact (avoidingLine he).hom_inv_id.symm
  have h3 : (𝟙 (𝟙_ (ModuleCat.{v} k)) : _) = 0 := by
    rw [← (avoidingLine (k := k) he).inv_hom_id,
      ← Category.id_comp (avoidingLine (k := k) he).hom, h2]
    simp
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h3)

/-- The label `y` of other walls occurs after the deletion exactly if it did before. -/
theorem occurs_iff_of_isWallDeletion {M N : DefectObj D} {W W' : DefectBordism M N}
    {y : D.Label 2} (hy : y ≠ x) (h : IsWallDeletion W W' x r) :
    Occurs y W.complex ↔ Occurs y W'.complex := by
  obtain ⟨P, P', F, e, e', hF, -, -, -, hl, -⟩ := h
  have hP : Occurs y P.complex ↔ Occurs y P'.complex := by
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [hl, if_neg fun hsF => hy ?_, hs]
      rw [hF.2.1 s hsF] at hs
      simpa using hs.symm
    · rintro ⟨s, hs⟩
      rw [hl] at hs
      split_ifs at hs with hsF
      · simp at hs
      · exact ⟨s, hs⟩
  constructor
  · exact fun hW => occurs_of_isoRelEnds_symm P'.hasEnds e'
      (hP.1 (occurs_of_isoRelEnds_symm W.hasEnds (Prebordism.IsoRelEnds.symm e) hW))
  · exact fun hW => occurs_of_isoRelEnds_symm P.hasEnds e
      (hP.2 (occurs_of_isoRelEnds_symm W'.hasEnds (Prebordism.IsoRelEnds.symm e') hW))

/-- The theory that vanishes on the walls `y` does not see the other walls `x`, though it is not
constant. -/
theorem isInvisibleWall_avoidingTheory (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r))
    {y : D.Label 2} (hy : y ≠ x) : IsInvisibleWall (avoidingTheory (k := k) y) r x := by
  refine ⟨hx, fun S T M M' h _ => ?_⟩
  change avoidingMap (x := y) (k := k) M = avoidingMap (x := y) M'
  by_cases hM : Occurs y M.shape.complex
  · rw [avoidingMap_of hM, avoidingMap_of ((occurs_iff_of_isWallDeletion hy h).1 hM)]
  · rw [avoidingMap_of_not hM,
      avoidingMap_of_not fun h' => hM ((occurs_iff_of_isWallDeletion hy h).2 h')]

open FurtherNotions.RTDefect in
/-- Surface strata that can be deleted are closed walls: they end on no line, pass through no point
and do not reach the ends, and on both sides of them lie regions of the label `r`. -/
theorem isClosed_of_isFilling {M N : DefectObj D} {P P' : DefectBordism M N}
    {F : Finset (Finset ℕ)} (hF : IsWallUnion P F x) (hx : LeadsBetween x r r)
    (h : IsFilling P P' F r) :
    (∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F) ∧
      (∀ v, {v} ∈ F → v ∉ P.inMap '' M.complex.vertices ∧ v ∉ P.outMap '' N.complex.vertices) ∧
      ∀ s ∈ F, ∀ t ∈ P.complex.faces, s ⊆ t → t ∉ F → P.complex.label t = some ⟨3, r⟩ :=
  ⟨fun _ hs _ hts ht => mem_of_subset_of_isFilling h hF hs hts ht,
    fun _ hv => notMem_ends_of_isFilling h hF hv,
    fun _ hs _ ht hst htF => label_beside_of_isFilling h hF hx hs hst htF ht⟩

open FurtherNotions.RTDefect in
/-- **One wall at a time is enough**: deleting any surface strata with the label of an invisible
wall, where this leaves a bordism between the same surfaces, does not change the value. -/
theorem map_eq_of_isFilling {Zd : DefectTheory k D} (hx : IsInvisibleWall Zd r x)
    {S T : DefectSurface D} {M M' : DefectCobordism S T} {F : Finset (Finset ℕ)}
    (hF : IsWallUnion M.shape F x) (h : IsFilling M.shape M'.shape F r)
    (hw : M.weight = M'.weight) : Zd.map M = Zd.map M' := by
  have step : ∀ {M M' : DefectCobordism S T} {F : Finset (Finset ℕ)}, IsClosedWall M.shape F x →
      IsFilling M.shape M'.shape F r → M.weight = M'.weight → Zd.map M = Zd.map M' :=
    fun {M M' F} hF h hw => hx.2 S T M M' (isWallDeletion_iff.2 ⟨_, _, F,
      Prebordism.IsoRelEnds.refl M.shape.hasEnds.collared,
      Prebordism.IsoRelEnds.refl M'.shape.hasEnds.collared, hF,
      fun t ht htF ⟨s, hs, hst⟩ =>
        label_beside_of_isFilling h (isWallUnion_of_isClosedWall hF) hx.1 hs hst htF ht, h⟩) hw
  have key : ∀ {P P' : DefectBordism S.shape T.shape},
      Relation.TransGen (fun Q Q' => ∃ F, IsClosedWall Q F x ∧ IsFilling Q Q' F r) P P' →
        ∀ M M' : DefectCobordism S T, M.shape = P → M'.shape = P' → M.weight = M'.weight →
          Zd.map M = Zd.map M' := fun {P P'} hP => by
    induction hP using Relation.TransGen.head_induction_on with
    | single h =>
      rintro M M' rfl rfl hw
      obtain ⟨F, hF, h⟩ := h
      exact step hF h hw
    | head h _ ih =>
      rintro M M' rfl hM' hw
      obtain ⟨F, hF, h⟩ := h
      exact (step (M' := fillWalls M h (isWallUnion_of_isClosedWall hF)) hF h rfl).trans
        (ih _ M' rfl hM' hw)
  exact key (exists_isFilling_iff_transGen.1 ⟨F, hF, h⟩) M M' rfl rfl hw

/-- The factor is not zero. -/
theorem not_isWallFusion_zero (Zd : DefectTheory k D) (x y z : D.Label 2) (q : D.Label 3) :
    ¬ IsWallFusion Zd r x y z q (0 : k) := fun h => h.1.2 rfl

/-- **Where no region is named** beyond the second wall, it is the one before the first: the second
wall leads back from the slab, and the wall that replaces both has this region on its two sides. -/
theorem leadsBack_of_isWallFusion (Zd : DefectTheory k D) {c : k}
    (h : IsWallFusion Zd r x y z q c) : LeadsBetween y q r ∧ LeadsBetween z r r :=
  ⟨h.1.1.2.1, h.1.1.2.2⟩

/-- In the trivial theory the factor must be a root of unity of the order of the Euler
characteristic of every slab that is replaced. -/
theorem zpow_eq_one_of_isWallFusion_unitTheory {x y z : D.Label 2} {q r' : D.Label 3} {c : k}
    (h : IsWallFusion (unitTheory k D) r x y z q c r') {S T : DefectSurface D}
    {M M' : DefectCobordism S T} {χ : ℤ} (hs : IsSlabReplacement M.shape M'.shape x y z r q χ r')
    (hw : M.weight = M'.weight) : c ^ χ = 1 := by
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    (h.2 S T M M' χ hs hw)
  exact ((mul_one (c ^ χ)).symm.trans h1.symm)

/-- The inside of the slab is the staircase over the boundary of the tetrahedron. -/
theorem isStaircase_slabInside : IsStaircase wallSimplices (· + 1) slabInside := fun s => by
  constructor
  · intro hs
    have key : ∀ s ∈ slabInside, (s.filter Even).Nonempty ∧
        ((s.filter fun v => ¬ Even v).image (· - 1)).Nonempty ∧
        s.filter Even ∪ (s.filter fun v => ¬ Even v).image (· - 1) ∈ wallSimplices ∧
        (∀ a ∈ s.filter Even, ∀ b ∈ (s.filter fun v => ¬ Even v).image (· - 1), a ≤ b) ∧
        s = s.filter Even ∪ ((s.filter fun v => ¬ Even v).image (· - 1)).image (· + 1) := by
      decide +kernel
    exact ⟨_, _, key s hs⟩
  · rintro ⟨A, B, hA, hB, hF, hle, rfl⟩
    have key : ∀ F ∈ wallSimplices, ∀ A ∈ F.powerset, ∀ B ∈ F.powerset, A.Nonempty →
        B.Nonempty → (∀ a ∈ A, ∀ b ∈ B, a ≤ b) → A ∪ B.image (· + 1) ∈ slabInside := by
      decide +kernel
    exact key _ hF A (Finset.mem_powerset.2 Finset.subset_union_left) B
      (Finset.mem_powerset.2 Finset.subset_union_right) hA hB hle

/-- The slab between the two spheres is oriented as the product. -/
theorem isProductOriented_slabBetween (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') :
    IsProductOriented wallSimplices (· + 1) (slabBetween hx hy hz true).complex.orient := by
  intro s hs hc
  have ho : ∀ t, (slabBetween hx hy hz true).complex.orient t = (shadedSlab true).orient t :=
    orient_threeSlab true
  simp only [ho]
  have key : ∀ s ∈ wallSimplices, s.card = 3 →
      topOrient (slabShade true) 0 slabSign (s.image (· + 1)) * relabelSign (· + 1) s =
          topOrient (slabShade true) 0 slabSign s ∧
        ∀ c ∈ s, (∀ b ∈ s, b ≤ c) →
          topOrient (slabShade true) 0 slabSign (insert (c + 1) s) * shuffleSign s {c + 1} =
            topOrient (slabShade true) 0 slabSign s := by
    decide +kernel
  exact key s hs hc

/-- Whenever `x` leads from `r` to `q`, `y` from `q` to `r'` and `z` from `r` to `r'`, there are
parallel spheres `x` and `y` in the 3-sphere that one sphere `z` replaces. -/
theorem isSlabReplacement_between (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') :
    IsSlabReplacement (slabBetween hx hy hz true) (slabBetween hx hy hz false) x y z r q 2 r' := by
  have hends : ∀ v : ℕ, v ∉ id '' (emptyDefectObj D).complex.vertices := fun v => by
    simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  have hdown : ∀ F ∈ [wallSimplices, upperWall], ∀ s ∈ F, ∀ t ∈ s.powerset, t.Nonempty →
      t ∈ F := by
    decide +kernel
  have hedge : ∀ F ∈ [wallSimplices, upperWall], ∀ v ∈ Finset.range 8, ∀ w ∈ Finset.range 8,
      {v} ∈ F → {w} ∈ F → ({v, w} : Finset ℕ) ∈ F := by
    decide +kernel
  have hsub : ∀ F ∈ [wallSimplices, upperWall], ∀ s ∈ F, s ⊆ Finset.range 8 := by
    decide +kernel
  have hint : ∀ F ∈ [wallSimplices, upperWall], ∀ s ∈ F, ∀ t ∈ wallSimplices ∪ upperWall,
      (s ∩ t).Nonempty → t ∈ F := by
    decide +kernel
  have hwall : ∀ F ∈ [wallSimplices, upperWall], F.Nonempty → ∀ w,
      (∀ s ∈ F, (slabBetween hx hy hz true).complex.label s = some ⟨2, w⟩) →
      IsClosedWall (slabBetween hx hy hz true) F w := fun F hF hne w hl =>
    ⟨hne, hl, fun s hs t ht htn => hdown F hF s hs t (Finset.mem_powerset.2 ht) htn,
      fun s hs t ht h => hint F hF s hs t (mem_walls_of_label_slabBetween hx hy hz ht) h,
      fun v _ => ⟨hends v, hends v⟩,
      fun v w hv hw => Relation.ReflTransGen.single (hedge F hF v
        (hsub F hF _ hv (Finset.mem_singleton_self v)) w
        (hsub F hF _ hw (Finset.mem_singleton_self w)) hv hw)⟩
  have hr : ∀ {s : Finset ℕ}, (threeShade true s).isSome = true →
      s ∈ (Finset.range 8).powerset := fun h =>
    Finset.mem_powerset.2 (subset_of_slabShade ((isSome_threeShade true _).symm.trans h))
  have hface : ∀ {t}, t ∈ (slabBetween hx hy hz true).complex.faces → (threeShade true t).isSome :=
    isSome_of_mem_slabBetween hx hy hz
  refine ⟨_, _, wallSimplices, upperWall, slabInside, (· + 1),
    Prebordism.IsoRelEnds.refl (slabBetween hx hy hz true).hasEnds.collared,
    Prebordism.IsoRelEnds.refl (slabBetween hx hy hz false).hasEnds.collared,
    hwall _ (by simp) ⟨{0}, by decide⟩ x fun s hs => label_slabBetween hx hy hz
      ((threeShade_mem s (Finset.mem_powerset.2 (hsub _ (by simp) s hs))).1.1 hs),
    hwall _ (by simp) ⟨{1}, by decide +kernel⟩ y fun s hs => label_slabBetween hx hy hz
      ((threeShade_mem s (Finset.mem_powerset.2 (hsub _ (by simp) s hs))).2.1 hs),
    ⟨hx, hy, hz⟩, wallEulerChar_wallSimplices.symm, by decide +kernel,
    ⟨fun a _ b _ h => Nat.succ_injective h, rfl⟩, isStaircase_slabInside,
    fun s hs => label_slabBetween hx hy hz (threeShade_slabInside s (Finset.mem_filter.1 hs).1 hs),
    fun t ht hn => ⟨fun h => label_slabBetween hx hy hz
        (threeShade_below t (hr (hface ht)) (hface ht) hn h),
      fun h => label_slabBetween hx hy hz (threeShade_above t (hr (hface ht)) (hface ht) hn h)⟩,
    isProductOriented_slabBetween hx hy hz, rfl, rfl, fun s => label_slabBetween_merged hx hy hz,
    fun s hs => ?_⟩
  change (threeSlab false).orient s = (threeSlab true).orient s
  rw [orient_threeSlab, orient_threeSlab]
  exact orient_merged (D := wallData) wallData.adjacency_wall hs

/-- So two parallel spheres with one label, in one region, are replaced by the lower one. -/
theorem isSlabReplacement_sphere (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    IsSlabReplacement (slabShadedBordism true hx) (slabShadedBordism false hx) x x x r r 2 := by
  rw [slabShadedBordism_eq, slabShadedBordism_eq]
  exact isSlabReplacement_between hx hx hx

/-- **Parallel walls must lead one way**: when the lower of two parallel spheres `x` and `y` in one
region is reversed, so that both lead out of the slab, no wall replaces them, though all labels
fit. -/
theorem not_isSlabReplacement_of_reversed (hx : LeadsBetween x r r) (hy : LeadsBetween y r r)
    (hz : LeadsBetween z r r) (hxy : x ≠ y)
    {P W : DefectBordism (emptyDefectObj D) (emptyDefectObj D)}
    (hl : P.complex.label = (slabBetween hx hy hz true).complex.label)
    (hw : ∀ s ∈ wallSimplices, s.card = 3 →
      P.complex.orient s = -(slabBetween hx hy hz true).complex.orient s)
    (hr : ∀ s, s.card = 4 → P.complex.orient s = (slabBetween hx hy hz true).complex.orient s)
    {z' : D.Label 2} {χ : ℤ} : ¬ IsSlabReplacement P W x y z' r r χ :=
  FurtherNotions.RTDefect.not_isSlabReplacement_of_reversed hx hy hz hxy hl hw hr

/-- There is such a sphere with a reversed wall. -/
theorem exists_reversed_slab (hx : LeadsBetween x r r) (hy : LeadsBetween y r r)
    (hz : LeadsBetween z r r) : ∃ P : DefectBordism (emptyDefectObj D) (emptyDefectObj D),
      P.complex.label = (slabBetween hx hy hz true).complex.label ∧
      (∀ s ∈ wallSimplices, s.card = 3 →
        P.complex.orient s = -(slabBetween hx hy hz true).complex.orient s) ∧
      ∀ s, s.card = 4 → P.complex.orient s = (slabBetween hx hy hz true).complex.orient s :=
  ⟨_, FurtherNotions.RTDefect.reversedSlab_spec hx hy hz⟩

/-- In a replacement the slab has its label in the first bordism and the new wall its label in
the second. -/
theorem labels_of_isSlabReplacement {M N : DefectObj D} {W W' : DefectBordism M N}
    {x y z : D.Label 2} {r q : D.Label 3} {χ : ℤ} (h : IsSlabReplacement W W' x y z r q χ) :
    (∃ t, W.complex.label t = some ⟨3, q⟩) ∧ ∃ t, W'.complex.label t = some ⟨2, z⟩ := by
  obtain ⟨P, P', F₀, F₁, G, up, e, e', hF₀, -, -, -, -, -, hG, hq, -, -, -, -, hl, -⟩ := h
  have back : ∀ {V Q : DefectBordism M N} {u : Σ i, D.Label i}, V.Equivalent Q →
      (∃ t, Q.complex.label t = some u) → ∃ t, V.complex.label t = some u := by
    rintro V Q u he ⟨t, ht⟩
    rcases Prebordism.exists_label_of_collarEquiv (W := Q.toPrebordism) (V := V.toPrebordism)
      Q.hasEnds V.hasEnds (Prebordism.IsoRelEnds.symm he) ht with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, ht⟩
    · exact ⟨_, (V.label_in t (mem_faces.2 (by rw [ht]; rfl))).trans ht⟩
    · exact ⟨_, (V.label_out t (mem_faces.2 (by rw [ht]; rfl))).trans ht⟩
  obtain ⟨s, hs⟩ := hF₀.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces.2 (by rw [hF₀.2.1 s hs]; rfl))
  have hv₀ : {v} ∈ F₀ :=
    hF₀.2.2.1 s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  refine ⟨back e ⟨_, hq ({v} ∪ Finset.image up {v}) ((hG _).2 ⟨{v}, {v}, ?_, ?_, ?_, ?_, rfl⟩)⟩,
    back e' ⟨s, by rw [hl, if_pos hs]⟩⟩
  · exact Finset.singleton_nonempty v
  · exact Finset.singleton_nonempty v
  · simpa using hv₀
  · simp

/-- The far region occurs in the bordism with the new wall. -/
theorem farRegion_of_isSlabReplacement {M N : DefectObj D} {W W' : DefectBordism M N}
    {x y z : D.Label 2} {r q r' : D.Label 3} {χ : ℤ}
    (h : IsSlabReplacement W W' x y z r q χ r') : ∃ t, W'.complex.label t = some ⟨3, r'⟩ := by
  obtain ⟨P, P', F₀, F₁, G, up, -, e', hF₀, -, -, -, -, -, hG, hq, -, -, -, -, hl, -⟩ := h
  obtain ⟨s, hs⟩ := hF₀.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces.2 (by rw [hF₀.2.1 s hs]; rfl))
  have hv₀ : {v} ∈ F₀ :=
    hF₀.2.2.1 s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have ht : ({v} ∪ Finset.image up {v}) ∈ G :=
    (hG _).2 ⟨{v}, {v}, Finset.singleton_nonempty v, Finset.singleton_nonempty v,
      by simpa using hv₀, by simp, rfl⟩
  have hne : ({v} ∪ Finset.image up {v}) ∉ F₀ := fun h' => by
    have hz := (hq _ ht).symm.trans (hF₀.2.1 _ h')
    exact absurd (congrArg Sigma.fst (Option.some.inj hz)) (show (3 : Fin 4) ≠ 2 by decide)
  have ht' : P'.complex.label ({v} ∪ Finset.image up {v}) = some ⟨3, r'⟩ := by
    rw [hl, if_neg hne, if_pos (Finset.mem_union_left _ ht)]
  rcases Prebordism.exists_label_of_collarEquiv (W := P'.toPrebordism) (V := W'.toPrebordism)
    P'.hasEnds W'.hasEnds (Prebordism.IsoRelEnds.symm e') ht' with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, ht⟩
  · exact ⟨_, (W'.label_in t (mem_faces.2 (by rw [ht]; rfl))).trans ht⟩
  · exact ⟨_, (W'.label_out t (mem_faces.2 (by rw [ht]; rfl))).trans ht⟩

/-- The source's case. With the far region not named both outer regions carry one label. -/
theorem outer_of_isSlabReplacement {M N : DefectObj D} {W W' : DefectBordism M N}
    {x y z : D.Label 2} {r q : D.Label 3} {χ : ℤ} (h : IsSlabReplacement W W' x y z r q χ) :
    ∃ (P : DefectBordism M N) (F₀ F₁ G : Finset (Finset ℕ)), W.Equivalent P ∧
      IsClosedWall P F₀ x ∧ IsClosedWall P F₁ y ∧ (∀ s ∈ G, P.complex.label s = some ⟨3, q⟩) ∧
      ∀ t ∈ P.complex.faces, t ∉ G ∪ (F₀ ∪ F₁) → (∃ s ∈ F₀ ∪ F₁, s ⊆ t) →
        P.complex.label t = some ⟨3, r⟩ := by
  obtain ⟨P, P', F₀, F₁, G, up, e, -, h₀, h₁, -, -, -, -, -, hG, hside, -⟩ := h
  refine ⟨P, F₀, F₁, G, e, h₀, h₁, hG, fun t ht hn ⟨s, hs, hst⟩ => ?_⟩
  rcases Finset.mem_union.1 hs with hs | hs
  · exact (hside t ht hn).1 ⟨s, hs, hst⟩
  · exact (hside t ht hn).2 ⟨s, hs, hst⟩

/-- The sides of the three walls between three regions. -/
theorem leadsBetween_threeSides (a : Fin 3) : LeadsBetween (threeSidesData.wall a)
    (threeSidesData.region (threeSides a).1) (threeSidesData.region (threeSides a).2) :=
  rfl

/-- An example between three regions: parallel spheres with walls from the region `0` to `1` and
from `1` to `2` are replaced by one sphere with a wall from `0` to `2`. -/
theorem isSlabReplacement_threeRegions :
    IsSlabReplacement (threeSlabBordism true) (threeSlabBordism false) (threeSidesData.wall 0)
      (threeSidesData.wall 1) (threeSidesData.wall 2) (threeSidesData.region 0)
      (threeSidesData.region 1) 2 (threeSidesData.region 2) := by
  rw [threeSlabBordism_eq, threeSlabBordism_eq]
  exact isSlabReplacement_between (leadsBetween_threeSides 0) (leadsBetween_threeSides 1)
    (leadsBetween_threeSides 2)

/-- The far region is that beyond the second wall: the middle one does not do. -/
theorem not_isSlabReplacement_threeRegions :
    ¬ IsSlabReplacement (threeSlabBordism true) (threeSlabBordism false) (threeSidesData.wall 0)
      (threeSidesData.wall 1) (threeSidesData.wall 2) (threeSidesData.region 0)
      (threeSidesData.region 1) 2 (threeSidesData.region 1) := fun h => by
  obtain ⟨t, ht⟩ := farRegion_of_isSlabReplacement h
  change threeShade false t = _ at ht
  unfold threeShade at ht
  split_ifs at ht with hs hw h0 h1 h2
  all_goals first
    | simpa using congrArg (fun u : Σ i, ThreeLabel i => ((u.1 : ℕ), (u.2.1 : ℕ)))
        (Option.some.inj ht)
    | simp_all

/-- No two walls from `0` to `1` and from `1` to `2` have one region on both far sides, so with the
far region not named there is no such replacement. -/
theorem not_isSlabReplacement_sameOuter {M N : DefectObj threeSidesData}
    (W W' : DefectBordism M N) (χ : ℤ) :
    ¬ IsSlabReplacement W W' (threeSidesData.wall 0) (threeSidesData.wall 1)
      (threeSidesData.wall 2) (threeSidesData.region 0) (threeSidesData.region 1) χ := fun h => by
  obtain ⟨P, P', F₀, F₁, G, up, -, -, h₀, h₁, -, -, -, -, -, hG, hside, -⟩ := h
  obtain ⟨s, hs⟩ := h₁.1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces.2 (by rw [h₁.2.1 s hs]; rfl))
  have hv₁ : {v} ∈ F₁ :=
    h₁.2.2.1 s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  refine false_of_noSecondSide (a := threeSidesData.region 1) (b := threeSidesData.region 2) P rfl
    (h₁.2.1 _ hv₁) (h₁.2.2.2.2.1 v hv₁).1 (h₁.2.2.2.2.1 v hv₁).2 fun t hvt hl => ?_
  by_cases ht : t ∈ G ∪ (F₀ ∪ F₁)
  · rcases Finset.mem_union.1 ht with ht | ht
    · exact absurd (congrArg (fun u : Σ i, ThreeLabel i => (u.2.1 : ℕ))
        (Option.some.inj ((hG t ht).symm.trans hl))) (show (1 : ℕ) ≠ 2 by decide)
    rcases Finset.mem_union.1 ht with ht | ht
    · exact absurd (congrArg Sigma.fst (Option.some.inj ((h₀.2.1 t ht).symm.trans hl)))
        (show (2 : Fin 4) ≠ 3 by decide)
    · exact absurd (congrArg Sigma.fst (Option.some.inj ((h₁.2.1 t ht).symm.trans hl)))
        (show (2 : Fin 4) ≠ 3 by decide)
  · have h' := (hside t (mem_faces.2 (by rw [hl]; rfl)) ht).2
      ⟨{v}, hv₁, Finset.singleton_subset_iff.2 hvt⟩
    exact absurd (congrArg (fun u : Σ i, ThreeLabel i => (u.2.1 : ℕ))
      (Option.some.inj (h'.symm.trans hl))) (show (0 : ℕ) ≠ 2 by decide)

/-- A value, for all walls that fuse: there are two parallel spheres of them in the 3-sphere, and
fusing these multiplies the number by the square of the factor, as the sphere has Euler
characteristic two. -/
theorem map_slab_of_isWallFusion (Zd : DefectTheory k D) {c : k}
    (h : IsWallFusion Zd r x y z q c r') (n : ℤ) :
    Zd.map (slabBetweenCobordism h.1.1.1 h.1.1.2.1 h.1.1.2.2 false n) =
      c ^ 2 • Zd.map (slabBetweenCobordism h.1.1.1 h.1.1.2.1 h.1.1.2.2 true n) :=
  (h.2 _ _ (slabBetweenCobordism h.1.1.1 h.1.1.2.1 h.1.1.2.2 true n)
    (slabBetweenCobordism h.1.1.1 h.1.1.2.1 h.1.1.2.2 false n) 2
    (isSlabReplacement_between h.1.1.1 h.1.1.2.1 h.1.1.2.2) rfl).trans
      (congrArg (· • _) (zpow_natCast c 2))

/-- The slab between these spheres is the staircase over the boundary of the tetrahedron, oriented
as the product, and the sphere has Euler characteristic two; so every theory in which the walls
fuse with the factor `c` gives the one sphere `c²` times the value of the two. -/
theorem spheres_of_isWallFusion (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') :
    (IsStaircase wallSimplices (· + 1) slabInside ∧
        IsProductOriented wallSimplices (· + 1) (slabBetween hx hy hz true).complex.orient ∧
        wallEulerChar wallSimplices = 2) ∧
      ∀ (Zd : DefectTheory k D) (c : k), IsWallFusion Zd r x y z q c r' → ∀ n,
        Zd.map (slabBetweenCobordism hx hy hz false n) =
          c ^ 2 • Zd.map (slabBetweenCobordism hx hy hz true n) :=
  ⟨⟨isStaircase_slabInside, isProductOriented_slabBetween hx hy hz, wallEulerChar_wallSimplices⟩,
    fun Zd _ h n => map_slab_of_isWallFusion k Zd h n⟩

/-- The usual normalisation, by the fused wall, has the inverse factor: two parallel walls are worth
`(c⁻¹) ^ χ` times the wall that they fuse to. -/
theorem map_eq_inv_of_isWallFusion (Zd : DefectTheory k D) {c : k}
    (h : IsWallFusion Zd r x y z q c r') {S T : DefectSurface D} {M M' : DefectCobordism S T}
    {χ : ℤ} (hs : IsSlabReplacement M.shape M'.shape x y z r q χ r') (hw : M.weight = M'.weight) :
    Zd.map M = c⁻¹ ^ χ • Zd.map M' := by
  rw [h.2 S T M M' χ hs hw, smul_smul, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero _ h.1.2), one_smul]

/-- So the factor is determined up to its sign, unless the two spheres are worth zero. -/
theorem sq_eq_sq_of_isWallFusion (Zd : DefectTheory k D) {c c' : k}
    (h : IsWallFusion Zd r x y z q c r') (h' : IsWallFusion Zd r x y z q c' r')
    (h0 : Zd.map (slabBetweenCobordism h.1.1.1 h.1.1.2.1 h.1.1.2.2 true 0) ≠ 0) : c ^ 2 = c' ^ 2 :=
  smul_left_injective k h0 ((map_slab_of_isWallFusion k Zd h 0).symm.trans
    (map_slab_of_isWallFusion k Zd h' 0))

/-- Walls that do not meet do not fuse, in any theory: of the walls from the region `0` to `1`, from
`1` to `2` and from `0` to `2`, the first two do not fuse in the other order. -/
theorem not_isWallFusion_threeRegions_swap (Zd : DefectTheory k threeSidesData) (c : k) :
    ¬ IsWallFusion Zd (threeSidesData.region 0) (threeSidesData.wall 1) (threeSidesData.wall 0)
      (threeSidesData.wall 2) (threeSidesData.region 1) c (threeSidesData.region 2) := fun h =>
  absurd (congrArg (·.1) ((twoPointSphere_eq_iff (L := ThreeLabel)).1 h.1.1.1).1) (by decide)

/-- The trivial theory fuses walls with these sides with the factor one, and with no factor whose
square is not one. -/
theorem isWallFusion_unitTheory (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') :
    IsWallFusion (unitTheory k D) r x y z q (1 : k) r' ∧
      ∀ c : k, c ^ 2 ≠ 1 → ¬ IsWallFusion (unitTheory k D) r x y z q c r' := by
  refine ⟨⟨⟨⟨hx, hy, hz⟩, one_ne_zero⟩, fun _ _ _ _ χ _ _ => ?_⟩, fun c hc h => hc ?_⟩
  · rw [one_zpow, one_smul]
    rfl
  · exact (zpow_natCast c 2).symm.trans (zpow_eq_one_of_isWallFusion_unitTheory k h
      (M := slabBetweenCobordism hx hy hz true 0) (M' := slabBetweenCobordism hx hy hz false 0)
      (isSlabReplacement_between hx hy hz) rfl)

/-- An example are the walls between three regions. -/
theorem not_isWallFusion_threeRegions {c : k} (hc : c ^ 2 ≠ 1) :
    ¬ IsWallFusion (unitTheory k threeSidesData) (threeSidesData.region 0) (threeSidesData.wall 0)
      (threeSidesData.wall 1) (threeSidesData.wall 2) (threeSidesData.region 1) c
      (threeSidesData.region 2) :=
  (isWallFusion_unitTheory k (leadsBetween_threeSides 0) (leadsBetween_threeSides 1)
    (leadsBetween_threeSides 2)).2 c hc

/-- With two regions and two walls, two walls of one label are not replaced by one of the other
label, nor do they enclose the other region. -/
theorem not_isSlabReplacement_twoWall :
    ¬ IsSlabReplacement (slabShadedBordism true (twoWallData.adjacency_wall false))
        (slabShadedBordism false (twoWallData.adjacency_wall false)) (twoWallData.wall false)
        (twoWallData.wall false) (twoWallData.wall false) (twoWallData.region false)
        (twoWallData.region true) 2 ∧
      ¬ IsSlabReplacement (slabShadedBordism true (twoWallData.adjacency_wall false))
        (slabShadedBordism false (twoWallData.adjacency_wall false)) (twoWallData.wall false)
        (twoWallData.wall false) (twoWallData.wall true) (twoWallData.region false)
        (twoWallData.region false) 2 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨t, ht⟩, -⟩ := labels_of_isSlabReplacement h
    change (slabShade true t).map _ = _ at ht
    obtain ⟨⟨i, b⟩, -, hb⟩ := Option.map_eq_some_iff.1 ht
    obtain rfl : i = 3 := congrArg Sigma.fst hb
    have e : shadeMap (D := twoWallData) (twoWallData.wall false) (twoWallData.region false)
        (twoWallData.region false) 3 b = twoWallData.region false := by
      simp [shadeMap]
    rw [e] at hb
    exact Bool.false_ne_true (congrArg (fun u : Σ i, TwoWallLabel i => u.2.1) hb)
  · obtain ⟨-, t, ht⟩ := labels_of_isSlabReplacement h
    change (slabShade false t).map _ = _ at ht
    obtain ⟨⟨i, b⟩, -, hb⟩ := Option.map_eq_some_iff.1 ht
    obtain rfl : i = 2 := congrArg Sigma.fst hb
    exact Bool.false_ne_true (congrArg (fun u : Σ i, TwoWallLabel i => u.2.1) hb)

/-- Replacing two parallel walls by the first, when the slab has the region beyond the second, is
deleting the second; the region before the first may be another. -/
theorem isWallDeletion_of_isSlabReplacement {M N : DefectObj D} {W W' : DefectBordism M N}
    {y : D.Label 2} {q : D.Label 3} {χ : ℤ} (h : IsSlabReplacement W W' x y x r q χ q) :
    IsWallDeletion W W' y q := by
  obtain ⟨P, P', F₀, F₁, G, up, hP, hP', h₀, h₁, -, -, hdis, -, -, hG, hside, -, hin, hout, hl,
    ho⟩ := h
  refine isWallDeletion_iff.2 ⟨P, P', F₁, hP, hP', h₁, fun t ht hn ⟨s, hs, hst⟩ => ?_, hin, hout,
    fun s => ?_, fun s hs => ?_⟩
  · by_cases htG : t ∈ G
    · exact hG t htG
    by_cases ht₀ : t ∈ F₀
    · exact absurd hs (Finset.disjoint_left.1 hdis (h₀.2.2.1 t ht₀ s hst
        (nonempty_of_mem_faces (mem_faces.2 (by rw [h₁.2.1 s hs]; rfl)))))
    · exact (hside t ht (by simp [htG, ht₀, hn])).2 ⟨s, hs, hst⟩
  · rw [hl]
    by_cases hs₁ : s ∈ F₁
    · rw [if_neg fun h => Finset.disjoint_left.1 hdis h hs₁,
        if_pos (Finset.mem_union_right _ hs₁), if_pos hs₁]
    · rw [if_neg hs₁]
      split_ifs with hs₀ hsG
      · exact (h₀.2.1 s hs₀).symm
      · exact (hG s ((Finset.mem_union.1 hsG).resolve_right hs₁)).symm
      · rfl
  · by_cases hG' : s ∈ G ∧ s.card ≠ 4
    · have h3 : ∀ Q : DefectBordism M N, Q.complex.label s = some ⟨3, q⟩ →
          Q.complex.orient s = 1 := fun Q hQ => Q.complex.orient_eq_one s fun z hz => by
        obtain rfl : z = ⟨3, q⟩ := Option.some.inj (hz.symm.trans hQ)
        simpa using hG'.2
      have hl' := hl s
      rw [if_neg (fun h => by simpa [h₀.2.1 s h] using hG s hG'.1),
        if_pos (Finset.mem_union_left _ hG'.1)] at hl'
      rw [h3 P (hG s hG'.1), h3 P' hl']
    · refine ho s ?_
      simp only [Finset.mem_union]
      tauto

/-- Where the law says anything, the walls have the sides named. -/
theorem sides_of_isSlabReplacement {M N : DefectObj D} {W W' : DefectBordism M N}
    {x y z : D.Label 2} {q r' : D.Label 3} {χ : ℤ} (h : IsSlabReplacement W W' x y z r q χ r') :
    LeadsBetween x r q ∧ LeadsBetween y q r' ∧ LeadsBetween z r r' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

/-- An invisible wall is neutral for fusion: set parallel beyond a wall `x`, which may lead from one
region to another, it leaves `x`, with the factor one.  So the invisible one of two parallel spheres
can be dropped. -/
theorem isWallFusion_of_isInvisibleWall (Zd : DefectTheory k D) (h : IsInvisibleWall Zd q y)
    (hx : LeadsBetween x r q) : IsWallFusion Zd r x y x q (1 : k) q ∧ ∀ n,
      Zd.map (slabBetweenCobordism hx h.1 hx false n) =
        Zd.map (slabBetweenCobordism hx h.1 hx true n) := by
  have h1 : IsWallFusion Zd r x y x q (1 : k) q :=
    ⟨⟨⟨hx, h.1, hx⟩, one_ne_zero⟩, fun S T M M' χ hs hw => by
      rw [one_zpow, one_smul]
      exact (h.2 S T M M' (isWallDeletion_of_isSlabReplacement hs) hw).symm⟩
  exact ⟨h1, fun n => by simpa using map_slab_of_isWallFusion k Zd h1 n⟩

/-- **Associativity**: three parallel walls `x`, `y` and `z` that one wall can replace have, up to
the factors, one value whether `x` and `y` or `y` and `z` are fused first. -/
theorem map_eq_of_isWallFusion_assoc (Zd : DefectTheory k D) {u v w w' : D.Label 2}
    {s : D.Label 3} {c₁ c₂ c₃ c₄ : k} (h₁ : IsWallFusion Zd r x y u q c₁ s)
    (h₂ : IsWallFusion Zd r u z w s c₂ r') (h₃ : IsWallFusion Zd q y z v s c₃ r')
    (h₄ : IsWallFusion Zd r x v w' q c₄ r') {S T : DefectSurface D}
    {M M₁ M₂ N N' : DefectCobordism S T} {χ : ℤ}
    (e₁ : IsSlabReplacement M.shape M₁.shape x y u r q χ s)
    (e₂ : IsSlabReplacement M₁.shape N.shape u z w r s χ r')
    (e₃ : IsSlabReplacement M.shape M₂.shape y z v q s χ r')
    (e₄ : IsSlabReplacement M₂.shape N'.shape x v w' r q χ r') (w₁ : M.weight = M₁.weight)
    (w₂ : M₁.weight = N.weight) (w₃ : M.weight = M₂.weight) (w₄ : M₂.weight = N'.weight) :
    (c₃ * c₄) ^ χ • Zd.map N = (c₁ * c₂) ^ χ • Zd.map N' := by
  rw [h₂.2 S T M₁ N χ e₂ w₂, h₁.2 S T M M₁ χ e₁ w₁, h₄.2 S T M₂ N' χ e₄ w₄,
    h₃.2 S T M M₂ χ e₃ w₃, smul_smul, smul_smul, smul_smul, smul_smul, mul_zpow, mul_zpow]
  congr 1
  ring

/-- The wall `x` occurs in the sphere with the walls `x` and `y`. -/
theorem occurs_slabBetween (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') : Occurs x (slabBetween hx hy hz true).complex :=
  ⟨{0}, label_slabBetween hx hy hz ((threeShade_mem {0} (by decide)).1.1 (by decide))⟩

/-- It does not occur in the sphere with the wall `z`, when `z` is another label. -/
theorem not_occurs_slabBetween (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') (hne : z ≠ x) : ¬ Occurs x (slabBetween hx hy hz false).complex := by
  rintro ⟨s, hs⟩
  replace hs := (label_slabBetween_merged hx hy hz).symm.trans hs
  split_ifs at hs with h0 h1
  · exact hne (by simpa using hs)
  · simp at hs
  · rcases Finset.mem_union.1 (mem_walls_of_label_slabBetween hx hy hz hs) with h | h
    exacts [h0 h, h1 (Finset.mem_union_right _ h)]

/-- The theory that vanishes on the walls `x` fuses walls `x` and `y` of a region into a wall `x`
with every nonzero factor, as parallel spheres `x` and `y` are worth zero; so the factor need not be
one, nor the maps identities. -/
theorem isWallFusion_avoidingTheory (hx : LeadsBetween x r r) (hy : LeadsBetween y r r) :
    (∀ n, (avoidingTheory (k := k) x).map (slabBetweenCobordism hx hy hx true n) = 0) ∧
      ∀ c : k, c ≠ 0 → IsWallFusion (avoidingTheory (k := k) x) r x y x r c := by
  refine ⟨fun n => avoidingMap_of (occurs_slabBetween hx hy hx), fun c hc =>
    ⟨⟨⟨hx, hy, hx⟩, hc⟩, fun S T M M' χ h _ => ?_⟩⟩
  have hM' : Occurs x M'.shape.complex := (labels_of_isSlabReplacement h).2
  obtain ⟨P, P', F₀, -, -, -, e, -, hF₀, -⟩ := h
  obtain ⟨s, hs⟩ := hF₀.1
  have hM : Occurs x M.shape.complex :=
    occurs_of_isoRelEnds_symm P.hasEnds e ⟨s, hF₀.2.1 s hs⟩
  change avoidingMap (x := x) (k := k) M' = c ^ χ • avoidingMap (x := x) M
  rw [avoidingMap_of hM', avoidingMap_of hM]
  exact (smul_zero (c ^ χ)).symm

/-- That theory fuses no walls `x` and `y` with these sides into walls `z` of another label,
whatever the factor: the parallel spheres are worth zero, and the sphere `z` is not. -/
theorem not_isWallFusion_avoidingTheory (hx : LeadsBetween x r q) (hy : LeadsBetween y q r')
    (hz : LeadsBetween z r r') (hne : z ≠ x) (c : k) :
    ¬ IsWallFusion (avoidingTheory (k := k) x) r x y z q c r' := fun h => by
  have hS : ¬ Occurs x (emptyDefectSurface D).shape.complex := fun ⟨s, hs⟩ => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hs
  have h1 := map_slab_of_isWallFusion k _ h 0
  have h2 : (avoidingTheory (k := k) x).map (slabBetweenCobordism hx hy hz true 0) = 0 :=
    avoidingMap_of (occurs_slabBetween hx hy hz)
  rw [h2, smul_zero] at h1
  change avoidingMap (x := x) (k := k) (slabBetweenCobordism hx hy hz false 0) = 0 at h1
  rw [avoidingMap_of_not (not_occurs_slabBetween hx hy hz hne)] at h1
  have h3 : (avoidingLine (k := k) hS).inv ≫ ((avoidingLine (k := k) hS).hom ≫
      (avoidingLine (k := k) hS).inv) ≫ (avoidingLine (k := k) hS).hom = 0 := by
    rw [h1, Limits.zero_comp, Limits.comp_zero]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h3
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h3)

section Weights

open FurtherNotions.RTDefect

variable {wt : (Σ i, D.Label i) → kˣ}

/-- The theory that gives each wall `x` the power of a number `w(x)` by its Euler characteristic: a
sphere `z` in the 3-sphere is worth `w(z)²`, parallel spheres `x` and `y` are worth `w(x)² w(y)²`,
and the quotient `w(z) / (w(x) w(y))` is the factor of a fusion. -/
theorem map_slab_eulerTheory (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) (hx : LeadsBetween x r q)
    (hy : LeadsBetween y q r') (hz : LeadsBetween z r r') (n : ℤ) :
    (eulerTheory wt).map (slabBetweenCobordism hx hy hz false n) =
        (wt ⟨2, z⟩ ^ 2 : k) • 𝟙 (𝟙_ (ModuleCat.{v} k)) ∧
      (eulerTheory wt).map (slabBetweenCobordism hx hy hz true n) =
        (wt ⟨2, x⟩ ^ 2 * wt ⟨2, y⟩ ^ 2 : k) • 𝟙 (𝟙_ (ModuleCat.{v} k)) ∧
      IsWallFusion (eulerTheory wt) r x y z q (wt ⟨2, z⟩ / (wt ⟨2, x⟩ * wt ⟨2, y⟩) : k) r' := by
  have h1 := congrArg Units.val (eulerValue_oneSphere hwt hx hy hz n)
  have h2 := congrArg Units.val (eulerValue_twoSpheres hwt hx hy hz n)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h1 h2
  exact ⟨congrArg (fun a : k => a • 𝟙 (𝟙_ (ModuleCat.{v} k))) h1,
    congrArg (fun a : k => a • 𝟙 (𝟙_ (ModuleCat.{v} k))) h2,
    by simpa using isWallFusion_eulerTheory hwt hx hy hz⟩

/-- In that theory walls `x` and `y` fuse into `z` with the factor `w(z) / (w(x) w(y))`, and every
other factor has the same square. -/
theorem isWallFusion_eulerTheory_sq (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1) (hx : LeadsBetween x r q)
    (hy : LeadsBetween y q r') (hz : LeadsBetween z r r') :
    IsWallFusion (eulerTheory wt) r x y z q (wt ⟨2, z⟩ / (wt ⟨2, x⟩ * wt ⟨2, y⟩) : k) r' ∧
      ∀ c : k, IsWallFusion (eulerTheory wt) r x y z q c r' →
        c ^ 2 = (wt ⟨2, z⟩ / (wt ⟨2, x⟩ * wt ⟨2, y⟩) : k) ^ 2 := by
  have h := (map_slab_eulerTheory k hwt hx hy hz 0).2.2
  refine ⟨h, fun c hc => sq_eq_sq_of_isWallFusion k _ hc h fun h0 => ?_⟩
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h0
  exact (eulerValue wt (slabBetweenCobordism hx hy hz true 0)).ne_zero ((mul_one _).symm.trans h1)

/-- In that theory a wall of weight one is invisible, and a wall is not when its weight has another
square than one. -/
theorem isInvisibleWall_eulerTheory_sq (hwt : ∀ q : D.Label 3, wt ⟨3, q⟩ = 1)
    (hx : LeadsBetween x r r) : (wt ⟨2, x⟩ = 1 → IsInvisibleWall (eulerTheory wt) r x) ∧
      (wt ⟨2, x⟩ ^ 2 ≠ 1 → ¬ IsInvisibleWall (eulerTheory wt) r x) := by
  refine ⟨isInvisibleWall_eulerTheory hwt hx, fun h1 h => h1 (Units.ext ?_)⟩
  have h2 := (isWallFusion_eulerTheory_sq k hwt hx hx hx).2 1
    (isWallFusion_of_isInvisibleWall k _ h hx).1
  have h3 : (wt ⟨2, x⟩ : k) ≠ 0 := Units.ne_zero _
  field_simp at h2
  simpa using h2

end Weights

end Invisible

section Bulk

variable {C : Type w}

/-- Without strata the plain surface of a disjoint union is that of the plain surfaces. -/
theorem plain_of_isSum {S T U : DefectSurface D} (h : DefectSurface.IsSum S T U) :
    U.plain C = (S.plain C).sum (T.plain C) := by
  obtain ⟨_, _, _, rfl, -⟩ := h
  simp only [DefectSurface.plain, DecoratedSurface.sum]
  congr 1
  exact Set.ext fun p => ⟨fun h => h.elim,
    fun h => h.elim (fun ⟨_, h, _⟩ => h.elim) fun ⟨_, h, _⟩ => h.elim⟩

/-- The sphere in one region has no other label. -/
theorem label_plainCobordism (n : ℤ) (s : Finset ℕ) {y : Σ i, D.Label i}
    (h : (plainCobordism x r n).shape.complex.label s = some y) : y = ⟨3, r⟩ := by
  obtain ⟨⟨i, z⟩, hz, rfl⟩ := Option.map_eq_some_iff.1 h
  have hz' : shadeOf false s = some ⟨i, z⟩ := hz
  simp only [shadeOf, Bool.false_eq_true, false_and, if_false] at hz'
  split_ifs at hz'
  rw [← Option.some.inj hz']
  simp [regionShade, shadeMap]

variable (k : Type v) [Field k] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The lines over the decorated surfaces. -/
abbrev lineObj (C : Type w) (_ : DecoratedSurface C) : ModuleCat.{v} k := 𝟙_ (ModuleCat.{v} k)

/-- The identity of the line for every cobordism. -/
abbrev lineMap {S T : DecoratedSurface C} (_ : DecoratedCobordism S T) :
    lineObj k C S ⟶ lineObj k C T :=
  𝟙 _

/-- The zero map for every cobordism. -/
abbrev zeroMap {S T : DecoratedSurface C} (_ : DecoratedCobordism S T) :
    lineObj k C S ⟶ lineObj k C T :=
  0

/-- The agreements of the defect theory `Zd` in the regions `r`, by the laws of
`BulkIdentification`, with any spaces and maps of decorated surfaces. -/
abbrev _root_.DefectTQFT.RTDefect.BulkIdentification.Comparison {k : Type v} [Field k]
    (Zd : DefectTheory k D) (obj : DecoratedSurface C → ModuleCat.{v} k)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    (μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T))
    (u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty) (r : D.Label 3) :=
  {app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C)) //
    IsBulkComparison Zd obj map μ u r app}

/-- The agreements of `Zd` in the regions `r` with the lines and the maps `map` between them. -/
abbrev LineComparison {k : Type v} [Field k] (Zd : DefectTheory k D)
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (lineObj k C S ⟶ lineObj k C T))
    (r : D.Label 3) :=
  BulkIdentification.Comparison Zd (lineObj k C) map (fun _ _ => λ_ (𝟙_ (ModuleCat.{v} k)))
    (Iso.refl _) r

variable (C r) in
/-- The trivial theory agrees on each region with the lines and their identities. -/
def unitComparison : LineComparison (C := C) (unitTheory k D) (lineMap k) r :=
  ⟨fun _ _ => Iso.refl _, fun _ _ _ _ => ⟨⟨CobordismGraph.void rfl rfl _,
      CobordismGraph.figure_void rfl rfl _⟩, fun _ _ => rfl⟩,
    fun _ _ _ _ _ => by simp [unitTheory], fun _ _ _ => by simp [unitTheory]⟩

/-- Agreement depends on the data on decorated surfaces only up to isomorphism, and only on surfaces
without marked points and bordisms without graphs. -/
theorem isBulkComparison_trans {obj obj' : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {μ' : ∀ S T : DecoratedSurface C, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    {u' : 𝟙_ (ModuleCat.{v} k) ≅ obj' DecoratedSurface.empty}
    (e : ∀ S : DecoratedSurface C, S.marks = ∅ → (obj S ≅ obj' S))
    (hmap : ∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
      (M : DecoratedCobordism S T), M.graph.figure = (∅, ∅) →
        (e S hS).hom ≫ map' M = map M ≫ (e T hT).hom)
    (hμ : ∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
      (hST : (S.sum T).marks = ∅),
        ((e S hS).hom ⊗ₘ (e T hT).hom) ≫ (μ' S T).hom = (μ S T).hom ≫ (e (S.sum T) hST).hom)
    (hu : u ≪≫ e DecoratedSurface.empty rfl = u') {Zd : DefectTheory k D}
    {app : ∀ S : DefectSurface D, S.IsBulk r → (Zd.obj S ≅ obj (S.plain C))}
    (h : IsBulkComparison Zd obj map μ u r app) :
    IsBulkComparison Zd obj' map' μ' u' r fun S hS => app S hS ≪≫ e (S.plain C) rfl := by
  have hsum : ∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hST : S = T),
      (e S hS).hom ≫ eqToHom (congrArg obj' hST) =
        eqToHom (congrArg obj hST) ≫ (e T (hST ▸ hS)).hom := by
    rintro S _ hS rfl
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨fun {S T} hS hT M hM => ⟨(h.1 hS hT M hM).1, fun G hG => ?_⟩,
    fun {S T U} hs hS hT hU e' => ?_, fun {U} hs hU e' => ?_⟩
  · have h1 := (h.1 hS hT M hM).2 G hG
    have h2 := hmap (S := S.plain C) (T := T.plain C) rfl rfl ⟨M.toBordismB, G, M.weight⟩ hG
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, h2, reassoc_of% h1]
  · have h1 := h.2.1 hs hS hT hU e'
    have h2 := hμ (S := S.plain C) (T := T.plain C) rfl rfl (e' ▸ rfl)
    rw [Iso.trans_hom, Category.assoc, hsum rfl e', reassoc_of% h1, Iso.trans_hom, Iso.trans_hom,
      ← tensorHom_comp_tensorHom, Category.assoc, h2]
  · have h1 := h.2.2 hs hU e'
    rw [Iso.trans_hom, Category.assoc, hsum rfl e', reassoc_of% h1, ← hu]
    rfl

/-- A value: on the empty surface an agreement is the unit of the compared theory. -/
theorem app_empty_of_bulkIdentification (u : 𝟙_ (ModuleCat.{v} k) ≅ 𝟙_ (ModuleCat.{v} k))
    (η : BulkIdentification.Comparison (C := C) (unitTheory k D) (lineObj k C) (lineMap k)
      (fun _ _ => λ_ (𝟙_ (ModuleCat.{v} k))) u r)
    (hE : (emptyDefectSurface D).IsBulk r) : (η.val _ hE).hom = u.hom := by
  have he : (emptyDefectSurface D).plain C = DecoratedSurface.empty := rfl
  simpa [unitTheory] using η.property.2.2 (U := emptyDefectSurface D) rfl hE he

/-- A value: on two copies of the empty surface an agreement is the comparison of their products. -/
theorem app_sum_empty_of_bulkIdentification (m : 𝟙_ (ModuleCat.{v} k) ≅ 𝟙_ (ModuleCat.{v} k))
    (η : BulkIdentification.Comparison (C := C) (unitTheory k D) (lineObj k C) (lineMap k)
      (fun _ _ => λ_ (𝟙_ (ModuleCat.{v} k)) ≪≫ m) (Iso.refl _) r) {U : DefectSurface D}
    (h : DefectSurface.IsSum (emptyDefectSurface D) (emptyDefectSurface D) U)
    (hE : (emptyDefectSurface D).IsBulk r) (hU : U.IsBulk r) : (η.val U hU).hom = m.hom := by
  have h0 : (η.val _ hE).hom = 𝟙 _ := by
    simpa [unitTheory] using η.property.2.2 (U := emptyDefectSurface D) rfl hE rfl
  have h1 := η.property.2.1 h hE hE hU (plain_of_isSum h)
  rw [h0] at h1
  simpa [unitTheory] using h1

variable (C D) in
/-- An agreement of the trivial theory with the maps `map` that multiply those of the cylinders on
the empty surface by `c` has `c = 1`. -/
theorem eq_one_of_lineComparison {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T →
      (lineObj k C S ⟶ lineObj k C T)} (η : LineComparison (unitTheory k D) map r) (n : ℤ) {c : k}
    (h : ∀ G, map (withGraph (emptyCylinder (D := D) n) G) = c • 𝟙 _) : c = 1 := by
  have hb : (emptyDefectSurface D).IsBulk r := fun s y hy => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hy
  have h1 := (η.property.1 hb hb (emptyCylinder (D := D) n) fun s y hy => by
    simp [emptyCylinder, emptyDefectCobordism, emptyDefectBordism,
      StratifiedComplex.empty] at hy).2
    (CobordismGraph.void rfl rfl _) (CobordismGraph.figure_void rfl rfl _)
  have h2 : 𝟙 _ ≫ (η.val _ hb).hom = (η.val _ hb).hom ≫ (c • 𝟙 _) := h1.trans (by rw [← h])
  have h3 : (𝟙 (𝟙_ (ModuleCat.{v} k)) : _) = c • 𝟙 _ := by
    simpa using congrArg ((η.val _ hb).inv ≫ ·) h2
  simpa using (congrArg
    (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h3).symm

/-- It does not agree with the lines and zero maps. -/
theorem isEmpty_bulkIdentification_zeroMap :
    IsEmpty (LineComparison (C := C) (unitTheory k D) (zeroMap k) r) :=
  ⟨fun η => zero_ne_one (eq_one_of_lineComparison D C k η 0 fun _ => (zero_smul k _).symm)⟩

/-- The bordisms are compared with their weights: the trivial theory does not agree with the
powers of two of the weights. -/
theorem isEmpty_bulkIdentification_weightMap :
    IsEmpty (LineComparison (C := C) (unitTheory k D)
      (fun {S T} (M : DecoratedCobordism S T) => (2 : k) ^ M.weight • 𝟙 _) r) :=
  ⟨fun η => one_ne_zero (α := k) (by
    have h := eq_one_of_lineComparison D C k η 1 (c := 2) fun G => by
      simp [emptyCylinder, emptyDefectCobordism]
    linear_combination h)⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A surface in one region has no wall. -/
theorem not_occurs_of_isBulk {S : DefectSurface D} (h : S.IsBulk r) :
    ¬ Occurs x S.shape.complex := fun ⟨s, hs⟩ => by simpa using congrArg Sigma.fst (h s _ hs)

/-- The theory that vanishes on a wall agrees with the lines and their identities in each region. -/
theorem nonempty_bulkIdentification_avoidingTheory :
    Nonempty (LineComparison (C := C) (avoidingTheory (k := k) x) (lineMap k) r) := by
  refine ⟨fun _ hS => avoidingLine (not_occurs_of_isBulk hS), fun hS hT M hM => ?_,
    fun h hS hT hU e => ?_, fun h hU e => by simp [avoidingTheory]⟩
  · refine ⟨⟨CobordismGraph.void rfl rfl _, CobordismGraph.figure_void rfl rfl _⟩, fun _ _ => ?_⟩
    have hM' : ¬ Occurs x M.shape.complex := fun ⟨s, hs⟩ =>
      by simpa using congrArg Sigma.fst (hM s _ hs)
    change avoidingMap (x := x) (k := k) M ≫ (avoidingLine (not_occurs_of_isBulk hT)).hom =
      (avoidingLine (not_occurs_of_isBulk hS)).hom ≫ 𝟙 _
    rw [avoidingMap_of_not hM']
    simp
  · change (avoidingμ (x := x) (k := k) h).hom ≫ (avoidingLine (not_occurs_of_isBulk hU)).hom ≫
      eqToHom rfl = ((avoidingLine (not_occurs_of_isBulk hS)).hom ⊗ₘ
        (avoidingLine (not_occurs_of_isBulk hT)).hom) ≫ (λ_ _).hom
    rw [avoidingμ_of_not h (not_occurs_of_isBulk hS) (not_occurs_of_isBulk hT)]
    simp

omit [Field k] in
/-- The wall of the round sphere is parametrised, as the equator. -/
theorem exists_isWallParametrisation
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    ∃ Φ, IsWallParametrisation (wallCobordism hx 0) (BordismB.ClosedOrientedManifold.sphere 2) Φ :=
  ⟨equatorThickening, isWallParametrisation_equatorThickening hx 0⟩

omit [Field k] in
/-- The sphere in one region has no wall to parametrise. -/
theorem not_isWallParametrisation_plain
    (Φ : (BordismB.ClosedOrientedManifold.sphere 2).carrier × ℝ →
      (plainCobordism x r 0).toBordismB.carrier) :
    ¬ IsWallParametrisation (plainCobordism x r 0)
      (BordismB.ClosedOrientedManifold.sphere 2) Φ := by
  rintro ⟨-, T₀, w, -, -, hf, -⟩
  obtain ⟨y, hy⟩ := T₀.toHomeomorph.symm
    (Classical.arbitrary (BordismB.ClosedOrientedManifold.sphere 2).carrier)
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 hy
  obtain ⟨-, z, hz⟩ := (hf s).1 hs
  exact label_plainBordism_ne z _ hz

/-- The law of graphs of `IsEvaluatedByGraphs` for the walls `x`, read along an agreement with any
spaces and maps of decorated surfaces. -/
abbrev _root_.DefectTQFT.RTDefect.IsEvaluatedByGraphs.Along {k : Type v} [Field k]
    {Zd : DefectTheory k D} {obj : DecoratedSurface C → ModuleCat.{v} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
    (η : BulkIdentification.Comparison Zd obj map μ u r) (A : C) [FrobeniusObj A] (x : D.Label 2) :
    Prop :=
  EvaluatesWallsByGraphs Zd obj map r η.val A x

/-- A theory that vanishes on the wall is evaluated by no graphs in the theory of the identities:
the round sphere has such a wall on its equator, with a triangulation. -/
theorem exists_not_isEvaluatedByGraphs (A : C) [FrobeniusObj A] (hx : LeadsBetween x r r) :
    ∃ η : LineComparison (C := C) (avoidingTheory (k := k) x) (lineMap k) r,
      ¬ IsEvaluatedByGraphs.Along η A x := by
  obtain ⟨η⟩ := nonempty_bulkIdentification_avoidingTheory (C := C) (x := x) (r := r) k
  refine ⟨η, fun h => ?_⟩
  obtain ⟨hM, G, hG, -⟩ := exists_isGraphOfWall A hx 0
  have hb := (isBulk_of_hasOneWall hM).1
  have h1 := map_eq_of_evaluatesWallsByGraphs h hM hG hb hb
  have hz : (avoidingTheory (k := k) x).map (wallCobordism hx 0) = 0 :=
    avoidingMap_of ⟨{0}, (label_wallBordism_eq_iff hx).2 ⟨by decide, rfl⟩⟩
  have h2 : (η.val _ hb).hom = 0 :=
    ((Limits.zero_comp.symm.trans (by rw [← hz])).trans (h1.trans (Category.comp_id _))).symm
  have h3 : (𝟙 (𝟙_ (ModuleCat.{v} k)) : _) = 0 :=
    (η.val _ hb).inv_hom_id.symm.trans (by rw [h2]; exact Limits.comp_zero)
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h3)

open Classical in
/-- The identity for the bordisms without a graph and zero for those with one. -/
abbrev graphlessMap {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    lineObj k C S ⟶ lineObj k C T :=
  if M.graph.figure = (∅, ∅) then 𝟙 _ else 0

/-- The trivial theory agrees in one region also with the maps that kill all graphs, but it is
evaluated by graphs of no algebra in them, for the graph on the spherical wall is a genuine one. -/
theorem exists_graphlessMap_not_isEvaluatedByGraphs (A : C) [FrobeniusObj A]
    (hx : LeadsBetween x r r) :
    ∃ η : LineComparison (C := C) (unitTheory k D) (graphlessMap k) r,
      ¬ IsEvaluatedByGraphs.Along η A x := by
  refine ⟨⟨(unitComparison r C k).val, fun _ _ _ _ => ⟨⟨CobordismGraph.void rfl rfl _,
    CobordismGraph.figure_void rfl rfl _⟩, fun G hG => by
      simp [unitComparison, unitTheory, graphlessMap, hG]⟩,
    (unitComparison r C k).property.2⟩, fun h => ?_⟩
  obtain ⟨hM, G, hG, hne⟩ := exists_isGraphOfWall A hx 0
  obtain ⟨hS, hT⟩ := isBulk_of_hasOneWall hM
  have h1 := map_eq_of_evaluatesWallsByGraphs h hM hG hS hT
  have hG' : G.figure ≠ (∅, ∅) := fun e => by simp [e] at hne
  have h2 : (𝟙 (𝟙_ (ModuleCat.{v} k)) : _) = 0 := by
    simpa [unitComparison, unitTheory, graphlessMap, hG'] using h1
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h2)

end Bulk

section Values

variable {k : Type v} [Field k] {C : Type w} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- The trivial defect theory agrees only with a theory that gives the sphere of every weight the
number one. -/
theorem value_sphere_of_bulkIdentification (Z : RTTheory k θ d)
    (e : BulkIdentification (unitTheory k D) Z r) (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hd : d ^ 2 = premodularDim k θ)
    (x : D.Label 2) (n : ℤ) : (d / gaussSum k θ (-1)) ^ n * d⁻¹ = 1 := by
  have hb : (emptyDefectSurface D).IsBulk r := fun s y hy => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hy
  have h := (e.property.1 hb hb (plainCobordism x r n) fun s y => label_plainCobordism n s).2
    (DecoratedCobordismTest.void rfl rfl _) (DecoratedCobordismTest.figure_void rfl rfl _)
  have h' : Z.map (ReshetikhinTuraev.GraphTQFTTest.voidSphere C n) = 𝟙 _ := by
    refine (cancel_epi (e.val _ hb).hom).1 ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact h.symm.trans (Category.id_comp _)
  have h2 := RTTheoryTest.map_eq_value Z (ReshetikhinTuraev.GraphTQFTTest.voidSphere C n)
  rw [h', RTTheoryTest.value_voidSphere Z hθ hS hd n, Category.id_comp, Iso.hom_inv_id] at h2
  have h3 := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h2
  simpa using h3.symm

/-- So it agrees with no Reshetikhin–Turaev theory whose root `d` of the dimension is not one, as
for every modular category with more than one simple object and positive dimensions. -/
theorem isEmpty_bulkIdentification_of_ne_one (Z : RTTheory k θ d) (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hd : d ^ 2 = premodularDim k θ)
    (x : D.Label 2) (h1 : d ≠ 1) : IsEmpty (BulkIdentification (unitTheory k D) Z r) :=
  ⟨fun e => h1 (inv_eq_one.1 (by
    simpa using value_sphere_of_bulkIdentification Z e hθ hS hd x 0))⟩

variable {Zd : DefectTheory k D} {Z : RTTheory k θ d}

/-- In the theory of the region, through the agreement `η`, the bordism `M` has the value of the
graph `G`. -/
def HasGraphValue (η : BulkIdentification Zd Z r) {S T : DefectSurface D} (M : DefectCobordism S T)
    (G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB) : Prop :=
  ∃ (hS : S.IsBulk r) (hT : T.IsBulk r),
    Zd.map M ≫ (η.val T hT).hom = (η.val S hS).hom ≫ Z.map (withGraph M G)

/-- A bordism with one evaluated wall has the value of each graph of the wall. -/
theorem hasGraphValue_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] {x : {x : D.Label 2 // LeadsBetween x r r}} (h : IsEvaluatedByGraphs η A x)
    {S T : DefectSurface D} (M : DefectCobordism S T) (hM : HasOneWall M x r)
    {G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB}
    (hG : IsGraphOfWall A M G) : HasGraphValue η M G :=
  ⟨(isBulk_of_hasOneWall hM).1, (isBulk_of_hasOneWall hM).2,
    map_eq_of_evaluatesWallsByGraphs h.2 hM hG _ _⟩

/-- The algebra whose graphs evaluate a wall is Δ-separable, and symmetric for the twist. -/
theorem isSymmetricAlgebra_of_isEvaluatedByGraphs (hθ : IsRibbon θ)
    (η : BulkIdentification Zd Z r) (A : C) [FrobeniusObj A]
    {x : {x : D.Label 2 // LeadsBetween x r r}} (h : IsEvaluatedByGraphs η A x) :
    ComonObj.comul ≫ MonObj.mul = 𝟙 A ∧ IsSymmetricAlgebra A θ ComonObj.counit :=
  let ⟨_, hA⟩ := h.1
  (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff hθ A).1 hA

/-- **Non-example.** The matrices with the trace, an algebra which is not Δ-separable, evaluate no
wall in any theory. -/
theorem not_isEvaluatedByGraphs_matrices {d : ℚ} {Zd : DefectTheory ℚ D}
    {Z : RTTheory ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) d} (η : BulkIdentification Zd Z r)
    (x : {x : D.Label 2 // LeadsBetween x r r}) :
    ¬ @IsEvaluatedByGraphs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ η
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) FGModuleCat.matrixFrobenius x :=
  fun h => SymmetricFrobeniusSanity.matrices_not_isDeltaSeparableSymmetric h.1.2

/-- No label is left out: a wall that stands alone in the region leads from it to itself. -/
theorem leadsBetween_of_hasOneWall {S T : DefectSurface D} {M : DefectCobordism S T}
    (hM : HasOneWall M x r) : LeadsBetween x r r :=
  let ⟨_, hW, hreg⟩ := hM
  leadsBetween_of_isClosedWall hW hreg

/-- A value, for all these labels: the 3-sphere divided by an evaluated sphere is worth a graph of
`A` on that sphere, which is not empty. -/
theorem hasGraphValue_sphere_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (hx : LeadsBetween x r r) (h : IsEvaluatedByGraphs η A ⟨x, hx⟩) (n : ℤ) :
    ∃ G, IsGraphOfWall A (wallCobordism hx n) G ∧ G.figure.2.Nonempty ∧
      HasGraphValue η (wallCobordism hx n) G := by
  obtain ⟨hM, G, hG, hne⟩ := exists_isGraphOfWall A hx n
  exact ⟨G, hG, hne, hasGraphValue_of_isEvaluatedByGraphs η A h _ hM hG⟩

open FurtherTheory.RTDefect (sumCobordism sumSurface) in
/-- Two walls are evaluated at once: the disjoint union of two bordisms with an evaluated wall each
has the value of their graphs, side by side. -/
theorem hasGraphValue_sum_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] {x : {x : D.Label 2 // LeadsBetween x r r}} (h : IsEvaluatedByGraphs η A x)
    {S S' T T' : DefectSurface D} {M : DefectCobordism S T} {N : DefectCobordism S' T'}
    (hM : HasOneWall M x r) (hN : HasOneWall N x r)
    {P : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB}
    {Q : CobordismGraph (S := S'.plain C) (S' := T'.plain C) N.toBordismB}
    (hP : IsGraphOfWall A M P) (hQ : IsGraphOfWall A N Q) :
    ∃ K, K.figure = P.figure.map Sum.inl ⊔ Q.figure.map Sum.inr ∧
      HasGraphValue η (sumCobordism M N) K := by
  obtain ⟨K, ⟨F, Φ, τ, hΦ, hτ, hG⟩, hK⟩ := exists_isGraphOfWall_sum hP hQ
  have hS : (sumSurface S S').IsBulk r := fun s y hs => by
    rcases Checks.WallUnion.label_union_eq_some_iff.1 hs with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
    exacts [(isBulk_of_hasOneWall hM).1 t y ht, (isBulk_of_hasOneWall hN).1 t y ht]
  have hT : (sumSurface T T').IsBulk r := fun s y hs => by
    rcases Checks.WallUnion.label_union_eq_some_iff.1 hs with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
    exacts [(isBulk_of_hasOneWall hM).2 t y ht, (isBulk_of_hasOneWall hN).2 t y ht]
  refine ⟨K, hK, hS, hT, (h.2 _ _ hS hT _ (fun s y hs => ?_) F Φ hΦ τ hτ).2 K hG⟩
  rcases Checks.WallUnion.label_union_eq_some_iff.1 hs with ⟨t, ht, -⟩ | ⟨t, ht, -⟩
  exacts [label_of_hasOneWall hM t y ht, label_of_hasOneWall hN t y ht]

open FurtherTheory.RTDefect (sumCobordism) in
/-- An example with two walls: two 3-spheres, each divided by an evaluated sphere, have the value of
one graph of `A`, with coupons on both spheres. -/
theorem hasGraphValue_twoSpheres_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (hx : LeadsBetween x r r) (h : IsEvaluatedByGraphs η A ⟨x, hx⟩) (n m : ℤ) :
    ∃ K, HasGraphValue η (sumCobordism (wallCobordism hx n) (wallCobordism hx m)) K ∧
      (∃ w ∈ K.figure.2, ∀ q, (w.1 q).isLeft) ∧ ∃ w ∈ K.figure.2, ∀ q, (w.1 q).isRight := by
  obtain ⟨hM, P, hP, w, hw⟩ := exists_isGraphOfWall A hx n
  obtain ⟨hN, Q, hQ, w', hw'⟩ := exists_isGraphOfWall A hx m
  obtain ⟨K, hK, hv⟩ := hasGraphValue_sum_of_isEvaluatedByGraphs η A h hM hN hP hQ
  refine ⟨K, hv, ?_⟩
  rw [hK]
  exact ⟨⟨_, Or.inl ⟨w, hw, rfl⟩, fun _ => rfl⟩, _, Or.inr ⟨w', hw', rfl⟩, fun _ => rfl⟩

/-- The choices do not matter to the value: all graphs of `A` on an evaluated wall, for any two `C¹`
triangulations, drawings and parametrisations, have one map. -/
theorem map_graph_eq_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] {x : {x : D.Label 2 // LeadsBetween x r r}} (h : IsEvaluatedByGraphs η A x)
    {S T : DefectSurface D} (M : DefectCobordism S T) (hM : HasOneWall M x r)
    {G G' : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toBordismB}
    (hG : IsGraphOfWall A M G) (hG' : IsGraphOfWall A M G') :
    Z.map (withGraph M G) = Z.map (withGraph M G') := by
  obtain ⟨hS, hT, e⟩ := hasGraphValue_of_isEvaluatedByGraphs η A h M hM hG
  obtain ⟨_, _, e'⟩ := hasGraphValue_of_isEvaluatedByGraphs η A h M hM hG'
  exact (cancel_epi (η.val S hS).hom).1 (e.symm.trans e')

/-- Two walls evaluated by the graphs of one algebra give the 3-sphere divided by them one
value. -/
theorem map_wall_eq_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (hx : LeadsBetween x r r) (hy : LeadsBetween y r r)
    (h : IsEvaluatedByGraphs η A ⟨x, hx⟩) (h' : IsEvaluatedByGraphs η A ⟨y, hy⟩) :
    Zd.map (wallCobordism hx 0) = Zd.map (wallCobordism hy 0) := by
  have key : ∀ {z : D.Label 2} (hz : LeadsBetween z r r), IsEvaluatedByGraphs η A ⟨z, hz⟩ →
      HasGraphValue η (wallCobordism hz 0) (TetrahedralGraph.cobordismGraph A) :=
    fun {z} hz hg => (hasGraphValue_of_isEvaluatedByGraphs η A hg _ (exists_isGraphOfWall A hz 0).1
      ⟨_, _, _, isWallParametrisation_equatorThickening hz 0, isOfClass_tetrahedralSphere,
        ⟨contMDiff_equatorThickening.1, equatorThickening_injective,
          contMDiff_equatorThickening.2⟩, _, _, isDualGraphDrawing_tetrahedral,
        TetrahedralGraph.figure_cobordismGraph A⟩)
  obtain ⟨hS, hT, e⟩ := key hx h
  obtain ⟨_, _, e'⟩ := key hy h'
  exact (cancel_mono (η.val _ hT).hom).1 (e.trans e'.symm)

/-- Replacement by the bulk: a sphere of an invisible wall in the 3-sphere is worth the 3-sphere of
the region's theory with no graph. -/
theorem map_wallSphere_of_isInvisibleWall {Zd : DefectTheory k D} {Z : RTTheory k θ d}
    (η : BulkIdentification Zd Z r) (h : IsInvisibleWall Zd r x)
    (hb : (emptyDefectSurface D).IsBulk r) (n : ℤ) :
    Zd.map (wallCobordism h.1 n) ≫ (η.val _ hb).hom =
      (η.val _ hb).hom ≫ Z.map (ReshetikhinTuraev.GraphTQFTTest.voidSphere C n) := by
  rw [h.2 _ _ (wallCobordism h.1 n) (plainCobordism x r n) (isWallDeletion_sphere h.1) rfl]
  exact (η.property.1 hb hb (plainCobordism x r n) fun s y => label_plainCobordism n s).2
    (DecoratedCobordismTest.void rfl rfl _) (DecoratedCobordismTest.figure_void rfl rfl _)

/-- A closed bordism that is worth `N` in the theory of the region has its number. -/
theorem value_eq_of_bulkIdentification {Zd : DefectTheory k D} {Z : RTTheory k θ d}
    (η : BulkIdentification Zd Z r) (hb : (emptyDefectSurface D).IsBulk r)
    {M : DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D)}
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (h : Zd.map M ≫ (η.val _ hb).hom = (η.val _ hb).hom ≫ Z.map N) :
    (Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ Zd.map M ≫
        (Zd.ε (U := emptyDefectSurface D) rfl).inv =
      closedValue Z.map Z.unit N • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have h1 : (Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ (η.val _ hb).hom = Z.unit.hom :=
    (congrArg ((Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ ·) (Category.comp_id _).symm).trans
      (η.property.2.2 (U := emptyDefectSurface D) rfl hb rfl)
  have h2 : (Zd.ε (U := emptyDefectSurface D) rfl).inv = (η.val _ hb).hom ≫ Z.unit.inv := by
    refine (cancel_epi (Zd.ε (U := emptyDefectSurface D) rfl).hom).1 ((Iso.hom_inv_id _).trans ?_)
    exact (Z.unit.hom_inv_id.symm.trans (congrArg (· ≫ Z.unit.inv) h1.symm)).trans
      (Category.assoc _ _ _)
  have e := congrArg (fun f => (Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ f ≫ Z.unit.inv) h
  simp only [Category.assoc] at e
  rw [h2]
  exact (e.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Z.map N ≫ Z.unit.inv) h1))).trans (RTTheoryTest.map_eq_value Z N)

/-- **A value**: the defect theory gives the 3-sphere with that wall the number `(d/Δ)^n d⁻¹`, that
of the 3-sphere in the theory of the region. -/
theorem value_wallSphere_of_isInvisibleWall {Zd : DefectTheory k D} {Z : RTTheory k θ d}
    (η : BulkIdentification Zd Z r) (h : IsInvisibleWall Zd r x) (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hd : d ^ 2 = premodularDim k θ) (n : ℤ) :
    (Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ Zd.map (wallCobordism h.1 n) ≫
        (Zd.ε (U := emptyDefectSurface D) rfl).inv =
      ((d / gaussSum k θ (-1)) ^ n * d⁻¹) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  have hb : (emptyDefectSurface D).IsBulk r := fun s y hy => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hy
  rw [← RTTheoryTest.value_voidSphere Z hθ hS hd n]
  exact value_eq_of_bulkIdentification η hb _ (map_wallSphere_of_isInvisibleWall η h hb n)

/-- **The source's value**, `Z(S³_def) = dim A · Z(S³)`: the 3-sphere divided by a sphere that the
graphs of `A` evaluate has the dimension of `A` times the number `(d/Δ)^n d⁻¹` of the 3-sphere. -/
theorem value_wallSphere_of_isEvaluatedByGraphs (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (hx : LeadsBetween x r r) (h : IsEvaluatedByGraphs η A ⟨x, hx⟩) (n : ℤ) :
    (Zd.ε (U := emptyDefectSurface D) rfl).hom ≫ Zd.map (wallCobordism hx n) ≫
        (Zd.ε (U := emptyDefectSurface D) rfl).inv =
      (ribbonScalarDim k θ A * ((d / gaussSum k θ (-1)) ^ n * d⁻¹)) •
        𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨hb, _, e⟩ := hasGraphValue_of_isEvaluatedByGraphs η A h _ (exists_isGraphOfWall A hx n).1
    (G := TetrahedralGraph.cobordismGraph A)
      ⟨_, _, _, isWallParametrisation_equatorThickening hx n, isOfClass_tetrahedralSphere,
        ⟨contMDiff_equatorThickening.1, equatorThickening_injective,
          contMDiff_equatorThickening.2⟩, _, _, isDualGraphDrawing_tetrahedral,
        TetrahedralGraph.figure_cobordismGraph A⟩
  exact (value_eq_of_bulkIdentification η hb _ e).trans
    (congrArg (· • 𝟙 (𝟙_ (ModuleCat.{v} k)))
      (TetrahedralGraph.closedValue_cobordismGraph A Z h.1 n))

/-- So an invisible wall is evaluated by the graphs of no algebra whose dimension is not one. -/
theorem ribbonScalarDim_eq_one_of_isInvisibleWall (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (h : IsInvisibleWall Zd r x) (he : IsEvaluatedByGraphs η A ⟨x, h.1⟩)
    (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hd : d ^ 2 = premodularDim k θ) (hd0 : d ≠ 0) : ribbonScalarDim k θ A = 1 := by
  have e := (value_wallSphere_of_isEvaluatedByGraphs η A h.1 he 0).symm.trans
    (value_wallSphere_of_isInvisibleWall η h hθ hS hd 0)
  have e' := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) e
  have e'' : ribbonScalarDim k θ A * d⁻¹ = d⁻¹ := by simpa using e'
  exact mul_right_cancel₀ (inv_ne_zero hd0) (e''.trans (one_mul _).symm)

/-- When an invisible wall is evaluated by the graphs of `A`, as `T_C` is by those of the unit, the
graphs of `A` on the sphere, which are not empty, have the value of the 3-sphere with no graph. -/
theorem closedValue_graph_of_isInvisibleWall (η : BulkIdentification Zd Z r) (A : C)
    [FrobeniusObj A] (h : IsInvisibleWall Zd r x) (he : IsEvaluatedByGraphs η A ⟨x, h.1⟩)
    (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hd : d ^ 2 = premodularDim k θ) (n : ℤ) :
    ∃ G, IsGraphOfWall A (wallCobordism h.1 n) G ∧ G.figure.2.Nonempty ∧
      closedValue Z.map Z.unit (withGraph (wallCobordism h.1 n) G) =
        (d / gaussSum k θ (-1)) ^ n * d⁻¹ := by
  obtain ⟨G, hG, hne, hb, _, h1⟩ := hasGraphValue_sphere_of_isEvaluatedByGraphs η A h.1 he n
  refine ⟨G, hG, hne, ?_⟩
  have h2 := (cancel_epi (η.val _ hb).hom).1
    (h1.symm.trans (map_wallSphere_of_isInvisibleWall η h hb n))
  rw [← RTTheoryTest.value_voidSphere Z hθ hS hd n]
  exact congrArg (fun f => Z.unit.inv.hom ((Z.unit.hom ≫ f).hom (1 : k))) h2

/-- Where the theory that vanishes on the walls `x` agrees with a Reshetikhin–Turaev theory, no
algebra evaluates both these and other walls `y` of the region by its graphs. -/
theorem not_isEvaluatedByGraphs_of_ne {Z : RTTheory k θ d}
    (η : BulkIdentification (avoidingTheory (k := k) x) Z r) (A : C) [FrobeniusObj A]
    {y : D.Label 2} (hxy : y ≠ x) (hx : LeadsBetween x r r) (hy : LeadsBetween y r r)
    (h : IsEvaluatedByGraphs η A ⟨y, hy⟩) : ¬ IsEvaluatedByGraphs η A ⟨x, hx⟩ := fun h' => by
  have e := map_wall_eq_of_isEvaluatedByGraphs η A hx hy h' h
  have hM : Occurs x (wallCobordism hx 0).shape.complex :=
    ⟨{0}, (label_wallBordism_eq_iff hx).2 ⟨by decide, rfl⟩⟩
  have hM' : ¬ Occurs x (wallCobordism hy 0).shape.complex := fun ⟨s, hs⟩ => by
    by_cases hw : s ∈ wallSimplices
    · exact hxy (by simpa using
        ((label_wallBordism_eq_iff hy).2 ⟨hw, rfl⟩).symm.trans hs)
    · simpa using (label_wallBordism_of_notMem hy hw
        (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hs⟩))).symm.trans hs
  have he : ¬ Occurs x (emptyDefectSurface D).shape.complex := fun ⟨s, hs⟩ => by
    simp [emptyDefectSurface, emptyDefectObj, StratifiedComplex.empty] at hs
  change avoidingMap (x := x) (k := k) _ = avoidingMap _ at e
  rw [avoidingMap_of hM, avoidingMap_of_not hM'] at e
  have h2 : (𝟙 (𝟙_ (ModuleCat.{v} k)) : _) = 0 := by
    rw [← (avoidingLine (k := k) he).inv_hom_id,
      ← Category.id_comp (avoidingLine (k := k) he).hom, ← (avoidingLine (k := k) he).hom_inv_id,
      ← e]
    simp
  exact one_ne_zero
    (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h2)

variable [CharZero k]

/-- For a modular category whose simple objects are all isomorphic to the unit object the
Reshetikhin–Turaev theory is, without marked points and graphs, that of the lines and their
identities: a defect theory agrees in a region with the one exactly if with the other. -/
theorem nonempty_bulkIdentification_iff (Z : RTTheory k θ 1)
    (hC : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (Zd : DefectTheory k D) :
    Nonempty (BulkIdentification Zd Z r) ↔ Nonempty (LineComparison (C := C) Zd (lineMap k) r) := by
  obtain ⟨e, he, hμ, hε⟩ := FurtherTheory.UnitColours.exists_lines Z hC
  constructor
  · rintro ⟨app, h⟩
    refine ⟨⟨_, isBulkComparison_trans k (fun S hS => (e S hS).symm) (fun hS hT M hM => ?_)
      (fun hS hT hST => ?_) ?_ h⟩⟩
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, he hS hT M hM]
      simp
    · rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, Iso.eq_comp_inv, Category.assoc, ← hμ hS hT]
      simp
    · rw [← hε]
      simp
  · rintro ⟨app, h⟩
    refine ⟨⟨_, isBulkComparison_trans k (fun S hS => e S hS) (fun hS hT M hM => ?_)
      (fun hS hT hST => hμ hS hT) ?_ h⟩⟩
    · exact (he hS hT M hM).trans (Category.id_comp _).symm
    · rw [← hε]
      exact Iso.refl_trans _

/-- **An agreement**: the trivial defect theory agrees in every region with the Reshetikhin–Turaev
theory of the category of vector spaces. -/
theorem nonempty_bulkIdentification_vect (Z : RTTheory k (Iso.refl (𝟭 (FGModuleCat.{v} k))) 1)
    (r : D.Label 3) : Nonempty (BulkIdentification (unitTheory k D) Z r) :=
  (nonempty_bulkIdentification_iff Z (fun X _ => fgModuleCat_simple_iso X) _).2
    ⟨unitComparison r _ k⟩

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- **Walls evaluated by graphs**: there is an agreement with this theory for which the graphs of
the unit algebra evaluate every wall of the trivial defect theory. -/
theorem exists_isEvaluatedByGraphs_unitTheory
    (Z : RTTheory k (Iso.refl (𝟭 (FGModuleCat.{v} k))) 1) (r : D.Label 3) :
    ∃ η : BulkIdentification (unitTheory k D) Z r, ∀ (x : D.Label 2) (hx : LeadsBetween x r r),
      IsEvaluatedByGraphs η (𝟙_ (FGModuleCat.{v} k)) ⟨x, hx⟩ :=
  exists_isEvaluatedByGraphs_vect Z r

/-- The theory that vanishes on one of two walls in a region agrees with that theory as well, and
for every algebra one of the two is not evaluated by its graphs. -/
theorem exists_bulkIdentification_not_isEvaluatedByGraphs
    (Z : RTTheory k (Iso.refl (𝟭 (FGModuleCat.{v} k))) 1) :
    ∃ η : BulkIdentification (avoidingTheory (k := k) (twoWallData.wall true)) Z
        (twoWallData.region false),
      ∀ (A : FGModuleCat.{v} k) [FrobeniusObj A],
        ∃ b, ¬ IsEvaluatedByGraphs η A ⟨twoWallData.wall b, twoWallData.adjacency_wall b⟩ := by
  obtain ⟨η⟩ := (nonempty_bulkIdentification_iff Z (fun X _ => fgModuleCat_simple_iso X) _).2
    (nonempty_bulkIdentification_avoidingTheory (x := twoWallData.wall true)
      (r := twoWallData.region false) k)
  refine ⟨η, fun A _ => ?_⟩
  by_contra! h
  refine not_isEvaluatedByGraphs_of_ne η A (fun e => Bool.false_ne_true ?_)
    (twoWallData.adjacency_wall true) (twoWallData.adjacency_wall false) (h false) (h true)
  exact congrArg (fun y : TwoWallLabel 2 => y.1) e

end Values

section DomainWall

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → LinearRibbonCat.{v + 1, v} k}
  (P : ∀ i j, FoldedProduct k (C i).twist (C j).twist)
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => (C (f a)).twist)

/-- For the labels of a single category a surface is in its region exactly if it has no stratum
below the top. -/
theorem isBulk_bulkLabel_iff [Subsingleton ι] (i : ι) (S : DefectSurface (rtDefectData P E)) :
    S.IsBulk (bulkLabel P E i) ↔ ∀ s y, S.shape.complex.label s = some y → y.1 = 3 := by
  refine ⟨fun h s y hy => congrArg Sigma.fst (h s y hy), fun h s y hy => ?_⟩
  obtain ⟨a, z⟩ := y
  obtain rfl : a = 3 := h s _ hy
  exact congrArg (Sigma.mk 3) (Subsingleton.elim (α := ι) z i)

/-- The source's case. For the labels of a single category an agreement gives every bordism without
strata below the top the value of the Reshetikhin–Turaev theory. -/
theorem map_eq_of_bulkIdentification [Subsingleton ι] {i : ι} {d : k}
    {Zd : DefectTheory k (rtDefectData P E)} {Z : RTTheory k (C i).twist d}
    (η : BulkIdentification Zd Z (bulkLabel P E i)) {S T : DefectSurface (rtDefectData P E)}
    (M : DefectCobordism S T) (hM : ∀ s y, M.shape.complex.label s = some y → y.1 = 3) :
    ∃ hS hT G, Zd.map M = (η.val S hS).hom ≫ Z.map (withGraph M G) ≫ (η.val T hT).inv ∧
      G.figure = (∅, ∅) := by
  have hS : S.IsBulk (bulkLabel P E i) := (isBulk_bulkLabel_iff P E i S).2 fun s y hy =>
    hM _ y ((M.shape.label_in s (mem_faces.2 (by rw [hy]; rfl))).trans hy)
  have hT : T.IsBulk (bulkLabel P E i) := (isBulk_bulkLabel_iff P E i T).2 fun s y hy =>
    hM _ y ((M.shape.label_out s (mem_faces.2 (by rw [hy]; rfl))).trans hy)
  obtain ⟨⟨G, hG⟩, h⟩ := η.property.1 hS hT M fun s y hy => by
    obtain ⟨a, z⟩ := y
    obtain rfl : a = 3 := hM s _ hy
    exact congrArg (Sigma.mk 3) (Subsingleton.elim (α := ι) z i)
  refine ⟨hS, hT, G, ?_, hG⟩
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h G hG

/-- The source's case. When the Δ-separable symmetric Frobenius algebras of a region label surfaces
that are evaluated by their graphs, a bordism with one wall `A` in the region has the value of each
graph of `A` on that wall. -/
theorem hasGraphValue_of_isDeltaSeparableSymmetric {i : ι} [PivotalCategoryB (C i).Obj] {d : k}
    {Zd : DefectTheory k (rtDefectData P E)} {Z : RTTheory k (C i).twist d}
    (η : BulkIdentification Zd Z (bulkLabel P E i))
    (label : ∀ (A : (C i).Obj) [FrobeniusObj A], IsDeltaSeparableSymmetric A →
      SurfaceLabel (P i i))
    (h : ∀ (A : (C i).Obj) [FrobeniusObj A] (hA : IsDeltaSeparableSymmetric A),
      IsEvaluatedByGraphs η A ⟨⟨i, i, label A hA⟩, rfl⟩)
    (A : (C i).Obj) [FrobeniusObj A] (hA : IsDeltaSeparableSymmetric A)
    {S T : DefectSurface (rtDefectData P E)} (M : DefectCobordism S T)
    (hM : HasOneWall M ⟨i, i, label A hA⟩ (bulkLabel P E i))
    {G : CobordismGraph (S := S.plain (C i).Obj) (S' := T.plain (C i).Obj) M.toBordismB}
    (hG : IsGraphOfWall A M G) : HasGraphValue η M G :=
  hasGraphValue_of_isEvaluatedByGraphs η A (h A hA) M hM hG

/-- A surface between the theories `i` and `j` has these on its two sides. -/
theorem leadsBetween_wallLabel {i j : ι} (B : SurfaceLabel (P i j)) :
    LeadsBetween (D := rtDefectData P E) ⟨i, j, B⟩ (bulkLabel P E i) (bulkLabel P E j) :=
  rfl

/-- The source's case. Surfaces `B` from `i` to `j`, `B'` from `j` to `l` and `B''` from `i` to `l`
have the sides that the law names: where `B` and `B'` fuse into `B''`, two parallel spheres `B` and
`B'` in the 3-sphere are worth one sphere `B''` up to the square of the factor. -/
theorem map_slab_of_isWallFusion_wallLabel {Zd : DefectTheory k (rtDefectData P E)} {i j l : ι}
    {B : SurfaceLabel (P i j)} {B' : SurfaceLabel (P j l)} {B'' : SurfaceLabel (P i l)} {c : k}
    (h : IsWallFusion Zd (bulkLabel P E i) ⟨i, j, B⟩ ⟨j, l, B'⟩ ⟨i, l, B''⟩ (bulkLabel P E j) c
      (bulkLabel P E l)) (n : ℤ) :
    Zd.map (slabBetweenCobordism (leadsBetween_wallLabel P E B)
        (leadsBetween_wallLabel P E B') (leadsBetween_wallLabel P E B'') false n) =
      c ^ 2 • Zd.map (slabBetweenCobordism (leadsBetween_wallLabel P E B)
        (leadsBetween_wallLabel P E B') (leadsBetween_wallLabel P E B'') true n) :=
  map_slab_of_isWallFusion k Zd h n

/-- A surface between two different theories is invisible to no theory, seen from either side. -/
theorem not_isInvisibleWall_domainWall (Zd : DefectTheory k (rtDefectData P E)) {i j : ι}
    (hij : i ≠ j) (A : SurfaceLabel (P i j)) :
    ¬ IsInvisibleWall Zd (bulkLabel P E i) ⟨i, j, A⟩ ∧
      ¬ IsInvisibleWall Zd (bulkLabel P E j) ⟨i, j, A⟩ :=
  ⟨not_isInvisibleWall_of_side_ne Zd rfl (Or.inr fun h => hij h.symm),
    not_isInvisibleWall_of_side_ne Zd rfl (Or.inl hij)⟩

end DomainWall

end DefectTQFT.RTDefect.ClausesSanity

end
