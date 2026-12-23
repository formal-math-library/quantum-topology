/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.Lemmas.ComplementaryLemmas.HQFT.TorusReading
import Canon.Lemmas.HQFT.CircleModels
import Canon.Lemmas.Manifold.FlatTorusAtlas
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# A flag presentation of the torus

The flat torus with a constant map to a pointed space is a closed surface over that space.  Its cell
structure with one vertex, two edges and one square has a flag presentation: the square has four
sides, and its boundary is read clockwise.
-/

open CategoryTheory Set Metric Topology Topology.CWComplex TorusSquare LagrangianTorusModel HQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace ComplementaryLemmas.TorusFlags

attribute [local instance] fact_period_pos translationCharts isManifold_translationCharts

/-- The charts of the torus take their values in the open half-plane. -/
lemma chartAt_mem_target (p : Y2) :
    chartAt (EuclideanSpace ℝ (Fin 2)) p p ∈ (Manifold.halfSpaceInterior 2).symm.source :=
  ((chartAt (EuclideanSpace ℝ (Fin 2)) p).map_source (mem_chart_source _ p)).1.1

/-- The flat torus, charted over the half-plane. -/
abbrev Surface : Type :=
  Manifold.ModelChange (Manifold.halfSpaceInterior 2).symm Y2 chartAt_mem_target

/-- The torus is a smooth surface. -/
instance isManifold_surface {k : WithTop ℕ∞} [IsManifold (𝓡 2) k Y2] :
    IsManifold (𝓡∂ 2) k Surface :=
  Manifold.ModelChange.isManifold (𝓡 2) (𝓡∂ 2)
    (Manifold.contMDiffOn_halfSpaceInterior_symm 2 k)
    (Manifold.contMDiffOn_halfSpaceInterior 2 k) Y2 _

/-- In the charts of the torus a point is given by its representatives. -/
lemma extChartAt_surface (x p : Surface) :
    extChartAt (𝓡∂ 2) x p = chart2 (ctr x.1) (ctr x.2) p :=
  (𝓡∂ 2).right_inv <| by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact sub_nonneg.2 (rep_mem (ctr x.1) p.1).1

/-- The torus has no boundary: every point lies in the middle of its chart. -/
instance boundarylessManifold_surface : BoundarylessManifold (𝓡∂ 2) Surface where
  isInteriorPoint' x := by
    change extChartAt (𝓡∂ 2) x x ∈ interior (range (𝓡∂ 2))
    rw [interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_surface]
    exact ((chart2 _ _).map_source ⟨ne_ctr _, ne_ctr _⟩).1.1

/-- The charts of the torus differ by translations, so the tangent coordinate changes are the
identity. -/
lemma tangentCoordChange_surface {x y : Surface}
    (h : y ∈ (chartAt (EuclideanHalfSpace 2) x).source) :
    tangentCoordChange (𝓡∂ 2) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hy : extChartAt (𝓡∂ 2) x y ∈ range (𝓡∂ 2) := mem_range_self _
  have hsymm : ∀ q ∈ range (𝓡∂ 2),
      (extChartAt (𝓡∂ 2) x).symm q = (chart2 (ctr x.1) (ctr x.2)).symm q := fun q hq =>
    congrArg (chart2 (ctr x.1) (ctr x.2)).symm ((𝓡∂ 2).right_inv hq)
  have hback : (chart2 (ctr x.1) (ctr x.2)).symm (extChartAt (𝓡∂ 2) x y) = y := by
    rw [extChartAt_surface]
    exact (chart2 (ctr x.1) (ctr x.2)).left_inv h.1
  obtain ⟨c, hc⟩ := trans2_eventuallyEq (ctr x.1) (ctr x.2) (ctr y.1) (ctr y.2)
    (z := extChartAt (𝓡∂ 2) x y) (by rw [hback]; exact ⟨ne_ctr _, ne_ctr _⟩)
  have hf : (extChartAt (𝓡∂ 2) y ∘ (extChartAt (𝓡∂ 2) x).symm)
      =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) x y] fun w => w + c := by
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with w hw hwr
    rw [Function.comp_apply, hsymm w hwr]
    exact (extChartAt_surface y _).trans hw
  rw [tangentCoordChange_def]
  exact (((hasFDerivAt_id _).add_const c).hasFDerivWithinAt.congr_of_eventuallyEq hf
    (hf.eq_of_nhdsWithin hy)).fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hy)

/-- The torus is oriented by its charts. -/
def orientation : ManifoldOrientation (𝓡∂ 2) Surface where
  sign _ := 1
  eventually_coherent x := by
    filter_upwards [(chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds
      (mem_chart_source (EuclideanHalfSpace 2) x)] with y hy
    rw [tangentCoordChange_surface hy]
    simp

variable {X : Type v} [TopologicalSpace X] (x : X)

/-- The torus with the constant map to `x`, a closed surface over the pointed space `(X, x)`. -/
def torus : XSurface.{0} X x where
  W := Surface
  isManifold := isManifold_surface
  orientation := orientation
  base₀ := (Model.emptyX X x 1).toPointedClosedManifold
  base₁ := (Model.emptyX X x 1).toPointedClosedManifold
  incl₀ e := isEmptyElim e
  incl₁ e := isEmptyElim e
  isClosedEmbedding₀ := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ e := isEmptyElim e
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    rw [Set.range_eq_empty, Set.union_empty]
    exact (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 2) (M := Surface)).symm
  orientation₀ e := isEmptyElim e
  orientation₁ e := isEmptyElim e
  charMap := ContinuousMap.const _ x
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ e := isEmptyElim e

/-- The cell structure of the torus with one vertex, two edges and one square. -/
@[reducible] def cwTorus : CWComplex (univ : Set (torus x).W) := cwT

attribute [local instance] cwTorus

/-- The derivative of the characteristic map of the square in a chart is one half of the identity.
-/
def halfIdentity : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  (1 / 2 : ℝ) • (EuclideanSpace.equiv (Fin (1 + 1)) ℝ).symm.toContinuousLinearMap

/-- In the chart at the centre of the square the characteristic map of the square is, near the
centre, a translate of one half of the identity. -/
lemma hasFDerivAt_square (Δ : cell (univ : Set (torus x).W) 2) :
    HasFDerivAt (extChartAt (𝓡∂ (1 + 1)) (map 2 Δ 0) ∘ map 2 Δ) halfIdentity 0 := by
  have hc : ctr (arc 0 0) = 0 := by
    rw [ctr, arc_apply, add_zero, rep_coe (by norm_num [mem_Ico])]
    norm_num
  refine (halfIdentity.hasFDerivAt.add_const (pt (1 / 2) (1 / 2))).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) one_pos] with y hy
  obtain ⟨h0, h1⟩ := mem_ball_two.1 hy
  have hr : ∀ r ∈ Ioo (-1 : ℝ) 1, rep 0 (arc 0 r) = (r + 1) / 2 := fun r hr => by
    rw [arc_apply, add_zero, rep_coe ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  refine (extChartAt_surface (c2 0 0) (c2 0 y)).trans ?_
  show pt (rep (ctr (arc 0 0)) (arc 0 (y 0)) - ctr (arc 0 0))
    (rep (ctr (arc 0 0)) (arc 0 (y 1)) - ctr (arc 0 0)) = _
  rw [hc, hr _ h0, hr _ h1]
  refine E2_ext ?_ ?_ <;> simp [halfIdentity] <;> ring

/-- The clockwise word is the oriented boundary word of the square. -/
lemma isOrientedBoundaryWord_square (Δ : cell (univ : Set (torus x).W) 2) :
    (torus x).IsOrientedBoundaryWord Δ clockwiseWord := by
  have h : ∃ r : ℝ → ℝ, ∀ t, 0 < r t ∧
      boundaryRun t = ![r t * Real.cos (angle t), r t * Real.sin (angle t)] :=
    Classical.skolem.1 fun t => exists_squareLoop_eq (angle t)
  obtain ⟨r, hr⟩ := h
  exact ⟨boundaryRun, r, angle, _, boundaryPath, continuous_boundaryRun, periodic_boundaryRun,
    injOn_boundaryRun, range_boundaryRun, boundaryPath_apply, steps_boundaryPath, hr, 0,
    halfIdentity, mem_ball_self one_pos, hasFDerivAt_square x Δ, .inl ⟨strictAnti_angle, by
      simp [torus, orientation, halfIdentity]⟩⟩

/-- The flags of the torus: the one square has four sides, two on each of the two edges. -/
def flags : FlagData 0 2 0 where
  Cell := Unit
  sides _ := 4
  flag := Equiv.ofBijective
    (fun s => .inr (.inl ((![(0, 1), (1, 1), (0, 0), (1, 0)] : Fin 4 → Fin 2 × Fin 2) s.2)))
    (by decide)

/-- The oriented edge of a slot: the edge `0` is vertical, the edge `1` horizontal, and the slot `0`
of an edge has the direction of the edge. -/
def slotEdge : Fin 0 ⊕ (Fin 2 × Fin 2) ⊕ Fin 0 → OrientedEdge (univ : Set (torus x).W)
  | .inl i => i.elim0
  | .inr (.inl s) => (decide (s.1 = 1), decide (s.2 = 0))
  | .inr (.inr i) => i.elim0

/-- The sides of the square, in order, read the clockwise word. -/
lemma ofFn_slotEdge (c : flags.Cell) :
    (List.ofFn fun j => slotEdge x (flags.flag ⟨c, j⟩)) = clockwiseWord := rfl

/-- The empty subcomplex of the torus. -/
def emptySubcomplex : RelCWComplex.Subcomplex (univ : Set (torus x).W) where
  carrier := ∅
  I _ := ∅
  closed' := isClosed_empty
  union' := by simp

/-- The cell structure of the torus is a decomposition of the closed surface. -/
lemma isCWDecomposition_torus : (torus x).IsCWDecomposition where
  hasRegularFaces Δ := ⟨clockwiseWord, List.cons_ne_nil _ _, boundaryRun, _, boundaryPath,
    continuous_boundaryRun, periodic_boundaryRun, injOn_boundaryRun, range_boundaryRun,
    boundaryPath_apply, steps_boundaryPath⟩
  boundary_subcomplex := ⟨emptySubcomplex x, by
    have : IsEmpty (torus x).base₀.M := inferInstanceAs (IsEmpty (Model.emptyX X x 1).M)
    have : IsEmpty (torus x).base₁.M := inferInstanceAs (IsEmpty (Model.emptyX X x 1).M)
    rw [range_eq_empty, range_eq_empty, empty_union]
    rfl⟩
  basepoints_subset := by
    rintro _ (⟨p, -, -⟩ | ⟨p, -, -⟩) <;> exact (show PEmpty from p).elim

/-- The flag presentation of the torus with one vertex. -/
def presentation : (torus x).FlagPresentation 0 2 0 where
  toFlagData := flags
  isCWDecomposition := isCWDecomposition_torus x
  edge := slotEdge x
  rev_edge e := by fin_cases e <;> rfl
  bijective := by
    refine ⟨?_, fun e => ?_⟩
    · rintro (i | a | i) (j | b | j) h
      all_goals first | exact i.elim0 | exact j.elim0 | skip
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd h Bool.false_ne_true | exact absurd h.symm Bool.false_ne_true
    · change Bool at e
      cases e
      · exact ⟨.inr (.inl 0), rfl⟩
      · exact ⟨.inr (.inl 1), rfl⟩
  cellEquiv := ⟨fun _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  isOrientedBoundaryWord _ := isOrientedBoundaryWord_square x _
  incoming i := i.elim0
  outgoing i := i.elim0

/-- The torus has one vertex. -/
instance uniqueVertex : Unique (vertices (univ : Set (torus x).W)) where
  default := ⟨((0, 0) : Tor), mem_iUnion.2 ⟨(), ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩⟩
  uniq := by
    rintro ⟨p, hp⟩
    obtain ⟨v, w, -, rfl⟩ := mem_iUnion.1 hp
    rfl

/-- The trivial system on the torus. -/
def trivialSystem (G : Type*) [Group G] : PiSystem (univ : Set (torus x).W) G where
  toFun _ := 1
  map_rev _ := inv_one.symm
  prod_boundary _ w _ := by simp

variable {x}

/-- A map that is homotopic to a constant map takes every loop to a contractible loop. -/
lemma mk_map_eq_refl {T : Type*} [TopologicalSpace T] {f : C(T, X)}
    (h : f.Homotopic (ContinuousMap.const T x)) {a b : T} (p : Path a b) (hab : a = b)
    (ha : f a = x) (hb : f b = x) :
    Path.Homotopic.Quotient.mk ((p.map f.continuous).cast ha.symm hb.symm) =
      Path.Homotopic.Quotient.refl x := by
  subst hab ha
  obtain ⟨H⟩ := h
  have h1 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H p)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h1
  let u : FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk (f a) :=
    Path.Homotopic.Quotient.mk (p.map f.continuous)
  let v : FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk (f a) :=
    Path.Homotopic.Quotient.mk (H.evalAt a)
  have h2 : u ≫ v = v ≫ 𝟙 _ := h1
  rw [Category.comp_id] at h2
  exact (cancel_mono v).1 (h2.trans (Category.id_comp v).symm)

/-- The characteristic systems of the torus with the constant map are the trivial ones. -/
theorem exists_isAssociatedMap_iff
    {g : PiSystem (univ : Set (torus x).W) (FundamentalGroup X x)ᵐᵒᵖ} :
    (∃ f : C((torus x).W, X), g.IsAssociatedMap f ∧
      f.HomotopicRel (torus x).charMap (torus x).basepoints) ↔ g = trivialSystem x _ := by
  constructor
  · rintro ⟨f, ⟨hv, hg⟩, ⟨H⟩⟩
    refine PiSystem.ext fun ε => (hg ε).trans (congrArg MulOpposite.op ?_)
    exact mk_map_eq_refl ⟨H.toHomotopy⟩ ε.path
      (congrArg Subtype.val (Subsingleton.elim ε.src ε.tgt)) (hv _) (hv _)
  · rintro rfl
    exact ⟨(torus x).charMap, ⟨fun _ => rfl, fun _ => rfl⟩, .refl _⟩

end ComplementaryLemmas.TorusFlags
