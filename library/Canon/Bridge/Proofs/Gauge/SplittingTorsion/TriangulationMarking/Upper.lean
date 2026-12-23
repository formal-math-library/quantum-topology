/-
Loops of the upper body of a triangulation.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Cells
import Canon.Lemmas.FundamentalGroup.TreePaths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Circles

/-!
# The loops of the upper body of a triangulation

With classes of paths to the vertices which continue one another along a tree of the edges, the
loops along the edges outside the tree generate the group of the upper body.  In the manifold they
are the loops along any paths in the closed edges, and the circle of an edge bounds in the upper
body.

* `Gauge.SplittingTorsion.exists_vertex_classes`: the classes of paths.
* `Gauge.SplittingTorsion.map_upperEdgeLoop`: the loops in the manifold.
* `Gauge.SplittingTorsion.mk_eq_refl_of_subset_upperCircle`: the circle of an edge.
-/

noncomputable section

open Set Function Topology
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram Canon.OrderedSimplicialComplex
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover

namespace Gauge.SplittingTorsion

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} [Nontrivial (Fin n)] {M : Type*}
  [TopologicalSpace M] (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M)

theorem vertexPoint_mem_upperBody (v : Fin n) : vertexPoint T v ∈ upperBody T := by
  show 3 / 4 ≤ pairMax (vertexPoint T v).1
  rw [coe_vertexPoint]
  exact (centroid_mem_heavy (T := T) (T.singleton_mem v) (by simp)).2.1

/-- A vertex in the upper body. -/
def upperVertex (v : Fin n) : ↥(upperPiece f) :=
  ⟨f (vertexPoint T v), vertexPoint T v, vertexPoint_mem_upperBody v, rfl⟩

/-- The piece of the upper body near a face. -/
def upperNbhd (t : Finset (Fin n)) : Set ↥(upperPiece f) :=
  (fun y : ↥(upperPiece f) => weightMap f y) ⁻¹' heavy T t

omit [Nontrivial (Fin n)] in
theorem isOpen_upperNbhd (t : Finset (Fin n)) : IsOpen (upperNbhd f t) := by
  have : upperNbhd f t = ⋂ v ∈ t, {y : ↥(upperPiece f) | 1 / 4 < weightMap f y v} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => h.2.2,
      fun h => ⟨(f.symm y.1).2, (mem_upperPiece_iff f).1 y.2, h⟩⟩
  rw [this]
  exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
    ((continuous_apply v).comp ((continuous_weightMap f).comp continuous_subtype_val))

omit [Nontrivial (Fin n)] in
theorem upperNbhd_anti {t t' : Finset (Fin n)} (h : t ⊆ t') :
    upperNbhd f t' ⊆ upperNbhd f t :=
  fun _ hy => ⟨hy.1, hy.2.1, fun v hv => hy.2.2 v (h hv)⟩

theorem isSimplyConnected_upperNbhd {t : Finset (Fin n)} (ht : t ∈ T.faces) (h2 : t.card ≤ 2) :
    IsSimplyConnected (upperNbhd f t) :=
  isSimplyConnected_preimage_weightMap f (starConvex_heavy (T.isRelLowerSet_faces ht).1)
    (centroid_mem_heavy ht h2) (fun _ hx => hx.1) fun _ hx => (mem_upperPiece_iff f).2 hx.2.1

theorem isSimplyConnected_upperNbhd_singleton (v : Fin n) :
    IsSimplyConnected (upperNbhd f {v}) :=
  isSimplyConnected_upperNbhd f (T.singleton_mem v) (by simp)

theorem isSimplyConnected_upperNbhd_edge (e : T.Simplex 1) :
    IsSimplyConnected (upperNbhd f e.vertices) :=
  isSimplyConnected_upperNbhd f e.2.2 e.card_vertices.le

theorem upperVertex_mem (v : Fin n) : upperVertex f v ∈ upperNbhd f {v} := by
  show weightMap f (f (vertexPoint T v)) ∈ heavy T {v}
  rw [weightMap_apply, coe_vertexPoint]
  exact centroid_mem_heavy (T.singleton_mem v) (by simp)

/-! ### The two halves of an edge -/

omit [Nontrivial (Fin n)] in
theorem singleton_subset_vertices (e : T.Simplex 1) (i : Fin 2) : {e.1 i} ⊆ e.vertices :=
  Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The middle of an edge in the upper body. -/
def upperMiddle (e : T.Simplex 1) : ↥(upperPiece f) :=
  ⟨f ⟨centroid e.vertices, (centroid_mem_heavy e.2.2 e.card_vertices.le).1⟩,
    (mem_upperPiece_iff f).2 (by
      rw [weightMap_apply]
      exact (centroid_mem_heavy (T := T) e.2.2 e.card_vertices.le).2.1)⟩

theorem weightMap_upperMiddle (e : T.Simplex 1) :
    weightMap f (upperMiddle f e) = centroid e.vertices :=
  weightMap_apply f _

theorem upperMiddle_mem (e : T.Simplex 1) : upperMiddle f e ∈ upperNbhd f e.vertices := by
  show weightMap f (upperMiddle f e) ∈ heavy T e.vertices
  rw [weightMap_upperMiddle]
  exact centroid_mem_heavy e.2.2 e.card_vertices.le

/-- The part of the closed edge near one of its ends. -/
def halfEdge (e : T.Simplex 1) (i : Fin 2) : Set ↥(upperPiece f) :=
  (fun y : ↥(upperPiece f) => weightMap f y) ⁻¹' (heavy T {e.1 i} ∩ closedSimplex e.vertices)

theorem exists_path_halfEdge (e : T.Simplex 1) (i : Fin 2) :
    ∃ p : Path (upperVertex f (e.1 i)) (upperMiddle f e), range p ⊆ halfEdge f e i := by
  have hv := centroid_mem_heavy (T := T) (T.singleton_mem (e.1 i)) (by simp)
  have hc := centroid_mem_closedSimplex (Finset.singleton_nonempty (e.1 i))
    (singleton_subset_vertices e i)
  have hs : IsSimplyConnected (halfEdge f e i) := isSimplyConnected_preimage_weightMap f
    ((starConvex_heavy (Finset.singleton_nonempty _)).inter
      ((convex_closedSimplex e.vertices).starConvex hc)) ⟨hv, hc⟩ (fun _ hx => hx.1.1)
    fun _ hx => (mem_upperPiece_iff f).2 hx.1.2.1
  have hj := hs.isPathConnected.joinedIn (upperVertex f (e.1 i)) ?_ (upperMiddle f e) ?_
  · exact ⟨hj.somePath, range_subset_iff.2 hj.somePath_mem⟩
  · show weightMap f (f (vertexPoint T (e.1 i))) ∈
      heavy T {e.1 i} ∩ closedSimplex e.vertices
    rw [weightMap_apply, coe_vertexPoint]
    exact ⟨hv, hc⟩
  · show weightMap f (upperMiddle f e) ∈ heavy T {e.1 i} ∩ closedSimplex e.vertices
    exact ⟨upperNbhd_anti f (singleton_subset_vertices e i) (upperMiddle_mem f e), by
      rw [weightMap_upperMiddle]
      exact centroid_mem_closedSimplex (T.isRelLowerSet_faces e.2.2).1 subset_rfl⟩

/-- A path in one half of an edge from its end to its middle. -/
def halfPath (e : T.Simplex 1) (i : Fin 2) : Path (upperVertex f (e.1 i)) (upperMiddle f e) :=
  (exists_path_halfEdge f e i).choose

theorem range_halfPath_subset (e : T.Simplex 1) (i : Fin 2) :
    range (halfPath f e i) ⊆ halfEdge f e i :=
  (exists_path_halfEdge f e i).choose_spec

theorem range_halfPath_subset_upperNbhd (e : T.Simplex 1) (i : Fin 2) :
    range (halfPath f e i) ⊆ upperNbhd f {e.1 i} :=
  (range_halfPath_subset f e i).trans fun _ hy => hy.1

/-- A path in the upper body along an edge. -/
def upperEdgePath (e : T.Simplex 1) : Path (upperVertex f (e.1 0)) (upperVertex f (e.1 1)) :=
  (halfPath f e 0).trans (halfPath f e 1).symm

theorem range_upperEdgePath_subset (e : T.Simplex 1) :
    range ((upperEdgePath f e).map continuous_subtype_val) ⊆ cellImage f e.vertices := by
  rintro _ ⟨t, rfl⟩
  have ht : upperEdgePath f e t ∈ range (halfPath f e 0) ∪ range (halfPath f e 1) := by
    have h := mem_range_self (f := upperEdgePath f e) t
    rwa [upperEdgePath, Path.trans_range, Path.symm_range] at h
  refine (mem_cellImage_iff f).2 ?_
  rcases ht with h | h <;> exact (range_halfPath_subset f e _ h).2

/-- A vertex joined to each point of the upper body. -/
theorem upperPiece_joinedIn (y : ↥(upperPiece f)) : ∃ v, Joined (upperVertex f v) y := by
  obtain ⟨v, hv⟩ := exists_mem_heavy (T := T) (f.symm y.1).2 ((mem_upperPiece_iff f).1 y.2)
  exact ⟨v, ((isSimplyConnected_upperNbhd_singleton f v).isPathConnected.joinedIn _
    (upperVertex_mem f v) y hv).joined⟩

variable {f} {x₀ : ↥(upperPiece f)} (P : ∀ v, Quotient x₀ (upperVertex f v))

/-- The loop along an edge. -/
def upperEdgeLoop (e : T.Simplex 1) : FundamentalGroup ↥(upperPiece f) x₀ :=
  between ((P (e.1 0)).trans (mk (upperEdgePath f e))) (P (e.1 1))

/-- The loop along an edge goes out to its middle by one end and back by the other. -/
theorem upperEdgeLoop_eq (e : T.Simplex 1) : upperEdgeLoop P e =
    between ((P (e.1 0)).trans (mk (halfPath f e 0)))
      ((P (e.1 1)).trans (mk (halfPath f e 1))) := by
  rw [upperEdgeLoop, upperEdgePath, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc, between_trans_left, ← Path.Homotopic.Quotient.mk_symm,
    Path.symm_symm]

/-- There are classes of paths to the vertices which continue one another along the tree. -/
theorem exists_vertex_classes (x₀ : ↥(upperPiece f)) {g : ℕ} {σ : Fin g → T.Simplex 1}
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ range σ ∧
      s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y)
    (hbr : ∀ e, e ∉ range σ → ¬Relation.ReflTransGen (fun a b => ∃ e', e' ∉ range σ ∧
      e' ≠ e ∧ s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b))
        (edgeEnds T e).1 (edgeEnds T e).2) :
    ∃ P : ∀ v, Quotient x₀ (upperVertex f v), ∀ e, e ∉ range σ → upperEdgeLoop P e = 1 := by
  classical
  obtain ⟨v₀, h₀⟩ := upperPiece_joinedIn f x₀
  have hj : ∀ v, Joined x₀ (upperVertex f v) := fun v => by
    refine h₀.symm.trans ?_
    induction hc v₀ v with
    | refl => exact .refl _
    | @tail u w _ huw ih =>
      refine ih.trans ?_
      obtain ⟨e, -, he⟩ := huw
      have hd : Joined (upperVertex f (edgeEnds T e).1) (upperVertex f (edgeEnds T e).2) :=
        ⟨upperEdgePath f e⟩
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hd, hd.symm]
  obtain ⟨P, hP⟩ := exists_forest_classes (Finset.univ.filter fun e => e ∉ range σ)
    (fun e : T.Simplex 1 => e.1 0) (fun e => e.1 1) (fun v => mk (hj v).somePath)
    (fun e => mk (upperEdgePath f e)) fun e he hr =>
      hbr e (Finset.mem_filter.1 he).2 (Relation.ReflTransGen.mono
        (fun _ _ ⟨e', he', hne, h⟩ => ⟨e', (Finset.mem_filter.1 he').2, hne, h⟩) _ _ hr)
  exact ⟨P, fun e he => by
    rw [upperEdgeLoop, hP e (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩), between_self]⟩

variable {g : ℕ} {σ : Fin g → T.Simplex 1}

/-- Over an edge the frames of the pieces of its two ends differ by its loop. -/
theorem between_frame_edge {L : ∀ (v : Fin n) x, x ∈ upperNbhd f {v} → Quotient x₀ x}
    (hL : IsFrame (fun v => upperNbhd f {v}) L)
    (hLc : ∀ v, L v (upperVertex f v) (upperVertex_mem f v) = P v) (e : T.Simplex 1)
    {x : ↥(upperPiece f)} (hx : x ∈ upperNbhd f e.vertices) (h₀ : x ∈ upperNbhd f {e.1 0})
    (h₁ : x ∈ upperNbhd f {e.1 1}) :
    between (L (e.1 0) x h₀) (L (e.1 1) x h₁) = upperEdgeLoop P e := by
  have hm : ∀ i, upperMiddle f e ∈ upperNbhd f {e.1 i} := fun i =>
    upperNbhd_anti f (singleton_subset_vertices e i) (upperMiddle_mem f e)
  have hmid : ∀ i, L (e.1 i) _ (hm i) = (P (e.1 i)).trans (mk (halfPath f e i)) := fun i => by
    rw [← hL (e.1 i) _ _ (upperVertex_mem f _) (hm i) (halfPath f e i)
      (range_halfPath_subset_upperNbhd f e i), hLc]
  obtain ⟨q, hq⟩ : ∃ q : Path (upperMiddle f e) x, range q ⊆ upperNbhd f e.vertices :=
    ⟨_, range_subset_iff.2 ((isSimplyConnected_upperNbhd_edge f e).isPathConnected.joinedIn _
      (upperMiddle_mem f e) x hx).somePath_mem⟩
  have hcarry : ∀ i (hi : x ∈ upperNbhd f {e.1 i}),
      L (e.1 i) x hi = (L (e.1 i) _ (hm i)).trans (mk q) := fun i hi =>
    (hL (e.1 i) _ _ (hm i) hi q
      (hq.trans (upperNbhd_anti f (singleton_subset_vertices e i)))).symm
  rw [hcarry, hcarry, between_trans, hmid, hmid, ← upperEdgeLoop_eq]

/-- In the manifold the loop along an edge is the loop along any path in the closed edge. -/
theorem map_upperEdgeLoop (e : T.Simplex 1)
    (p : Path (f (vertexPoint T (e.1 0))) (f (vertexPoint T (e.1 1))))
    (hp : range p ⊆ cellImage f e.vertices) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(upperPiece f), M)) x₀
        (upperEdgeLoop P e) =
      between (((P (e.1 0)).map ⟨Subtype.val, continuous_subtype_val⟩).trans (mk p))
        ((P (e.1 1)).map ⟨Subtype.val, continuous_subtype_val⟩) := by
  have key : mk ((upperEdgePath f e).map continuous_subtype_val) = mk p :=
    mk_eq_of_range_subset (isSimplyConnected_cellImage f e.2.2) (range_upperEdgePath_subset f e) hp
  rw [upperEdgeLoop, map_between]
  refine congrArg (between · _) (Eq.trans ?_ (congrArg _ key))
  induction P (e.1 0) using Path.Homotopic.Quotient.ind with | mk A => ?_
  simp only [← Path.Homotopic.Quotient.mk_trans]
  exact congrArg mk (Path.map_trans A _ continuous_subtype_val)

/-- In the manifold the classes continue one another along the edges of the tree. -/
theorem map_trans_eq_of_upperEdgeLoop_eq_one {e : T.Simplex 1} (h : upperEdgeLoop P e = 1)
    (p : Path (f (vertexPoint T (e.1 0))) (f (vertexPoint T (e.1 1))))
    (hp : range p ⊆ cellImage f e.vertices) :
    ((P (e.1 0)).map ⟨Subtype.val, continuous_subtype_val⟩).trans (mk p) =
      (P (e.1 1)).map ⟨Subtype.val, continuous_subtype_val⟩ := by
  have e1 := map_upperEdgeLoop P e p hp
  rw [h, map_one] at e1
  rw [← toPath_between_trans (((P (e.1 0)).map ⟨Subtype.val, continuous_subtype_val⟩).trans (mk p))
    ((P (e.1 1)).map ⟨Subtype.val, continuous_subtype_val⟩), ← e1]
  exact Path.Homotopic.Quotient.refl_trans _

omit [Nontrivial (Fin n)] in
/-- A point of the middle level on the circle of an edge is near the edge. -/
theorem mem_heavy_of_mem_upperCircle {e : T.Simplex 1} {x : Surface T} (hx : x ∈ upperCircle e) :
    x.1 ∈ heavy T e.vertices := by
  refine ⟨x.2.1, x.2.2.ge, fun v hv => ?_⟩
  rw [vertices_edge, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · rw [hx.1]; norm_num
  · rw [hx.2]; norm_num

/-- A loop in the upper body that stays on the circle of an edge bounds there. -/
theorem mk_eq_refl_of_subset_upperCircle (e : T.Simplex 1) {y : ↥(upperPiece f)} (γ : Path y y)
    (h : ∀ t, ∃ x ∈ upperCircle e, weightMap f (γ t) = x.1) : mk γ = mk (Path.refl y) :=
  mk_eq_of_range_subset (isSimplyConnected_upperNbhd_edge f e)
    (range_subset_iff.2 fun t => by
      obtain ⟨x, hx, hxt⟩ := h t
      show weightMap f (γ t) ∈ heavy T e.vertices
      exact hxt ▸ mem_heavy_of_mem_upperCircle hx)
    (by
      obtain ⟨x, hx, hxt⟩ := h 0
      rw [γ.source] at hxt
      simp only [Path.refl_range, singleton_subset_iff]
      show weightMap f y ∈ heavy T e.vertices
      exact hxt ▸ mem_heavy_of_mem_upperCircle hx)

end Gauge.SplittingTorsion
