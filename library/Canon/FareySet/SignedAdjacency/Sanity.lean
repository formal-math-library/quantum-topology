/-
Tests for folded edges, the signed adjacency matrix and the feeds of an ideal triangulation.
-/
import Canon.FareySet.SignedAdjacency
import Canon.Lemmas.FareySet.AdjacencyKernel
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.PuncturedDigon
import Canon.Lemmas.FareySet.PuncturedMonogon
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.SquareFaces
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.FurtherTheory.FourPuncturedSphere
import Canon.Lemmas.FurtherTheory.HigherFeed
import Canon.Lemmas.FurtherTheory.TriangleFeed
import Canon.Lemmas.FurtherTheory.TriangleTable
import Canon.Lemmas.QuantumTeichmuller.InnerEdges
import Canon.Lemmas.Surface.SignedAdjacency.Flip
import Canon.QuantumTeichmuller.ClusterSeed

/-!
# Tests for the signed adjacency matrix and the feeds of an ideal triangulation

* The once-punctured monogon has one folded edge, which stands for the loop around it.
* The once-punctured digon with a self-folded triangle: the folded edge has the row of its loop,
  and not the vanishing row of the count of arrows.
* The three pieces of Fomin, Shapiro and Thurston (a triangle, a once-punctured digon and a
  twice-punctured monogon) exist, with the matrices which they print, and so do the triangulations
  of a twice-punctured monogon, of two annuli and of a once-punctured triangle in their examples.
* The torus and the sphere with three punctures are non-degenerate, with the matrices `±2` and
  `0`; a diagonal exchange is a mutation, re-indexing permutes the matrix.
* At a self-folded triangle the count of arrows is not the mutated matrix, and the feed of a
  non-degenerate triangulation is the count of arrows.
* The matrix is the sum over the triangles that are not self-folded, with `π` as in the source.  It
  is that of `Surface.IdealTriangulation.signedAdjacency` on the arcs, `π` is
  `Surface.enclosingEdges`, folded edges are those of
  `FareySet.IdealTriangulation.IsSelfFoldedTriangle`, and without folded edges the matrix is
  minus `FareySet.IdealTriangulation.exchangeMatrix` on the inner edges.
* The frozen indices of the feeds are the five sides in a pentagon, the loop in the monogon and
  none on a punctured surface; flips leave them alone, and outside them the matrix is that of
  the cluster seed.  Five flips in a pentagon exchange its two diagonals.
* Over a triangle the arrows of its `2`-triangulation point from the side `AB` to the side `CA`
  when `A`, `B`, `C` are counterclockwise.  Flips between triangulations without self-folded
  triangles mutate the count of arrows; a flip into a self-folded triangle does not, and
  `FareySet.IdealTriangulation.surfaceFeed` is the only rule that extends the count and is mutated
  by all flips.
* The sphere with four punctures, cut into three self-folded triangles and one other, has three
  folded edges.
* An edge is folded exactly when the same triangle lies on both its sides, that is, when the dual
  graph has a loop there.
* Without boundary both matrices have the number of edges minus that of punctures as their rank.
* The feed for `SL_m` has `m - 1` nodes on each edge and `(m - 1) (m - 2) / 2` in each triangle;
  for `m = 2` it is the feed on the edges.  For `m = 3` the nine arrows in a triangle are listed,
  and a pentagon has `17` nodes, ten of them frozen.
* Off the boundary the count of arrows is `CombinatorialTriangulation.fockGoncharovFeed` for `m = 2`
  on the table of the triangles.
-/

namespace FareySet.SignedAdjacencyTests

open IdealTriangulation FurtherTheory

/-- A feed has at most one mutation in a given direction. -/
theorem isMutation_unique {I : Type*} [Finite I] {f g g' : Cluster.RationalFeed I} {k : I}
    (h : f.IsMutation g k (Equiv.refl I)) (h' : f.IsMutation g' k (Equiv.refl I)) : g = g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  simp only [Equiv.refl_apply] at *
  refine Cluster.RationalFeed.ext (Matrix.ext fun a b => ?_)
    (funext fun a => (h1 a).trans (h1' a).symm)
  by_cases hab : a = k ∨ b = k
  · rw [h2 a b hab, h2' a b hab]
  · obtain ⟨ha, hb⟩ := not_or.1 hab
    rcases le_or_gt (f.ε a k * f.ε k b) 0 with hle | hlt
    · rw [h3 a b ha hb hle, h3' a b ha hb hle]
    · rw [h4 a b ha hb hlt, h4' a b ha hb hlt]

section Monogon

open PuncturedPolygon

/-- Value: in the once-punctured monogon the loop is frozen and the arc is not. -/
theorem monogon_surfaceFeed_frozen : monogon.surfaceFeed.frozen = {0} := by
  have h0 : ¬ monogon.IsInnerEdge 0 := fun h => by
    obtain ⟨c, hc⟩ := h (vertex 1 0) (vertex 1 1) rfl
    induction c using cusp_cases with
    | hp =>
      rw [PuncturedPolygon.sbtw_iff] at hc
      have := vertex_lt_puncture (m := 1) 1
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2.not_gt this
      · exact h1.not_gt this
      · exact h1.not_gt (vertex_lt_vertex.2 (by omega))
    | hv a =>
      rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex, vertex_lt_vertex] at hc
      omega
  have h1 : monogon.IsInnerEdge 1 := by
    intro a b hab
    rw [monogon_label] at hab
    induction a using cusp_cases with
    | hp =>
      induction b using cusp_cases with
      | hp => simp [monogonLabel_puncture_puncture] at hab
      | hv b =>
        refine ⟨vertex 1 (b - 1), ?_⟩
        rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
        exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture _⟩)
    | hv a =>
      induction b using cusp_cases with
      | hp =>
        refine ⟨vertex 1 (a + 1), ?_⟩
        rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
        exact Or.inl ⟨by omega, vertex_lt_puncture _⟩
      | hv b => rw [monogonLabel_vertex_vertex] at hab; split_ifs at hab; simp at hab
  ext i
  fin_cases i <;> simp [surfaceFeed, triangleFeed, h0, h1]

/-- Example: the arc to the puncture of the once-punctured monogon is folded. -/
theorem monogon_isFoldedEdge : monogon.IsFoldedEdge 1 := by
  refine ⟨(puncture 1, vertex 1 0, vertex 1 1), ?_, rfl, rfl, rfl⟩
  show sbtw _ _ _
  rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
  exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture _⟩)

/-- Failure: the boundary loop around it is not folded. -/
theorem monogon_not_isFoldedEdge : ¬ monogon.IsFoldedEdge 0 := by
  rintro ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩
  dsimp only at hs h1 h2 h3
  rw [monogon_label] at h1 h2
  unfold IsEdge at h3
  rw [monogon_label] at h3
  induction v using cusp_cases with
  | hp =>
    induction x using cusp_cases with
    | hp => exact sbtw_irrefl_left hs
    | hv b => rw [monogonLabel_puncture_vertex] at h1; simp at h1
  | hv a =>
    induction x using cusp_cases with
    | hp => rw [monogonLabel_vertex_puncture] at h1; simp at h1
    | hv b =>
      induction y using cusp_cases with
      | hp => rw [monogonLabel_vertex_puncture] at h2; simp at h2
      | hv c =>
        rw [monogonLabel_vertex_vertex] at h1 h2 h3
        rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex, vertex_lt_vertex] at hs
        split_ifs at h1 h2 h3 <;> first | omega | simp_all

/-- Failure: the once-punctured monogon is degenerate. -/
theorem monogon_not_isNondegenerate : ¬ monogon.IsNondegenerate :=
  fun h => h 1 monogon_isFoldedEdge

/-- Value: the folded edge stands for the loop, the loop for itself. -/
theorem monogon_enclosingEdge : monogon.enclosingEdge 1 = 0 ∧ monogon.enclosingEdge 0 = 0 := by
  refine ⟨monogon.enclosingEdge_eq (v := puncture 1) (x := vertex 1 0) (y := vertex 1 1) ?_ rfl,
    monogon.enclosingEdge_of_not_isFoldedEdge monogon_not_isFoldedEdge⟩
  refine ⟨?_, rfl, rfl, rfl⟩
  show sbtw _ _ _
  rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
  exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture _⟩)

end Monogon

section Digon

open PuncturedPolygon

/-- Value: after a diagonal exchange in the once-punctured digon the edge `2` is folded inside
the loop `3`; it has the row of the loop, `-1` and `1` at the two boundary edges, while it has
as many corners in the one order as in the other with each edge. -/
theorem digon_signedAdjacency :
    ∃ T, digon.IsFlip T 3 ∧ T.IsFoldedEdge 2 ∧ ¬ T.IsFoldedEdge 3 ∧
      T.enclosingEdge 2 = 3 ∧ T.enclosingEdge 3 = 3 ∧
      T.signedAdjacency 2 0 = -1 ∧ T.signedAdjacency 2 1 = 1 ∧
      T.signedAdjacency 2 3 = 0 ∧ T.signedAdjacency 3 0 = -1 ∧
      T.signedAdjacency 0 2 = 1 ∧ T.adjacency 2 0 = 0 := by
  have := digon.isFareyAction
  have hq := digon_isLiftedSquare
  obtain ⟨l3, l0, l1, l2, l2'⟩ := digon_label_square
  obtain ⟨T, hf, m3⟩ := hq.exists_isFlip l3 (by rw [l0]; decide) (by rw [l1]; decide)
    (by rw [l2]; decide) (by rw [l2']; decide)
  have m0 : T.label s(vertex 2 0, vertex 2 1) = some 0 := (hf.2 _ 0 (by decide)).mp l0
  have m1 : T.label s(vertex 2 1, vertex 2 2) = some 1 := (hf.2 _ 1 (by decide)).mp l1
  have m2 : T.label s(vertex 2 2, puncture 2) = some 2 := (hf.2 _ 2 (by decide)).mp l2
  have m2' : T.label s(puncture 2, vertex 2 0) = some 2 := (hf.2 _ 2 (by decide)).mp l2'
  have m3' : T.label s(vertex 2 2, vertex 2 0) = some 3 := by rw [Sym2.eq_swap]; exact m3
  have h02 : (vertex 2 0 : Cusp 2) < vertex 2 2 := vertex_lt_vertex.2 (by omega)
  have h12 : (vertex 2 1 : Cusp 2) < vertex 2 2 := vertex_lt_vertex.2 (by omega)
  have h01 : (vertex 2 0 : Cusp 2) < vertex 2 1 := vertex_lt_vertex.2 (by omega)
  have hsq : T.IsLiftedSquare (vertex 2 1) (vertex 2 2) (puncture 2) (vertex 2 0) :=
    ⟨PuncturedPolygon.sbtw_iff.2 (Or.inl ⟨h12, vertex_lt_puncture _⟩),
      PuncturedPolygon.sbtw_iff.2 (Or.inr (Or.inl ⟨h01, vertex_lt_puncture _⟩)),
      T.isEdge_of_label_eq_some m1, T.isEdge_of_label_eq_some m2,
      T.isEdge_of_label_eq_some m2', T.isEdge_of_label_eq_some m0,
      T.isEdge_of_label_eq_some m3'⟩
  have cL := hsq.cornerCount_left m3' m1 m2'
  have cR := hsq.cornerCount_right m3' m2 m0
  have hp : (puncture 2, vertex 2 0, vertex 2 2) ∈ T.cornerSet 2 2 :=
    ⟨PuncturedPolygon.sbtw_iff.2 (Or.inr (Or.inl ⟨h02, vertex_lt_puncture _⟩)), m2',
      (by rw [Sym2.eq_swap]; exact m2), T.isEdge_of_label_eq_some m3⟩
  have hb : ∀ i : Fin 4, i = 0 ∨ i = 1 → ¬ T.IsFoldedEdge i := by
    intro i hi
    rintro ⟨⟨v, x, y⟩, hs, h1, h2, -⟩
    dsimp only at hs h1 h2
    have hne : i ≠ 3 := by rcases hi with rfl | rfl <;> decide
    have k1 := (hf.2 _ i hne).mpr h1
    have k2 := (hf.2 _ i hne).mpr h2
    rw [digon_label] at k1 k2
    induction v using cusp_cases with
    | hp =>
      induction x using cusp_cases with
      | hp => exact sbtw_irrefl_left hs
      | hv b =>
        rw [digonLabel_puncture_vertex] at k1
        rcases hi with rfl | rfl <;> split_ifs at k1 <;> simp at k1
    | hv a =>
      induction x using cusp_cases with
      | hp =>
        rw [digonLabel_vertex_puncture] at k1
        rcases hi with rfl | rfl <;> split_ifs at k1 <;> simp at k1
      | hv b =>
        induction y using cusp_cases with
        | hp =>
          rw [digonLabel_vertex_puncture] at k2
          rcases hi with rfl | rfl <;> split_ifs at k2 <;> simp at k2
        | hv c =>
          rw [digonLabel_vertex_vertex] at k1 k2
          rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex, vertex_lt_vertex] at hs
          rcases hi with rfl | rfl <;> split_ifs at k1 k2 <;>
            first | omega | simp_all
  have n3 : ¬ T.IsFoldedEdge 3 := by
    rw [isFoldedEdge_iff, cL 3]
    decide
  have e2 : T.enclosingEdge 2 = 3 := T.enclosingEdge_eq hp m3
  have e3 := T.enclosingEdge_of_not_isFoldedEdge n3
  have e0 := T.enclosingEdge_of_not_isFoldedEdge (hb 0 (Or.inl rfl))
  have e1 := T.enclosingEdge_of_not_isFoldedEdge (hb 1 (Or.inr rfl))
  refine ⟨T, hf, ⟨_, hp⟩, n3, e2, e3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [signedAdjacency, adjacency, e2, e0, cL, cR]
  · simp [signedAdjacency, adjacency, e2, e1, cL, cR]
  · simp [signedAdjacency, adjacency, e2, e3]
  · simp [signedAdjacency, adjacency, e3, e0, cL, cR]
  · simp [signedAdjacency, adjacency, e2, e0, cL, cR]
  · obtain ⟨z1, z2⟩ := cornerCount_eq_zero_of_mem_cornerSet_self hp m3
      (j := 0) (by decide) (by decide)
    rw [adjacency, z1, z2, sub_self]

/-- Value: the map `π` is forced. After that exchange the corner count alone vanishes at `(2, 0)`,
where the mutated matrix and the feed have `-1`. -/
theorem digon_surfaceFeed :
    ∃ T, digon.IsFlip T 3 ∧ T.adjacency 2 0 = 0 ∧ T.surfaceFeed.ε 2 0 = -1 ∧
      Cluster.matrixMutation id digon.signedAdjacency 3 2 0 = -1 := by
  obtain ⟨T, hf, -, -, -, -, h20, -, -, -, -, h0⟩ := digon_signedAdjacency
  refine ⟨T, hf, h0, h20, ?_⟩
  rw [← hf.signedAdjacency_eq]
  exact h20

/-- Example: the once-punctured digon with its two arcs to the puncture is non-degenerate. -/
theorem digon_isNondegenerate : digon.IsNondegenerate := by
  rintro i ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩
  dsimp only at hs h1 h2 h3
  rw [digon_label] at h1 h2
  unfold IsEdge at h3
  rw [digon_label] at h3
  induction v using cusp_cases with
  | hp =>
    induction x using cusp_cases with
    | hp => exact sbtw_irrefl_left hs
    | hv b =>
      induction y using cusp_cases with
      | hp => exact sbtw_irrefl_left_right hs
      | hv c =>
        rw [digonLabel_puncture_vertex] at h1 h2
        rw [digonLabel_vertex_vertex] at h3
        rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex] at hs
        split_ifs at h1 h2 h3 <;>
          simp only [Option.some.injEq, Option.isSome_none, Bool.false_eq_true] at h1 h2 h3 <;>
          omega
  | hv a =>
    induction x using cusp_cases with
    | hp =>
      induction y using cusp_cases with
      | hp => exact sbtw_irrefl_right hs
      | hv c =>
        rw [digonLabel_vertex_puncture] at h1
        rw [digonLabel_vertex_vertex] at h2
        split_ifs at h1 h2 <;> simp only [Option.some.injEq] at h1 h2 <;>
          exact absurd (h1.trans h2.symm) (by decide)
    | hv b =>
      induction y using cusp_cases with
      | hp =>
        rw [digonLabel_vertex_puncture] at h2
        rw [digonLabel_vertex_vertex] at h1
        split_ifs at h1 h2 <;> simp only [Option.some.injEq] at h1 h2 <;>
          exact absurd (h1.trans h2.symm) (by decide)
      | hv c =>
        rw [digonLabel_vertex_vertex] at h1 h2 h3
        rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex, vertex_lt_vertex, vertex_lt_vertex] at hs
        split_ifs at h1 h2 h3 <;>
          first | omega | simp_all

/-- Failure: the plain sum over the triangles is no rule for feeds whose flips are mutations: in
the punctured digon the flip into a self-folded triangle does not mutate it, while it mutates
the feed. -/
theorem digon_triangleSum_not_mutation :
    ∃ T, digon.IsFlip T 3 ∧ (Matrix.of fun i j => T.adjacency i j) ≠
      Cluster.matrixMutation id (Matrix.of fun i j => digon.adjacency i j) 3 ∧
      digon.surfaceFeed.IsMutation T.surfaceFeed.toRationalFeed 3 (Equiv.refl (Fin 4)) := by
  obtain ⟨T, hf, h0, -, h1⟩ := digon_surfaceFeed
  refine ⟨T, hf, fun e => ?_, hf.isMutation_surfaceFeed⟩
  have e' := congrFun (congrFun e 2) 0
  rw [show (Matrix.of fun i j => digon.adjacency i j) = digon.signedAdjacency from
    Matrix.ext fun i j => (digon_isNondegenerate.signedAdjacency_apply i j).symm, h1] at e'
  simp [h0] at e'

/-- Failure: the flip into a self-folded triangle does not mutate the count of arrows, while it
mutates the feed with the signed adjacency matrix. -/
theorem digon_triangleFeed_not_isMutation :
    ∃ T, digon.IsFlip T 3 ∧
      ¬ (triangleFeed digon).IsMutation (triangleFeed T).toRationalFeed 3 (Equiv.refl (Fin 4)) ∧
      digon.surfaceFeed.IsMutation T.surfaceFeed.toRationalFeed 3 (Equiv.refl (Fin 4)) := by
  obtain ⟨T, hf, h0, h1, -⟩ := digon_surfaceFeed
  refine ⟨T, hf, fun h => ?_, hf.isMutation_surfaceFeed⟩
  have e : digon.surfaceFeed.toRationalFeed = (triangleFeed digon).toRationalFeed :=
    Cluster.RationalFeed.ext (Matrix.ext digon_isNondegenerate.signedAdjacency_apply) rfl
  have h' := hf.isMutation_surfaceFeed
  rw [e] at h'
  have h2 := congrArg (fun f => f.ε 2 0) (isMutation_unique h h')
  exact absurd (h0.symm.trans (h2.trans h1)) (by decide)

end Digon

section Tables

/-- Some ideal triangulation on a Farey set consists of the triangles of the table `side`, which
lists the sides of each of them counterclockwise; its boundary edges are `I₀`, its count of arrows
is `A` and the matrix of its feed is `B`. -/
def HasFeeds {n k : ℕ} (side : Fin n → Fin 3 → Fin k) (I₀ : Set (Fin k))
    (A B : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
    (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
    (p : E → Surface.IdealRealization side) (cusp : C → Filter E)
    (T : IdealTriangulation G p cusp (Fin k)), LiesOver G T.label side ∧
      (triangleFeed T).frozen = I₀ ∧ (triangleFeed T).ε = A ∧
        T.surfaceFeed.frozen = I₀ ∧ T.surfaceFeed.ε = B

/-- The feeds of a table of triangles which are all reached from the triangle `f₀` in two steps. -/
theorem hasFeeds {n k : ℕ} {side : Fin n → Fin 3 → Fin k} {I₀ : Set (Fin k)}
    {A B : Matrix (Fin k) (Fin k) ℤ} (f₀ : Fin n)
    (hsurj : ∀ i, ∃ f l, side f l = i)
    (hle : ∀ p q r : Fin n × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    (hf : ∀ f, ∃ g, (∃ k l, side f k = side g l) ∧ ∃ k l, side g k = side f₀ l)
    (h₀ : ∀ i, i ∈ I₀ ↔ ∃ c : Fin n × Fin 3, side c.1 c.2 = i ∧
      ∀ c' : Fin n × Fin 3, side c'.1 c'.2 = i → c' = c)
    (hA : Surface.skewAdjacency side = -A) (hB : Surface.signedCount side = B) :
    HasFeeds side I₀ A B := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, h⟩ := exists_liesOver_of_faceLinked side hsurj hle
    f₀ fun f => by
      obtain ⟨g, h1, h2⟩ := hf f
      exact (Relation.ReflTransGen.single h1).tail h2
  have h₁ : {i | ¬ T.IsInnerEdge i} = I₀ := by
    ext i
    rw [Set.mem_ofPred_eq, h.isInnerEdge_iff, not_not, h₀]
    rfl
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, T, h, h₁, Matrix.ext fun i j => ?_, h₁,
    (signedAdjacency_eq_signedCount h).trans hB⟩
  have := h.skewAdjacency_eq i j
  rw [hA, Matrix.neg_apply, neg_inj] at this
  exact this.symm

end Tables

section Nondegenerate

open Modular

/-- Example: the torus with one puncture has no folded edge. -/
theorem puncturedTorus_isNondegenerate : puncturedTorus.IsNondegenerate := by
  rw [isNondegenerate_iff]
  intro i
  rw [cornerCount_puncturedTorus]
  revert i
  decide

/-- Example: the sphere with three punctures, triangulated by three edges, has no folded edge. -/
theorem thricePuncturedSphere_isNondegenerate : thricePuncturedSphere.IsNondegenerate := by
  rw [isNondegenerate_iff]
  intro i
  simp [cornerCount_thricePuncturedSphere]

/-- Value: on the torus with one puncture every edge stands for itself and the matrix is `2` at
`(i + 1, i)` and `-2` at `(i, i + 1)`. -/
theorem puncturedTorus_signedAdjacency (i : Fin 3) :
    puncturedTorus.enclosingEdge i = i ∧
      puncturedTorus.signedAdjacency = !![0, -2, 2; 2, 0, -2; -2, 2, 0] := by
  refine ⟨puncturedTorus.enclosingEdge_of_not_isFoldedEdge (puncturedTorus_isNondegenerate i), ?_⟩
  ext a b
  rw [puncturedTorus_isNondegenerate.signedAdjacency_apply, adjacency_puncturedTorus]
  fin_cases a <;> fin_cases b <;> rfl

/-- Value: on the sphere with three punctures the matrix vanishes. -/
theorem thricePuncturedSphere_signedAdjacency : thricePuncturedSphere.signedAdjacency = 0 := by
  ext a b
  rw [thricePuncturedSphere_isNondegenerate.signedAdjacency_apply,
    adjacency_thricePuncturedSphere]
  rfl

/-- Value: the feed of the torus with one puncture has this matrix and multipliers `1`. -/
theorem puncturedTorus_surfaceFeed :
    puncturedTorus.surfaceFeed.ε 1 0 = 2 ∧ puncturedTorus.surfaceFeed.ε 0 1 = -2 ∧
      ∀ i, puncturedTorus.surfaceFeed.d i = 1 := by
  refine ⟨?_, ?_, fun _ => rfl⟩ <;>
    show puncturedTorus.signedAdjacency _ _ = _ <;>
    rw [(puncturedTorus_signedAdjacency 0).2] <;> rfl

/-- Example: the torus with one puncture has no boundary edge, so its feed has no frozen
index. -/
theorem puncturedTorus_surfaceFeed_frozen : puncturedTorus.surfaceFeed.frozen = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun i hi => hi fun a b hab => ?_
  exact exists_sbtw_of_ne (puncturedTorus.isEdge_of_label_eq_some hab).ne

/-- Value: on the torus with one puncture every two edges meet at two corners, all in the same
order, which gives the count of arrows `2`, and no edge is frozen. -/
theorem puncturedTorus_triangleFeed :
    (triangleFeed puncturedTorus).ε = !![0, -2, 2; 2, 0, -2; -2, 2, 0] ∧
      (triangleFeed puncturedTorus).frozen = ∅ := by
  refine ⟨Matrix.ext fun a b => (adjacency_puncturedTorus a b).trans ?_,
    puncturedTorus_surfaceFeed_frozen⟩
  fin_cases a <;> fin_cases b <;> rfl

end Nondegenerate

section FourPunctures

/-- Example: in the sphere with four punctures cut into three self-folded triangles and the
triangle of their loops, the three edges to the punctures inside the loops are folded, the loops
are not, and each folded edge stands for its loop. -/
theorem fourPuncturedSphere_isFoldedEdge (b : Bool) (k : Fin 3) :
    (fourPuncturedSphere.IsFoldedEdge (b, k) ↔ b = false) ∧
      fourPuncturedSphere.enclosingEdge (b, k) = (true, k) := by
  have ht : ¬ fourPuncturedSphere.IsFoldedEdge (true, k) := by
    rw [isFoldedEdge_iff, cornerCount_fourPuncturedSphere]
    revert k
    decide
  obtain ⟨v, x, y, h, hl⟩ := exists_mem_cornerSet_fourPuncturedSphere k
  cases b
  · exact ⟨iff_of_true ⟨_, h⟩ rfl, fourPuncturedSphere.enclosingEdge_eq h hl⟩
  · exact ⟨iff_of_false ht (by decide), fourPuncturedSphere.enclosingEdge_of_not_isFoldedEdge ht⟩

/-- Value: there the matrix consists of four equal blocks, that of the triangle of the loops. -/
theorem fourPuncturedSphere_signedAdjacency (b c : Bool) (k l : Fin 3) :
    fourPuncturedSphere.signedAdjacency (b, k) (c, l) =
      !![0, -1, 1; 1, 0, -1; -1, 1, 0] k l := by
  show fourPuncturedSphere.adjacency _ _ = _
  rw [(fourPuncturedSphere_isFoldedEdge b k).2, (fourPuncturedSphere_isFoldedEdge c l).2, adjacency,
    cornerCount_fourPuncturedSphere, cornerCount_fourPuncturedSphere]
  fin_cases k <;> fin_cases l <;> rfl

end FourPunctures

section Pentagon

open Polygon

attribute [local instance] sbtwDecidable

/-- Value: in the feed of the triangulated pentagon the five sides are frozen and the two
diagonals are not. -/
theorem pentagon_surfaceFeed_frozen :
    (pentagon 0 true).surfaceFeed.frozen = {i | i.1 < 5} := by
  ext i
  show (¬ ∀ a b : Fin 5, (pentagon 0 true).label s(a, b) = some i → ∃ c, sbtw a c b) ↔ i.1 < 5
  simp only [pentagon_label]
  revert i
  decide

/-- Value: in the triangle with vertices `0`, `1`, `2` counterclockwise and sides `0` from `0` to
`1`, `1` and `2`, the arrow of the small triangle at the vertex `0` runs counterclockwise around
that small triangle, from the side `0` to the side `2`, with weight `1`. -/
theorem triangle_surfaceFeed :
    triangle.surfaceFeed.ε 0 2 = 1 ∧ triangle.surfaceFeed.ε 1 0 = 1 ∧
      triangle.surfaceFeed.ε 2 1 = 1 ∧ triangle.surfaceFeed.ε 2 0 = -1 := by
  have h : triangle.IsNondegenerate := by
    rw [isNondegenerate_iff]
    intro i
    rw [triangle_cornerCount]
    revert i
    decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (h.signedAdjacency_apply _ _).trans (by rw [triangle_adjacency]; decide)

/-- Value: in the triangle with the side `k` from the vertex `k` to `k + 1`, counterclockwise, an
arrow leads from every side to the one before it, and every side is frozen. -/
theorem triangle_triangleFeed : (triangleFeed triangle).ε = !![0, -1, 1; 1, 0, -1; -1, 1, 0] ∧
    (triangleFeed triangle).frozen = Set.univ ∧ ∀ i, (triangleFeed triangle).d i = 1 := by
  refine ⟨Matrix.ext fun i j => (triangle_adjacency i j).trans ?_, Set.eq_univ_iff_forall.2 ?_,
    fun _ => rfl⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · show ∀ i : Fin 3, ¬ ∀ a b : Fin 3, triangleLabel a b = some i → ∃ c, sbtw a c b
    decide

/-- Value: in the pentagon cut from the vertex `0` the matrix is `1` from the diagonal to `2` to
the diagonal to `3` and `-1` back, the arrow at the corner `0` of the middle triangle. -/
theorem pentagon_surfaceFeed_diagonals :
    (pentagon 0 true).surfaceFeed.ε 5 6 = 1 ∧ (pentagon 0 true).surfaceFeed.ε 6 5 = -1 := by
  have hc : ∀ i j, (pentagon 0 true).cornerCount i j = (Finset.univ.filter fun q :
      Fin 5 × Fin 5 × Fin 5 => sbtw q.1 q.2.1 q.2.2 ∧ pentagonLabel 0 true q.1 q.2.1 = some i ∧
        pentagonLabel 0 true q.1 q.2.2 = some j ∧
          (pentagonLabel 0 true q.2.1 q.2.2).isSome).card := fun i j => by
    rw [cornerCount_eq_card]
    rfl
  have h : (pentagon 0 true).IsNondegenerate := by
    rw [isNondegenerate_iff]
    intro i
    rw [hc]
    revert i
    decide
  refine ⟨?_, ?_⟩ <;>
    exact (h.signedAdjacency_apply _ _).trans (by rw [adjacency, hc, hc]; decide)

/-- Value: the feed of the triangulated pentagon has one arrow at each of its nine corners, the five
sides are frozen, and the multipliers are `1`. -/
theorem pentagon_triangleFeed : (triangleFeed (pentagon 0 true)).frozen = {0, 1, 2, 3, 4} ∧
    (triangleFeed (pentagon 0 true)).ε =
      !![0, -1, 0, 0, 0, 1, 0; 1, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, -1, 0, 1;
        0, 0, 0, 1, 0, 0, -1; -1, 1, -1, 0, 0, 0, 1; 0, 0, 1, -1, 1, -1, 0] ∧
    ∀ i, (triangleFeed (pentagon 0 true)).d i = 1 := by
  have hc : ∀ i j, (pentagon 0 true).cornerCount i j = (Finset.univ.filter fun q :
      Fin 5 × Fin 5 × Fin 5 => sbtw q.1 q.2.1 q.2.2 ∧ pentagonLabel 0 true q.1 q.2.1 = some i ∧
        pentagonLabel 0 true q.1 q.2.2 = some j ∧
          (pentagonLabel 0 true q.2.1 q.2.2).isSome).card := fun i j => by
    rw [cornerCount_eq_card]
    rfl
  refine ⟨pentagon_surfaceFeed_frozen.trans ?_, ?_, fun _ => rfl⟩
  · ext i
    revert i
    decide
  · simp only [triangleFeed, hc]
    decide +kernel

/-- Property: five flips in the diagonals of a pentagon exchange them.  The feed is mutated at the
indices `5`, `6`, `5`, `6`, `5` of the diagonals and comes back with these two exchanged. -/
theorem pentagon_surfaceFeed_isMutation :
    (pentagon 0 true).surfaceFeed.IsMutation (pentagon 3 false).surfaceFeed.toRationalFeed 5
        (Equiv.refl _) ∧
      (pentagon 3 false).surfaceFeed.IsMutation (pentagon 1 true).surfaceFeed.toRationalFeed 6
        (Equiv.refl _) ∧
      (pentagon 1 true).surfaceFeed.IsMutation (pentagon 4 false).surfaceFeed.toRationalFeed 5
        (Equiv.refl _) ∧
      (pentagon 4 false).surfaceFeed.IsMutation (pentagon 2 true).surfaceFeed.toRationalFeed 6
        (Equiv.refl _) ∧
      (pentagon 2 true).surfaceFeed.IsMutation (pentagon 0 false).surfaceFeed.toRationalFeed 5
        (Equiv.refl _) ∧
      (pentagon 0 true).surfaceFeed.IsIsomorphism (pentagon 0 false).surfaceFeed.toRationalFeed
        (Equiv.swap 5 6) := by
  have h : ∀ (v w : Fin 5) (b c : Bool) (i : Fin 7), w = v + 3 → c = !b →
      i = (if b then 5 else 6) →
      (pentagon v b).surfaceFeed.IsMutation (pentagon w c).surfaceFeed.toRationalFeed i
        (Equiv.refl _) := by
    rintro v _ b _ _ rfl rfl rfl
    exact (pentagon_isFlip v b).isMutation_surfaceFeed
  have h' := isIsomorphism_surfaceFeed (pentagon_reindex_swap 0 true).symm
  rw [Equiv.symm_swap] at h'
  exact ⟨h 0 3 true false 5 rfl rfl rfl, h 3 1 false true 6 rfl rfl rfl,
    h 1 4 true false 5 rfl rfl rfl, h 4 2 false true 6 rfl rfl rfl,
    h 2 0 true false 5 rfl rfl rfl, h'⟩

/-- It is decidable whether three vertices of the triangle are in counterclockwise order. -/
instance decidableIsCornerTriangle (v x y : Fin 3) : Decidable (IsCorner triangle.label v x y) :=
  inferInstanceAs (Decidable (sbtw v x y ∧ (triangleLabel v x).isSome ∧
    (triangleLabel x y).isSome ∧ (triangleLabel y v).isSome))

/-- Value: in the triangle with the vertices `0`, `1`, `2` counterclockwise and `m = 3` an arrow
leads from the point next to `0` on the side to `1` to the one on the side to `2` and not back, and
none leads along a side; the vertex `0` is not a node. -/
theorem triangle_isLiftedArrow :
    IsLiftedArrow triangle (Sym.mk {0, 0, 1} rfl) (Sym.mk {0, 0, 2} rfl) ∧
      ¬ IsLiftedArrow triangle (Sym.mk {0, 0, 2} rfl) (Sym.mk {0, 0, 1} rfl) ∧
      ¬ IsLiftedArrow triangle (Sym.mk {0, 0, 1} rfl) (Sym.mk {0, 1, 1} rfl) ∧
      ¬ IsLiftedNode triangle (Sym.mk {0, 0, 0} rfl) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Value: the `3`-triangulation of a triangle with the vertices `0`, `1`, `2` counterclockwise has
nine arrows, each parallel to the side from `a + 1` to `a + 2` for a vertex `a`: one close to `a`,
and two through the node in the middle. -/
theorem triangle_higherFeed {x y : Node triangle 3} {s t : Sym (Fin 3) 3} (hs : s ∈ x.1)
    (ht : t ∈ y.1) : (higherFeed triangle 3).ε x y ≤ 1 ∧ ((higherFeed triangle 3).ε x y = 1 ↔
      ∃ a : Fin 3, (s.1 = {a, a, a + 1} ∧ t.1 = {a, a, a + 2}) ∨
        (s.1 = {a, a + 1, a + 1} ∧ t.1 = {a, a + 1, a + 2}) ∨
        (s.1 = {a, a + 1, a + 2} ∧ t.1 = {a, a + 2, a + 2})) := by
  have key : ∀ s t : Sym (Fin 3) 3, ((if IsLiftedArrow triangle s t then 1 else 0 : ℕ) : ℤ) -
      (if IsLiftedArrow triangle t s then 1 else 0 : ℕ) ≤ 1 ∧
    (((if IsLiftedArrow triangle s t then 1 else 0 : ℕ) : ℤ) -
      (if IsLiftedArrow triangle t s then 1 else 0 : ℕ) = 1 ↔
      ∃ a : Fin 3, (s.1 = {a, a, a + 1} ∧ t.1 = {a, a, a + 2}) ∨
        (s.1 = {a, a + 1, a + 1} ∧ t.1 = {a, a + 1, a + 2}) ∨
        (s.1 = {a, a + 1, a + 2} ∧ t.1 = {a, a + 2, a + 2})) := by
    decide +kernel
  have h := key s t
  rw [← arrowCount_of_subsingleton hs ht, ← arrowCount_of_subsingleton ht hs] at h
  exact h

/-- Value: of the seven nodes of a triangle for `m = 3` only the one in the middle is not
frozen. -/
theorem triangle_higherFeed_frozen {x : Node triangle 3} {s : Sym (Fin 3) 3} (hs : s ∈ x.1) :
    x ∈ (higherFeed triangle 3).frozen ↔ s.1 ≠ {0, 1, 2} := by
  have hin : ∀ i, ¬ triangle.IsInnerEdge i := by
    show ∀ i : Fin 3, ¬ ∀ a b : Fin 3, triangleLabel a b = some i → ∃ c, sbtw a c b
    decide
  have hx : IsLiftedNode triangle s ∧ ∀ t ∈ x.1, t = s := by
    obtain ⟨_, u, hu, rfl⟩ := x
    obtain ⟨g, rfl⟩ := hs
    rw [Subsingleton.elim g 1]
    refine ⟨by simpa using hu, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Subsingleton.elim k 1]
  have key : ∀ s : Sym (Fin 3) 3, IsLiftedNode triangle s → ((∃ (a b i : Fin 3),
      (∀ c ∈ s.1, c = a ∨ c = b) ∧ triangleLabel a b = some i) ↔ s.1 ≠ {0, 1, 2}) := by
    decide +kernel
  rw [← key s hx.1]
  constructor
  · rintro ⟨t, ht, a, b, i, h1, h2, -⟩
    obtain rfl := hx.2 t ht
    exact ⟨a, b, i, h1, h2⟩
  · rintro ⟨a, b, i, h1, h2⟩
    exact ⟨s, hs, a, b, i, h1, h2, hin i⟩

/-- It is decidable whether three vertices of the pentagon span a triangle. -/
instance decidableIsCornerPentagon (v x y : Fin 5) :
    Decidable (IsCorner (pentagon 0 true).label v x y) :=
  inferInstanceAs (Decidable (sbtw v x y ∧ (pentagonLabel 0 true v x).isSome ∧
    (pentagonLabel 0 true x y).isSome ∧ (pentagonLabel 0 true y v).isSome))

/-- Value: the `3`-triangulation of the triangulated pentagon has `17` nodes, two on each of the
seven edges and one in each of the three triangles; the ten nodes on the sides are frozen. -/
theorem pentagon_higherFeed_card : Nat.card (Node (pentagon 0 true) 3) = 17 ∧
    (higherFeed (pentagon 0 true) 3).frozen.ncard = 10 := by
  have hc : ∀ (P : Sym (Fin 5) 3 → Prop) [DecidablePred P],
      {x : Node (pentagon 0 true) 3 | ∃ s ∈ x.1, P s}.ncard =
        (Finset.univ.filter fun s => IsLiftedNode (pentagon 0 true) s ∧ P s).card := fun P _ => by
    rw [ncard_node_of_subsingleton, ← Set.ncard_coe_finset, Finset.coe_filter_univ]
  constructor
  · have hu : {x : Node (pentagon 0 true) 3 | ∃ s ∈ x.1, True} = Set.univ := by
      refine Set.eq_univ_of_forall ?_
      rintro ⟨_, s, -, rfl⟩
      exact ⟨s, ⟨1, by simp⟩, trivial⟩
    rw [← Set.ncard_univ, ← hu, hc]
    decide +kernel
  · have hf : (higherFeed (pentagon 0 true) 3).frozen = {x : Node (pentagon 0 true) 3 |
        ∃ s ∈ x.1, ∃ (a b : Fin 5) (i : Fin 7), (∀ c ∈ s.1, c = a ∨ c = b) ∧
          pentagonLabel 0 true a b = some i ∧ i.1 < 5} := by
      have hin : ∀ i, ¬ (pentagon 0 true).IsInnerEdge i ↔ i.1 < 5 := fun i =>
        Set.ext_iff.1 pentagon_surfaceFeed_frozen i
      simp only [← hin]
      rfl
    rw [hf, hc]
    decide +kernel

/-- Value: the pentagon has `7` nodes for `m = 2`, five of them frozen, and `17` for `m = 3`, ten of
them frozen. -/
theorem pentagon_frozen_ncard : (triangleFeed (pentagon 0 true)).frozen.ncard = 5 ∧
    Nat.card (Node (pentagon 0 true) 3) = 17 ∧
      (higherFeed (pentagon 0 true) 3).frozen.ncard = 10 := by
  refine ⟨?_, pentagon_higherFeed_card⟩
  rw [pentagon_triangleFeed.1, Set.ncard_eq_toFinset_card']
  decide

end Pentagon

section General

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T T' : IdealTriangulation G p cusp ι}

/-- Property: a folded edge cannot be exchanged. -/
theorem not_isFoldedEdge_of_isFlip {i : ι} (h : T.IsFlip T' i) : ¬ T.IsFoldedEdge i := by
  rw [isFoldedEdge_iff]
  exact not_not.2 (cornerCount_self_of_isFlip h)

/-- Property: without self-folded triangle the feed is the sum over the triangles. -/
theorem surfaceFeed_eq_adjacency [Finite ι] (h : T.IsNondegenerate) (i j : ι) :
    T.surfaceFeed.ε i j = T.adjacency i j :=
  h.signedAdjacency_apply i j

/-- Property: without self-folded triangles the two feeds are equal. -/
theorem surfaceFeed_eq_triangleFeed [Finite ι] (h : T.IsNondegenerate) :
    T.surfaceFeed = triangleFeed T :=
  Cluster.FrozenFeed.ext (Matrix.ext fun i j => (h.signedAdjacency_apply i j).trans rfl) rfl rfl

/-- Property: a flip between triangulations without self-folded triangles mutates the count of
arrows. -/
theorem triangleFeed_isMutation [Finite ι] {i : ι} (h : T.IsFlip T' i) (hT : T.IsNondegenerate)
    (hT' : T'.IsNondegenerate) :
    (triangleFeed T).IsMutation (triangleFeed T').toRationalFeed i (Equiv.refl ι) := by
  rw [← surfaceFeed_eq_triangleFeed hT, ← surfaceFeed_eq_triangleFeed hT']
  exact h.isMutation_surfaceFeed

/-- Property: the arrows at the inner edge of a self-folded triangle cancel. -/
theorem triangleFeed_eq_zero_of_isFoldedEdge [Finite ι] {i : ι} (h : T.IsFoldedEdge i) (j : ι) :
    (triangleFeed T).ε i j = 0 := by
  classical
  have := T.isFareyAction
  obtain ⟨n, T₀, h₀⟩ := T.exists_liesOver
  have h1 := isFoldedEdge_iff.1 h
  rw [ne_eq, h₀.cornerCount_self_eq_zero_iff] at h1
  push Not at h1
  obtain ⟨f, k, rfl, hk⟩ := h1
  have h2 := T₀.skewAdjacency_side_eq_zero hk.symm j
  rw [T₀.skewAdjacency_eq, h₀.skewAdjacency_eq, neg_eq_zero] at h2
  exact h2

/-- Property: a folded edge has the row of the loop around it. -/
theorem surfaceFeed_enclosingEdge [Finite ι] (i j : ι) :
    T.surfaceFeed.ε (T.enclosingEdge i) j = T.surfaceFeed.ε i j := by
  have := T.isFareyAction
  have h : T.enclosingEdge (T.enclosingEdge i) = T.enclosingEdge i := by
    by_cases hi : T.IsFoldedEdge i
    · obtain ⟨⟨v, x, y⟩, hp⟩ := hi
      obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
      rw [T.enclosingEdge_eq hp hl]
      exact T.enclosingEdge_of_not_isFoldedEdge fun h' =>
        isFoldedEdge_iff.1 h' (cornerCount_self_eq_zero_of_mem_cornerSet_self hp hl)
    · rw [T.enclosingEdge_of_not_isFoldedEdge hi, T.enclosingEdge_of_not_isFoldedEdge hi]
  show T.adjacency _ _ = T.adjacency _ _
  rw [h]

/-- Property: the entries are `0`, `±1` and `±2`. -/
theorem abs_surfaceFeed_le_two [Finite ι] (i j : ι) :
    |T.surfaceFeed.ε i j| ≤ 2 ∧ |(triangleFeed T).ε i j| ≤ 2 := by
  have := T.isFareyAction
  exact ⟨abs_le.2 (T.adjacency_bounds _ _), abs_le.2 (T.adjacency_bounds i j)⟩

/-- Property: only arcs are exchanged, so the feed, whose indices include the boundary edges,
is mutated only at arcs. -/
theorem surfaceFeed_mutated_at_arc [Finite ι] [DecidableEq ι] {i : ι} (h : T.IsFlip T' i) :
    T.IsInnerEdge i ∧ T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed i (Equiv.refl ι) :=
  ⟨isInnerEdge_of_isFlip h, h.isMutation_surfaceFeed⟩

/-- Property: a diagonal exchange mutates the matrix, and the feeds are mutations of each
other. -/
theorem signedAdjacency_isFlip [Finite ι] [DecidableEq ι] {i : ι} (h : T.IsFlip T' i) :
    T'.signedAdjacency = Cluster.matrixMutation id T.signedAdjacency i ∧
      T.surfaceFeed.IsMutation T'.surfaceFeed.toRationalFeed i (Equiv.refl ι) :=
  ⟨h.signedAdjacency_eq, h.isMutation_surfaceFeed⟩

/-- Property: a diagonal exchange is made at an index that is not frozen and keeps the frozen
set. -/
theorem surfaceFeed_frozen_isFlip [Finite ι] {i : ι} (h : T.IsFlip T' i) :
    i ∉ T.surfaceFeed.frozen ∧ T'.surfaceFeed.frozen = T.surfaceFeed.frozen := by
  have := T.isFareyAction
  refine ⟨fun hi => hi (isInnerEdge_of_isFlip h), Set.ext fun j => ?_⟩
  exact not_congr (h.isInnerEdge_iff j).symm

/-- Link: without folded edges the feed restricted to the indices that are not frozen has the
matrix of the cluster seed of the inner edges, read counterclockwise. -/
theorem surfaceFeed_restrict_eq_neg_exchangeMatrix [Finite ι] (h : T.IsNondegenerate)
    (i j : {k // k ∉ T.surfaceFeed.frozen}) :
    T.surfaceFeed.ε i j = -T.exchangeMatrix i j :=
  (h.signedAdjacency_apply i.1 j.1).trans (by
    have hi : T.IsInnerEdge i.1 := not_not.1 i.2
    have hj : T.IsInnerEdge j.1 := not_not.1 j.2
    simp [exchangeMatrix, hi, hj])

/-- Property: re-indexing permutes the matrix. -/
theorem signedAdjacency_reindex_apply (α : Equiv.Perm ι) (i j : ι) :
    (T.reindex α).signedAdjacency i j = T.signedAdjacency (α i) (α j) := by
  rw [signedAdjacency_reindex]
  rfl

/-- Link: on the arcs the matrix is the signed adjacency matrix of an ideal triangulation of the
surface whose faces it lifts. -/
theorem exists_signedAdjacency_eq [DecidableEq ι] :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), LiesOver G T.label T₀.side ∧
      ∀ i j : {e // ¬ T₀.IsBoundaryEdge e}, T₀.signedAdjacency i j = T.signedAdjacency i j := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  refine ⟨n, T₀, h, fun i j => ?_⟩
  rw [Surface.IdealTriangulation.signedAdjacency_eq_signedCount, signedAdjacency_eq_signedCount h]

/-- Property: the matrix is skew-symmetric with vanishing diagonal. -/
theorem signedAdjacency_skew (i j : ι) :
    T.signedAdjacency j i = -T.signedAdjacency i j ∧ T.signedAdjacency i i = 0 := by
  have h := T.signedAdjacency_apply_eq_neg
  exact ⟨h j i, by have := h i i; omega⟩

/-- Link: an edge is folded exactly when it is two sides of a self-folded triangle. -/
theorem isFoldedEdge_iff_exists_isSelfFoldedTriangle (i : ι) :
    T.IsFoldedEdge i ↔ ∃ a b c : C, T.IsSelfFoldedTriangle a b c ∧
      T.label s(a, b) = some i ∧ T.label s(b, c) = some i := by
  constructor
  · rintro ⟨⟨v, x, y⟩, hs, h1, h2, h3⟩
    dsimp only at hs h1 h2 h3
    have h2' : T.label s(y, v) = some i := by rw [Sym2.eq_swap]; exact h2
    refine ⟨y, v, x, ⟨hs.cyclic_right, T.isEdge_of_label_eq_some h2',
      T.isEdge_of_label_eq_some h1, h3, Or.inl (h2'.trans h1.symm)⟩, h2', h1⟩
  · rintro ⟨a, b, c, ⟨hs, -, -, h, -⟩, hab, hbc⟩
    refine ⟨(b, c, a), hs.cyclic_left, hbc, ?_, h⟩
    rw [Sym2.eq_swap]
    exact hab

/-- Link: `π` is `Surface.enclosingEdges` of every labelling of sides below the triangulation. -/
theorem enclosingEdges_eq_singleton [DecidableEq ι] {F : Type*} [Fintype F]
    {side : F → Fin 3 → ι} (h : LiesOver G T.label side) (i : ι) :
    Surface.enclosingEdges side i = {T.enclosingEdge i} := by
  by_cases hi : T.IsFoldedEdge i
  · obtain ⟨⟨v, x, y⟩, hp⟩ := hi
    obtain ⟨l, hl⟩ := T.isEdge_iff_exists.mp (T.mem_cornerSet_iff.mp hp).2.2.2
    rw [T.enclosingEdge_eq hp hl, h.enclosingEdges_eq_of_mem_cornerSet_self hp hl]
  · rw [T.enclosingEdge_of_not_isFoldedEdge hi, h.enclosingEdges_eq]
    simpa [isFoldedEdge_iff] using hi

/-- Link: the matrix is the sum over the triangles that are not self-folded.  Such a triangle adds
`1` at `(i, j)` if `π j` follows `π i` clockwise around it, and `-1` if it does so counterclockwise;
the sides `0`, `1`, `2` of a triangle are listed counterclockwise. -/
theorem surfaceFeed_apply_eq_sum [Finite ι] [DecidableEq ι] {F : Type*} [Fintype F]
    {side : F → Fin 3 → ι} (h : LiesOver G T.label side) (i j : ι) :
    T.surfaceFeed.ε i j = ∑ f with Function.Injective (side f), ∑ k : Fin 3,
      ((if side f (k + 1) = T.enclosingEdge i ∧ side f k = T.enclosingEdge j then 1 else 0) -
        if side f k = T.enclosingEdge i ∧ side f (k + 1) = T.enclosingEdge j then 1 else 0) := by
  rw [Finset.sum_filter_of_ne]
  · show T.signedAdjacency i j = _
    rw [signedAdjacency_eq_signedCount h, Surface.signedCount, Matrix.of_apply,
      enclosingEdges_eq_singleton h, enclosingEdges_eq_singleton h, Finset.sum_singleton,
      Finset.sum_singleton, Surface.skewAdjacency, Matrix.of_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_sub]
    simp only [and_comm]
  · intro f _ hf
    by_contra hinj
    refine hf ?_
    rw [Function.Injective] at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have key : ∃ k : Fin 3, side f k = side f (k + 1) := by
      have : b = a + 1 ∨ a = b + 1 :=
        (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1) a b hne
      rcases this with rfl | rfl
      · exact ⟨a, hab⟩
      · exact ⟨b, hab.symm⟩
    obtain ⟨k, hk⟩ := key
    rw [← Equiv.sum_comp (Equiv.addLeft k), Fin.sum_univ_three]
    have e : k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k :=
      (by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k) k
    simp only [Equiv.coe_addLeft, add_zero, e, ← hk]
    simp only [and_comm (a := side f (k + 2) = _)]
    ring

/-- Link: without folded edges the matrix is minus the exchange matrix of the cluster seed, which
counts the corners clockwise, on the inner edges. -/
theorem signedAdjacency_eq_neg_exchangeMatrix (h : T.IsNondegenerate) {i j : ι}
    (hi : T.IsInnerEdge i) (hj : T.IsInnerEdge j) :
    T.signedAdjacency i j = -T.exchangeMatrix i j := by
  rw [h.signedAdjacency_apply]
  simp [exchangeMatrix, hi, hj]

/-- Property: `π` does not depend on the chosen corner: it is the third side of every triangle
folded along the edge, and the identity at the other edges. -/
theorem enclosingEdge_unique (i : ι) :
    (∀ v x y : C, ∀ j : ι, (v, x, y) ∈ T.cornerSet i i → T.label s(x, y) = some j →
      T.enclosingEdge i = j) ∧ (¬ T.IsFoldedEdge i → T.enclosingEdge i = i) :=
  ⟨fun _ _ _ _ h hj => T.enclosingEdge_eq h hj, T.enclosingEdge_of_not_isFoldedEdge⟩

/-- Property: the feed is forced.  A rule for the exchange matrix which is the sum over the
triangles where none is self-folded, and which every flip mutates, gives the matrix of the feed
at every triangulation joined by flips to a non-degenerate one. -/
theorem surfaceFeed_forced [Finite ι] [DecidableEq ι]
    (M : IdealTriangulation G p cusp ι → Matrix ι ι ℤ)
    (h₀ : ∀ T, T.IsNondegenerate → ∀ i j, M T i j = T.adjacency i j)
    (h₁ : ∀ T T' i, T.IsFlip T' i → M T' = Cluster.matrixMutation id (M T) i)
    (hT : T.IsNondegenerate)
    (h : Relation.ReflTransGen (fun T T' : IdealTriangulation G p cusp ι => ∃ i, T.IsFlip T' i)
      T T') :
    M T' = T'.surfaceFeed.ε := by
  induction h with
  | refl => exact Matrix.ext fun i j => (h₀ T hT i j).trans (hT.signedAdjacency_apply i j).symm
  | tail _ hs ih =>
    obtain ⟨i, hi⟩ := hs
    rw [h₁ _ _ i hi, ih]
    exact hi.signedAdjacency_eq.symm

/-- Property: a surface without boundary has a triangulation without self-folded triangles. -/
theorem exists_isNondegenerate [Finite ι] (T : IdealTriangulation G p cusp ι)
    (h : ∀ i, T.IsInnerEdge i) : ∃ T₀ : IdealTriangulation G p cusp ι, T₀.IsNondegenerate := by
  have := T.isFareyAction
  have := Fintype.ofFinite ι
  induction hk : ∑ i, T.cornerCount i i using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · exact ⟨T, isNondegenerate_iff.2 fun i => Finset.sum_eq_zero_iff.1 hk i (Finset.mem_univ i)⟩
    · obtain ⟨i, T', hf, hlt⟩ := exists_isFlip_sum_lt h (by omega)
      exact ih _ (hk ▸ hlt) T' (T.isInnerEdge_of_forall T' h) rfl

/-- Re-indexing keeps a triangulation non-degenerate. -/
theorem isNondegenerate_reindex (h : T.IsNondegenerate) (α : Equiv.Perm ι) :
    (T.reindex α).IsNondegenerate := by
  rw [isNondegenerate_iff] at h ⊢
  intro i
  rw [cornerCount_reindex]
  exact h _

/-- Property: the feed is forced.  A rule for feeds which gives the count of arrows where no
triangle is self-folded, and which every flip mutates, is the feed with the signed adjacency matrix
at every triangulation, if some triangulation has no self-folded triangle. -/
theorem surfaceFeed_unique [Finite ι] (F : IdealTriangulation G p cusp ι → Cluster.RationalFeed ι)
    (h₀ : ∀ U : IdealTriangulation G p cusp ι, U.IsNondegenerate →
      F U = (triangleFeed U).toRationalFeed)
    (h₁ : ∀ (U U' : IdealTriangulation G p cusp ι) (i : ι), U.IsFlip U' i →
      (F U).IsMutation (F U') i (Equiv.refl ι))
    (hT : T.IsNondegenerate) (T' : IdealTriangulation G p cusp ι) :
    F T' = T'.surfaceFeed.toRationalFeed := by
  have := T.isFareyAction
  obtain ⟨α, h⟩ := exists_reflTransGen_isFlip T' T
  have hα := isNondegenerate_reindex hT α
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rw [h₀ _ hα, surfaceFeed_eq_triangleFeed hα]
  | head h _ ih =>
    obtain ⟨i, hi⟩ := h
    have := h₁ _ _ i hi.symm
    rw [ih] at this
    exact isMutation_unique this hi.symm.isMutation_surfaceFeed

/-- Property: on a surface without boundary the rank of both matrices is the number of edges minus
the number of punctures, if `c` lists one cusp over each puncture. -/
theorem surfaceFeed_rank_add_card [Fintype ι] {κ : Type*} [Fintype κ] {c : κ → C}
    (h : ∀ i, T.IsInnerEdge i) (hc : ∀ d : C, ∃! j, d ∈ MulAction.orbit G (c j)) :
    (T.surfaceFeed.ε.map (Int.cast : ℤ → ℚ)).rank + Fintype.card κ = Fintype.card ι ∧
      ((triangleFeed T).ε.map (Int.cast : ℤ → ℚ)).rank + Fintype.card κ = Fintype.card ι := by
  classical
  have := T.isFareyAction
  have key : ∀ U : IdealTriangulation G p cusp ι,
      ((triangleFeed U).ε.map (Int.cast : ℤ → ℚ)).rank + Fintype.card κ = Fintype.card ι :=
    fun U => rank_adjacency_add_card (T.isInnerEdge_of_forall U h) hc
  refine ⟨?_, key T⟩
  obtain ⟨T₀, h₀⟩ := exists_isNondegenerate T h
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T₀
  have h₁ := isNondegenerate_reindex h₀ α
  clear h
  induction hα using Relation.ReflTransGen.head_induction_on with
  | refl => rw [surfaceFeed_eq_triangleFeed h₁, key]
  | @head U U' hU _ ih =>
    obtain ⟨i, hi⟩ := hU
    rw [← ih]
    congr 1
    show _ = (U'.signedAdjacency.map (Int.cast : ℤ → ℚ)).rank
    rw [hi.signedAdjacency_eq, Cluster.rank_map_matrixMutation id]
    · rfl
    · have := U.signedAdjacency_apply_eq_neg i i
      simp only [id]
      omega

/-- Link: an edge is folded exactly when the same triangle lies on both its sides, that is, when
the dual graph has a loop there: a deck transformation maps the lifted triangle on one side of a
lift of the edge to that on the other side. -/
theorem isFoldedEdge_iff_same_face {a b c d : C} {i : ι} (hq : T.IsLiftedSquare a b c d)
    (hi : T.label s(b, d) = some i) :
    T.IsFoldedEdge i ↔ ∃ g : G, (g • d, g • a, g • b) = (b, c, d) ∨
      (g • d, g • a, g • b) = (c, d, b) ∨ (g • d, g • a, g • b) = (d, b, c) := by
  have := T.isFareyAction
  have hin : T.IsInnerEdge i := by
    intro x y hxy
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hi hxy
    obtain ⟨h1, h2⟩ := hq.sbtw_faces
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g • c, (sbtw_smul_iff g).2 h1⟩
    · exact ⟨g • a, (sbtw_smul_iff g).2 h2⟩
  have h := (T.exists_isFlip_iff i).symm.trans (hq.exists_isFlip_iff_separates hi)
  rw [isFoldedEdge_iff, ← not_iff_not, not_not]
  exact (and_iff_right hin).symm.trans h

/-- Link: the feed for `SL_m` with `m = 2` is the count of arrows: the nodes are the edges, and the
matrix, the frozen indices and the multipliers agree. -/
theorem exists_higherFeed_two_eq_triangleFeed [Finite ι] (T : IdealTriangulation G p cusp ι) :
    ∃ e : ι ≃ Node T 2, (∀ i j, (higherFeed T 2).ε (e i) (e j) = (triangleFeed T).ε i j) ∧
      (∀ i, e i ∈ (higherFeed T 2).frozen ↔ i ∈ (triangleFeed T).frozen) ∧
      ∀ i, (higherFeed T 2).d (e i) = (triangleFeed T).d i := by
  obtain ⟨e, he, hc⟩ := exists_equiv_node_two T
  refine ⟨e, fun i j => ?_, fun i => ?_, fun _ => rfl⟩
  · show (arrowCount T (e i) (e j) : ℤ) - arrowCount T (e j) (e i) = _
    rw [hc, hc]
    rfl
  · constructor
    · rintro ⟨s, hs, a, b, j, hab, hj, hjb⟩
      obtain ⟨a', b', hs', hl⟩ := (he i s).1 hs
      have ha : a' = a ∨ a' = b := hab a' (by
        show a' ∈ (s : Multiset C)
        rw [hs']
        simp)
      have hb : b' = a ∨ b' = b := hab b' (by
        show b' ∈ (s : Multiset C)
        rw [hs']
        simp)
      have hne := (T.isEdge_of_label_eq_some hl).ne
      have : s(a', b') = s(a, b) := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne
      rw [this, hj] at hl
      obtain rfl := Option.some_injective _ hl
      exact hjb
    · intro hi
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ a b =>
        refine ⟨⟨{a, b}, rfl⟩, (he i _).2 ⟨a, b, rfl, hs⟩, a, b, i, fun c hc => ?_, hs, hi⟩
        have : c ∈ ({a, b} : Multiset C) := hc
        simpa using this

/-- Link: without self-folded triangle the feed for `SL_m` with `m = 2` is the feed on the edges:
the nodes are the edges, and the matrix, the frozen indices and the multipliers agree. -/
theorem exists_higherFeed_two_eq [Finite ι] (h : T.IsNondegenerate) :
    ∃ e : ι ≃ Node T 2, (∀ i j, (higherFeed T 2).ε (e i) (e j) = T.surfaceFeed.ε i j) ∧
      (∀ i, e i ∈ (higherFeed T 2).frozen ↔ i ∈ T.surfaceFeed.frozen) ∧
      ∀ i, (higherFeed T 2).d (e i) = T.surfaceFeed.d i :=
  surfaceFeed_eq_triangleFeed h ▸ exists_higherFeed_two_eq_triangleFeed T

/-- Link: off the boundary the count of arrows is the feed for `m = 2` of any table of triangles,
with their sides in counterclockwise order, over which the triangulation lies. -/
theorem triangleFeed_eq_fockGoncharovFeed {Δ : CombinatorialTriangulation} [DecidableEq Δ.Face]
    {T : IdealTriangulation G p cusp Δ.Edge} (h : LiesOver G T.label Δ.side) {i j : Δ.Edge}
    (hi : Δ.IsInteriorEdge i) (hj : Δ.IsInteriorEdge j) :
    (triangleFeed T).ε i j =
      (Δ.fockGoncharovFeed 2).ε (.inl (⟨i, hi⟩, 0)) (.inl (⟨j, hj⟩, 0)) :=
  triangleFeed_apply_eq_fockGoncharovFeed Δ h hi hj

/-- Value: every edge of the triangulation carries `m - 1` nodes of the `m`-triangulation. -/
theorem ncard_node_edge {a b : C} (h : T.IsEdge s(a, b)) (m : ℕ) :
    {z : Node T m | ∃ s ∈ z.1, ∀ c, c ∈ s ↔ c = a ∨ c = b}.ncard = m - 1 := by
  classical
  have hF : ({a, b} : Finset C).card = 2 := Finset.card_pair h.ne
  have key : ∀ v x y : C, IsCorner T.label v x y →
      (∀ c ∈ ({a, b} : Finset C), c = v ∨ c = x ∨ c = y) →
        {z : Node T m | ∃ s ∈ z.1, ∀ c, c ∈ s ↔ c = a ∨ c = b}.ncard = m - 1 := fun v x y h h' => by
    have := ncard_node_support h {a, b} hF.ge h' m
    rw [hF] at this
    simpa using this
  obtain ⟨z, hz | hz⟩ := exists_isCorner_of_isEdge h
  · exact key a b z hz (by simp)
  · exact key b a z hz (by simp)

/-- Value: every triangle carries `(m - 1) (m - 2) / 2` nodes off its sides. -/
theorem ncard_node_face {v x y : C} (h : IsCorner T.label v x y) (m : ℕ) :
    {z : Node T m | ∃ s ∈ z.1, ∀ c, c ∈ s ↔ c = v ∨ c = x ∨ c = y}.ncard =
      (m - 1) * (m - 2) / 2 := by
  classical
  have hvx : v ≠ x := by
    rintro rfl
    exact sbtw_irrefl_left h.1
  have hxy : x ≠ y := by
    rintro rfl
    exact sbtw_irrefl_right h.1
  have hvy : v ≠ y := by
    rintro rfl
    exact sbtw_irrefl_left_right h.1
  have hF : ({v, x, y} : Finset C).card = 3 := Finset.card_eq_three.2 ⟨v, x, y, hvx, hvy, hxy, rfl⟩
  have := ncard_node_support h {v, x, y} (by omega) (by simp) m
  rw [hF] at this
  simpa [Nat.choose_two_right, Nat.sub_sub] using this

end General

end FareySet.SignedAdjacencyTests
