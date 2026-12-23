import Canon.Geometry.Manifold.SmoothGraph
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Local
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Shear
import Canon.Lemmas.Geometry.Manifold.SmoothArc.Strip
import Canon.Lemmas.Geometry.Manifold.SmoothGraph.Basic
import Canon.Lemmas.Geometry.Manifold.SmoothGraph.Line
import Canon.Lemmas.Skein.Web.KinkModel
import Canon.Lemmas.Topology.ManifoldGraph.Circle
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Canon.Lemmas.Topology.LineIsotopy
import Canon.Lemmas.Topology.ManifoldGraph.Star
import Canon.Lemmas.Topology.ManifoldGraph.Tee
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Set.Card

/-!
# Tests for graphs in a smooth manifold

General facts: the number of arcs of a star is determined, so the valency is well defined and is
never two at an internal vertex; the internal vertices are finitely many and none of them is an
external vertex; being carried to one another by an isotopy fixing the boundary is an equivalence
relation which keeps the external vertices and the number of internal vertices, so that two
subspaces represent the same graph exactly when they are so carried to one another; a smooth
isotopy is an isotopy.

Examples: a point and a segment of the real line, a point with a segment on its right, which is
carried to its mirror image by a homeomorphism of the line and by no isotopy, a vertical line of
the strip `ℝ × [0, 1]`, and the graph traced out by any graph given with parametrised edges and
loops (`ManifoldGraph`), whose vertices, external vertices and valencies it keeps; among these the
kink in the plane, with a vertex of valency four, and two tripods whose legs leave the vertex in
directions that no linear map matches, which are nevertheless the same graph; and the circles
about the origin of the plane, graphs with a loop and no vertex, which are all the same graph;
and the tee in the strip, with a vertex of valency three, an end inside the strip and two ends on
the boundary, which are its external vertices.

Subspaces which are not graphs: a segment with no vertex at its ends or with a vertex at its
midpoint, the whole line, two segments meeting at a corner which is not a vertex, the image of a
circle under a homeomorphism of the plane which bends it, where smoothness fails, and the kink
with no vertex at its double point.
-/

namespace SmoothManifoldGraph

open Set Topology
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Rep

/-- In a Hausdorff manifold, two stars of a graph at the same point have the same number of arcs:
the valency does not depend on the star chosen. -/
theorem hasStarAt_unique [T2Space M] (Γ : Rep I M) {v : M} {n m : ℕ}
    (hn : Manifold.HasStarAt I Γ.carrier Γ.intVertices v n)
    (hm : Manifold.HasStarAt I Γ.carrier Γ.intVertices v m) : n = m :=
  hn.unique hm

/-- In a Hausdorff manifold, the valency of a point at which the graph has a star of `n` arcs
is `n`. -/
theorem valency_eq_of_hasStarAt [T2Space M] (Γ : Rep I M) {v : M} {n : ℕ}
    (h : Manifold.HasStarAt I Γ.carrier Γ.intVertices v n) : Γ.valencyAt v = n :=
  h.sInf_eq

/-- At an internal vertex the graph has a star whose number of arcs is the valency. -/
theorem hasStarAt_valency (Γ : Rep I M) {v : M} (hv : v ∈ Γ.intVertices) :
    Manifold.HasStarAt I Γ.carrier Γ.intVertices v (Γ.valencyAt v) :=
  Nat.sInf_mem (Γ.exists_hasStarAt v hv)

/-- In a Hausdorff manifold, no internal vertex has valency two. -/
theorem valency_ne_two [T2Space M] (Γ : Rep I M) {v : M}
    (hv : v ∈ Γ.intVertices) : Γ.valencyAt v ≠ 2 := fun h =>
  Γ.not_hasStarAt_two v hv (h ▸ Γ.hasStarAt_valency hv)

/-- In a Hausdorff manifold the valency of a point off the graph is zero. -/
theorem valency_eq_zero_of_notMem [T2Space M] (Γ : Rep I M) {v : M}
    (hv : v ∉ Γ.carrier) : Γ.valencyAt v = 0 :=
  valency_eq_of_hasStarAt _ (Manifold.hasStarAt_zero (mem_nhdsWithin.2
    ⟨Γ.carrierᶜ, Γ.isCompact_carrier.isClosed.isOpen_compl, hv, fun _ hx => absurd hx.2 hx.1⟩))

/-- In a Hausdorff manifold every external vertex has valency one: the graph ends there. -/
theorem valency_of_mem_extVertices [T2Space M] (Γ : Rep I M) {x : M}
    (hx : x ∈ Γ.externalVertices) : Γ.valencyAt x = 1 :=
  valency_eq_of_hasStarAt _ ((Γ.isCurveAt_of_mem_boundary x
    ⟨hx.1, fun h => (Γ.intVertices_subset h).2 hx.2⟩ hx.2).hasStarAt_one Γ.isClosed_intVertices)

/-- In a Hausdorff manifold a point of the graph which is not a vertex has valency two: the graph
passes through it. -/
theorem valency_of_notMem_vertices [T2Space M] (Γ : Rep I M) {x : M}
    (hx : x ∈ Γ.carrier \ Γ.vertexSet) : Γ.valencyAt x = 2 :=
  valency_eq_of_hasStarAt _ ((Γ.isCurveAt_of_notMem_boundary x
    ⟨hx.1, fun h => hx.2 (Or.inl h)⟩ fun hb => hx.2 (Or.inr ⟨hx.1, hb⟩)).hasStarAt_two
    Γ.isClosed_intVertices)

/-- In a Hausdorff manifold the vertices of a graph are its points whose valency is not two. -/
theorem mem_vertices_iff_valency_ne_two [T2Space M] (Γ : Rep I M) {x : M}
    (hx : x ∈ Γ.carrier) : x ∈ Γ.vertexSet ↔ Γ.valencyAt x ≠ 2 := by
  constructor
  · rintro (h | h)
    · exact Γ.valency_ne_two h
    · rw [Γ.valency_of_mem_extVertices h]
      norm_num
  · intro h
    by_contra hv
    exact h (Γ.valency_of_notMem_vertices ⟨hx, hv⟩)

/-- A graph has finitely many internal vertices. -/
theorem finite_intVertices (Γ : Rep I M) : Γ.intVertices.Finite :=
  (Γ.isCompact_carrier.of_isClosed_subset Γ.isClosed_intVertices
    fun _ hx => (Γ.intVertices_subset hx).1).finite Γ.isDiscrete_intVertices

/-- No internal vertex is an external vertex. -/
theorem disjoint_intVertices_extVertices (Γ : Rep I M) :
    Disjoint Γ.intVertices Γ.externalVertices :=
  Set.disjoint_left.2 fun _ hx hx' => (Γ.intVertices_subset hx).2 hx'.2

/-- The vertices of a graph are points of the graph. -/
theorem vertices_subset_carrier (Γ : Rep I M) : Γ.vertexSet ⊆ Γ.carrier :=
  union_subset (fun _ hx => (Γ.intVertices_subset hx).1) inter_subset_left

/-- In a manifold without boundary a graph has no external vertices. -/
theorem extVertices_eq_empty [BoundarylessManifold I M] (Γ : Rep I M) :
    Γ.externalVertices = ∅ := by
  rw [externalVertices, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]

/-- In a manifold without boundary the vertices of a graph are its internal vertices. -/
theorem vertices_eq_intVertices [BoundarylessManifold I M] (Γ : Rep I M) :
    Γ.vertexSet = Γ.intVertices := by
  rw [vertexSet, extVertices_eq_empty, union_empty]

omit [IsManifold I ∞ M] in
/-- A diffeomorphism of `ℝ × M` which keeps the time is, at each time, inverted by the
slice of its inverse. -/
theorem slice_symm_slice (Φ : (ℝ × M) ≃ₜ (ℝ × M))
    (hΦ : ∀ p, (Φ p).1 = p.1) (t : ℝ) (x : M) : (Φ.symm (t, (Φ (t, x)).2)).2 = x := by
  have h : Φ (t, x) = (t, (Φ (t, x)).2) := Prod.ext (hΦ (t, x)) rfl
  rw [← h, Φ.symm_apply_apply]

omit [IsManifold I ∞ M] in
/-- The inverse of a diffeomorphism of `ℝ × M` which keeps the time keeps the time. -/
theorem symm_fst (Φ : (ℝ × M) ≃ₜ (ℝ × M))
    (hΦ : ∀ p, (Φ p).1 = p.1) (p : ℝ × M) : (Φ.symm p).1 = p.1 := by
  have := hΦ (Φ.symm p)
  rw [Φ.apply_symm_apply] at this
  exact this.symm

omit [IsManifold I ∞ M] in
/-- The time-one slice of a diffeomorphism of `ℝ × M` which keeps the time is
injective. -/
theorem slice_injective (Φ : (ℝ × M) ≃ₜ (ℝ × M))
    (hΦ : ∀ p, (Φ p).1 = p.1) (t : ℝ) : Function.Injective fun x => (Φ (t, x)).2 :=
  Function.LeftInverse.injective (g := fun y => (Φ.symm (t, y)).2) (slice_symm_slice Φ hΦ t)

/-- Every graph is carried to itself by the constant isotopy. -/
theorem isotopic_refl (Γ : Rep I M) : Rel Γ Γ :=
  ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, by simp, by simp⟩

/-- Being carried to one another by an isotopy fixing the boundary is symmetric. -/
theorem Rel.symm {Γ Γ' : Rep I M} (h : Rel Γ Γ') :
    Rel Γ' Γ := by
  obtain ⟨Φ, hΦ, h0, hb, hc, hv⟩ := h
  have hinv : ∀ S : Set M, (fun x => (Φ.symm (1, x)).2) '' ((fun x => (Φ (1, x)).2) '' S) = S := by
    intro S
    rw [image_image]
    simp_rw [slice_symm_slice Φ hΦ]
    exact image_id' S
  refine ⟨Φ.symm, symm_fst Φ hΦ, fun x => ?_, fun t x hx => ?_, ?_, ?_⟩
  · exact (congrArg Φ.symm (h0 x)).symm.trans (Φ.symm_apply_apply _)
  · exact (congrArg Φ.symm (hb t x hx)).symm.trans (Φ.symm_apply_apply _)
  · rw [← hc, hinv]
  · rw [← hv, hinv]

/-- Being carried to one another by an isotopy fixing the boundary is transitive. -/
theorem Rel.trans {Γ Γ' Γ'' : Rep I M} (h : Rel Γ Γ')
    (h' : Rel Γ' Γ'') : Rel Γ Γ'' := by
  obtain ⟨Φ, hΦ, h0, hb, hc, hv⟩ := h
  obtain ⟨Ψ, hΨ, k0, kb, kc, kv⟩ := h'
  have hcomp : ∀ x, ((Φ.trans Ψ) (1, x)).2 = (Ψ (1, (Φ (1, x)).2)).2 := by
    intro x
    have h1 : Φ (1, x) = (1, (Φ (1, x)).2) := Prod.ext (hΦ (1, x)) rfl
    change (Ψ (Φ (1, x))).2 = _
    rw [← h1]
  refine ⟨Φ.trans Ψ, fun p => ?_, fun x => ?_, fun t x hx => ?_, ?_, ?_⟩
  · change (Ψ (Φ p)).1 = p.1
    rw [hΨ, hΦ]
  · change Ψ (Φ (0, x)) = (0, x)
    rw [h0, k0]
  · change Ψ (Φ (t, x)) = (t, x)
    rw [hb t x hx, kb t x hx]
  · rw [← kc, ← hc, image_image]
    exact image_congr fun x _ => hcomp x
  · rw [← kv, ← hv, image_image]
    exact image_congr fun x _ => hcomp x

/-- Being carried to one another by an isotopy fixing the boundary is an equivalence relation
on the graphs in a manifold. -/
theorem isotopic_equivalence :
    Equivalence (Rel : Rep I M → Rep I M → Prop) :=
  ⟨isotopic_refl, Rel.symm, Rel.trans⟩

/-- An isotopy fixing the boundary does not move the external vertices. -/
theorem Rel.extVertices_eq {Γ Γ' : Rep I M}
    (h : Rel Γ Γ') :
    Γ.externalVertices = Γ'.externalVertices := by
  obtain ⟨Φ, hΦ, -, hb, hc, -⟩ := h
  have hfix : ∀ x ∈ I.boundary M, (Φ (1, x)).2 = x := fun x hx => by rw [hb 1 x hx]
  ext y
  simp only [externalVertices, mem_inter_iff]
  constructor
  · rintro ⟨hy, hyb⟩
    exact ⟨hc ▸ ⟨y, hy, hfix y hyb⟩, hyb⟩
  · rintro ⟨hy, hyb⟩
    rw [← hc] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have : x = y := slice_injective Φ hΦ 1 (hxy.trans (hfix y hyb).symm)
    exact ⟨this ▸ hx, hyb⟩

/-- Graphs carried to one another by an isotopy have the same number of internal vertices. -/
theorem Rel.ncard_intVertices_eq {Γ Γ' : Rep I M}
    (h : Rel Γ Γ') :
    Γ.intVertices.ncard = Γ'.intVertices.ncard := by
  obtain ⟨Φ, hΦ, -, -, -, hv⟩ := h
  rw [← hv, ncard_image_of_injective _ (slice_injective Φ hΦ 1)]

end Rep

open Rep in
/-- Two subspaces represent the same graph exactly when an isotopy fixing the boundary carries
one to the other. -/
theorem mk_eq_mk_iff {Γ Γ' : Rep I M} : mk Γ = mk Γ' ↔ Rel Γ Γ' :=
  show Quot.mk _ Γ = Quot.mk _ Γ' ↔ _ from Quot.eq.trans isotopic_equivalence.eqvGen_iff

/-- Every graph is represented by a subspace with its internal vertices. -/
theorem exists_mk (c : SmoothManifoldGraph I M) : ∃ Γ, mk Γ = c :=
  Quot.exists_rep c

/-- The external vertices and the number of internal vertices depend only on the graph, not on
the subspace representing it. -/
theorem externalVertices_eq_of_mk_eq {Γ Γ' : Rep I M} (h : mk Γ = mk Γ') :
    Γ.externalVertices = Γ'.externalVertices ∧ Γ.intVertices.ncard = Γ'.intVertices.ncard :=
  ⟨(mk_eq_mk_iff.1 h).extVertices_eq, (mk_eq_mk_iff.1 h).ncard_intVertices_eq⟩

/-- A smooth isotopy is an isotopy: two subspaces which a diffeomorphism of `ℝ × M` keeping the
time, the identity at time `0` and on the boundary at all times, carries to one another at time
`1` represent the same graph. -/
theorem mk_eq_mk_of_diffeomorph {Γ Γ' : Rep I M}
    (Φ : (ℝ × M) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M))
    (hΦ : ∀ p, (Φ p).1 = p.1) (h0 : ∀ x, Φ (0, x) = (0, x))
    (hb : ∀ t, ∀ x ∈ I.boundary M, Φ (t, x) = (t, x))
    (hc : (fun x ↦ (Φ (1, x)).2) '' Γ.carrier = Γ'.carrier)
    (hv : (fun x ↦ (Φ (1, x)).2) '' Γ.intVertices = Γ'.intVertices) : mk Γ = mk Γ' :=
  mk_eq_mk_iff.2 ⟨Φ.toHomeomorph, hΦ, h0, hb, hc, hv⟩

end General

section Line

open Manifold Manifold.RealLine Rep

/-- The unit segment of the real line, with its two ends as internal vertices, is a graph. -/
theorem exists_carrier_Icc_intVertices_ends :
    ∃ Γ : Rep 𝓘(ℝ, ℝ) ℝ, Γ.carrier = Icc 0 1 ∧ Γ.intVertices = {0, 1} :=
  ⟨segment 0 1 zero_lt_one, rfl, rfl⟩

/-- The graphs of the real line used below, written out: a point, a segment with its two ends, a
segment with a point on its left, and a segment with a point on its right; every point named is
an internal vertex. -/
theorem carrier_line (a b c : ℝ) (hbc : b < c) :
    ((point a).carrier = {a} ∧ (point a).intVertices = {a}) ∧
      ((segment b c hbc).carrier = Icc b c ∧ (segment b c hbc).intVertices = {b, c}) ∧
      (pointSegment.carrier = Icc 1 2 ∪ {0} ∧ pointSegment.intVertices = {1, 2} ∪ {0}) ∧
      segmentPoint.carrier = Icc (-2) (-1) ∪ {0} ∧ segmentPoint.intVertices = {-2, -1} ∪ {0} :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- The single vertex of the one-point graph has valency zero. -/
theorem valency_point (a : ℝ) : (point a).valencyAt a = 0 :=
  valency_eq_of_hasStarAt _ (hasStarAt_zero self_mem_nhdsWithin)

/-- The two ends of a segment are vertices of valency one. -/
theorem valency_segment_ends {a b : ℝ} (hab : a < b) :
    (segment a b hab).valencyAt a = 1 ∧ (segment a b hab).valencyAt b = 1 :=
  ⟨valency_eq_of_hasStarAt _ (hasStarAt_segment_left hab),
    valency_eq_of_hasStarAt _ (hasStarAt_segment_right hab)⟩

/-- A point inside a segment has valency two: the segment passes through it. -/
theorem valency_segment_of_mem_Ioo {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) :
    (segment a b hab).valencyAt x = 2 := by
  have hc : 0 < min (x - a) (b - x) / 2 := by
    have := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
    linarith
  have h1 := min_le_left (x - a) (b - x)
  have h2 := min_le_right (x - a) (b - x)
  refine valency_eq_of_hasStarAt _ (hasStarAt_two_line hc ?_ ?_)
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
  · rintro y ⟨⟨hy1, hy2⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, fun h => by rcases h with rfl | rfl <;> linarith⟩

/-- The vertices of a segment are its two ends, and it has no external vertices. -/
theorem vertices_segment {a b : ℝ} (hab : a < b) :
    (segment a b hab).vertexSet = {a, b} ∧ (segment a b hab).externalVertices = ∅ :=
  ⟨vertices_eq_intVertices _, extVertices_eq_empty _⟩

/-- A segment of the real line whose ends are not declared vertices is not a graph: the real line
has no boundary, so the graph without its vertices would have to pass through its ends. -/
theorem not_exists_carrier_Icc_intVertices_empty :
    ¬ ∃ Γ : Rep 𝓘(ℝ, ℝ) ℝ, Γ.carrier = Icc 0 1 ∧ Γ.intVertices = ∅ := by
  rintro ⟨Γ, hc, hv⟩
  have h0 : (0 : ℝ) ∈ Γ.carrier \ Γ.intVertices := by
    rw [hc, hv]
    exact ⟨⟨le_rfl, zero_le_one⟩, notMem_empty _⟩
  have h := Γ.isCurveAt_of_notMem_boundary 0 h0 (by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact notMem_empty _)
  rw [hc, hv] at h
  exact not_isCurveAt_of_subset_Ici (fun y hy => hy.1.1) h

/-- A segment with its midpoint declared a vertex is not a graph: the midpoint would be
2-valent. -/
theorem not_exists_carrier_Icc_intVertices_midpoint :
    ¬ ∃ Γ : Rep 𝓘(ℝ, ℝ) ℝ, Γ.carrier = Icc 0 1 ∧ Γ.intVertices = {0, 1 / 2, 1} := by
  rintro ⟨Γ, hc, hv⟩
  refine Γ.not_hasStarAt_two (1 / 2) (by rw [hv]; simp) ?_
  rw [hc, hv]
  refine hasStarAt_two_line (c := 1 / 4) (by norm_num) ?_ ?_
  · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  · rintro y ⟨⟨hy1, hy2⟩, hy⟩
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro (rfl | rfl | rfl)
    · norm_num at hy1
    · exact hy rfl
    · norm_num at hy2

/-- A point off the graph cannot be declared an internal vertex. -/
theorem not_exists_intVertices_off_carrier :
    ¬ ∃ Γ : Rep 𝓘(ℝ, ℝ) ℝ, Γ.carrier = {0} ∧ Γ.intVertices = {0, 1} := by
  rintro ⟨Γ, hc, hv⟩
  have h1 : (1 : ℝ) ∈ Γ.carrier := (Γ.intVertices_subset (by rw [hv]; simp)).1
  rw [hc] at h1
  simp at h1

/-- The whole real line is not the carrier of a graph: a graph is compact. -/
theorem not_exists_carrier_univ : ¬ ∃ Γ : Rep 𝓘(ℝ, ℝ) ℝ, Γ.carrier = univ := by
  rintro ⟨Γ, hc⟩
  exact noncompact_univ ℝ (hc ▸ Γ.isCompact_carrier)

/-- Any two one-point graphs of the real line are carried to one another by an isotopy: the
translations. -/
theorem isotopic_point (a b : ℝ) : Rel (point a) (point b) := by
  refine ⟨(shear (b - a)).toHomeomorph, fun p => rfl, fun x => by simp [shear_apply],
    fun t x hx => ?_, ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · simp [shear_apply, point, carrier]
  · simp [shear_apply, point, intVertices]

/-- A segment of the real line is carried to each of its translates by an isotopy. -/
theorem isotopic_segment_add {a b : ℝ} (hab : a < b) (c : ℝ) :
    Rel (segment a b hab) (segment (a + c) (b + c) (by linarith)) := by
  refine ⟨(shear c).toHomeomorph, fun p => rfl, fun x => by simp [shear_apply],
    fun t x hx => ?_, ?_, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · simp [shear_apply, Rep.segment, carrier]
  · change (fun x : ℝ => x + 1 * c) '' {a, b} = {a + c, b + c}
    rw [image_pair, one_mul]

/-- A one-point graph is not carried to a segment by any isotopy: a segment has two internal
vertices. -/
theorem not_isotopic_point_segment (a : ℝ) {b c : ℝ} (hbc : b < c) :
    ¬ Rel (point a) (segment b c hbc) := fun h => by
  have := h.ncard_intVertices_eq
  simp [point, Rep.segment, intVertices, ncard_pair hbc.ne] at this

/-- All the one-point graphs of the real line have the same class up to isotopy, and so have a
segment and each of its translates. -/
theorem mk_point_eq_and_mk_segment_eq (a b c : ℝ) (hab : a < b) :
    mk (point a) = mk (point b) ∧
      mk (segment a b hab) = mk (segment (a + c) (b + c) (by linarith)) :=
  ⟨mk_eq_mk_iff.2 (isotopic_point a b),
    mk_eq_mk_iff.2 (isotopic_segment_add hab c)⟩

/-- A one-point graph and a segment of the real line have different classes up to isotopy. -/
theorem mk_point_ne_mk_segment (a : ℝ) {b c : ℝ} (hbc : b < c) :
    mk (point a) ≠ mk (segment b c hbc) := fun h =>
  not_isotopic_point_segment a hbc (mk_eq_mk_iff.1 h)

/-- The point with a segment on its right and the segment with a point on its right are mirror
images: the reflection `x ↦ -x`, a homeomorphism of the real line, carries the first onto the
second, vertices onto vertices. -/
theorem image_neg_pointSegment :
    (fun x : ℝ => -x) '' pointSegment.carrier = segmentPoint.carrier ∧
      (fun x : ℝ => -x) '' pointSegment.intVertices = segmentPoint.intVertices := by
  constructor
  · change (fun x : ℝ => -x) '' (Icc 1 2 ∪ {0}) = Icc (-2) (-1) ∪ {0}
    rw [image_union, image_singleton, neg_zero, image_neg_Icc]
  · change (fun x : ℝ => -x) '' ({1, 2} ∪ {0}) = {-2, -1} ∪ {0}
    rw [image_union, image_singleton, neg_zero, image_pair, pair_comm]

/-- An isotopy is more than a homeomorphism: the point with a segment on its right is not carried
to its mirror image, the segment with a point on its right, by any isotopy of the real line,
because an isotopy of the line is through increasing maps. -/
theorem not_isotopic_pointSegment_segmentPoint : ¬ Rel pointSegment segmentPoint := by
  rintro ⟨Φ, h1, h0, -, hc, -⟩
  have hmono : ∀ x y : ℝ, x < y → (Φ (1, x)).2 < (Φ (1, y)).2 := fun x y hxy =>
    Φ.strictMono_snd_of_fst_eq h1 h0 1 hxy
  have hcont : Continuous fun x : ℝ => (Φ (1, x)).2 := by fun_prop
  replace hc : (fun x : ℝ => (Φ (1, x)).2) '' (Icc 1 2 ∪ {0}) = Icc (-2) (-1) ∪ {0} := hc
  have hmem : ∀ x ∈ Icc (1 : ℝ) 2 ∪ {0}, (Φ (1, x)).2 ∈ Icc (-2 : ℝ) (-1) ∪ {0} := fun x hx =>
    hc ▸ mem_image_of_mem (fun x : ℝ => (Φ (1, x)).2) hx
  have h2 : (Φ (1, 2)).2 ≤ -1 := by
    rcases hmem 2 (Or.inl ⟨one_le_two, le_rfl⟩) with h | h
    · exact h.2
    · rw [mem_singleton_iff] at h
      have h1' : (Φ (1, 1)).2 ≤ -1 := by
        rcases hmem 1 (Or.inl ⟨le_rfl, one_le_two⟩) with h' | h'
        · exact h'.2
        · rw [mem_singleton_iff] at h'
          linarith [hmono 1 2 one_lt_two]
      obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc one_le_two hcont.continuousOn
        (show (-(1 / 2) : ℝ) ∈ Icc (Φ (1, 1)).2 (Φ (1, 2)).2 from
          ⟨by linarith, by rw [h]; norm_num⟩)
      have := hmem x (Or.inl hx)
      rw [show (Φ (1, x)).2 = -(1 / 2) from hxv] at this
      norm_num at this
  obtain ⟨s, hs, hs0⟩ : (0 : ℝ) ∈ (fun x : ℝ => (Φ (1, x)).2) '' (Icc (1 : ℝ) 2 ∪ {0}) :=
    hc ▸ Or.inr rfl
  have hs2 : s ≤ 2 := by
    rcases hs with h | h
    · exact h.2
    · rw [mem_singleton_iff.1 h]
      norm_num
  have hs0' : (Φ (1, s)).2 = 0 := hs0
  rcases hs2.lt_or_eq with h | h
  · linarith [hmono s 2 h]
  · rw [h] at hs0'
    linarith

/-- A graph of the real line and its mirror image can be different graphs. -/
theorem mk_pointSegment_ne_mk_segmentPoint : mk pointSegment ≠ mk segmentPoint := fun h =>
  not_isotopic_pointSegment_segmentPoint (mk_eq_mk_iff.1 h)

end Line

section Strip

open Manifold Manifold.Strip Rep

/-- A vertical line of the strip `ℝ × [0, 1]`, with no internal vertex, is a graph. -/
theorem isRep_vline (a : ℝ) :
    IsRep (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (({a} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1))) ∅ := by
  refine ⟨isCompact_singleton.prod isCompact_univ, empty_subset _, fun x hx hxb => ?_,
    fun x hx hxb => ?_, isClosed_empty, subsingleton_empty.isDiscrete, fun v hv => hv.elim,
    fun v hv => hv.elim⟩
  · rw [sdiff_empty] at hx ⊢
    exact isCurveAt_vline_of_notMem_boundary a x hx hxb
  · rw [sdiff_empty] at hx ⊢
    exact isCurveAt_vline_of_mem_boundary a x hx hxb

/-- The graph in the strip `ℝ × [0, 1]` formed by the vertical line at abscissa `a`: a single edge
from the lower to the upper boundary line, with no internal vertex. -/
noncomputable def vline (a : ℝ) : Rep (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1) :=
  ⟨({a} ×ˢ univ, ∅), isRep_vline a⟩

/-- A vertical line of the strip, with no internal vertex, is a graph: its two ends lie on the
boundary of the strip. -/
theorem exists_carrier_vline :
    ∃ Γ : Rep (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1),
      Γ.carrier = {0} ×ˢ univ ∧ Γ.intVertices = ∅ :=
  ⟨vline 0, rfl, rfl⟩

/-- The external vertices of a vertical line of the strip are its two ends, on the two boundary
lines; they are all its vertices. -/
theorem vertices_vline (a : ℝ) :
    (vline a).externalVertices = {(a, ⟨0, le_rfl, zero_le_one⟩), (a, ⟨1, zero_le_one, le_rfl⟩)} ∧
      (vline a).vertexSet = (vline a).externalVertices :=
  ⟨vline_inter_boundary a, by simp [vertexSet, vline, intVertices]⟩

/-- A vertex on the boundary is not an internal vertex: the point `(0, 0)` of the lower boundary
line of the strip, declared an internal vertex, is not a graph. -/
theorem not_exists_intVertices_on_boundary :
    ¬ ∃ Γ : Rep (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1),
      Γ.carrier = {(0, ⟨0, le_rfl, zero_le_one⟩)} ∧
        Γ.intVertices = {(0, ⟨0, le_rfl, zero_le_one⟩)} := by
  rintro ⟨Γ, -, hv⟩
  have h := (Γ.intVertices_subset (hv ▸ mem_singleton _ :
    ((0 : ℝ), (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) ∈ Γ.intVertices)).2
  exact h ((mem_boundary_iff _).2 (Or.inl rfl))

/-- Two different vertical lines of the strip are not carried to one another by an isotopy which
is the identity on the boundary: their ends differ. -/
theorem not_isotopic_vline : ¬ Rel (vline 0) (vline 1) := fun h => by
  have h1 := h.extVertices_eq
  rw [(vertices_vline 0).1, (vertices_vline 1).1] at h1
  have h2 : ((0 : ℝ), (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)) ∈
      ({(1, ⟨0, le_rfl, zero_le_one⟩), (1, ⟨1, zero_le_one, le_rfl⟩)} :
        Set (ℝ × Icc (0 : ℝ) 1)) := h1 ▸ mem_insert _ _
  simp at h2

/-- Two different vertical lines of the strip have different classes up to isotopy: an isotopy
which is the identity on the boundary cannot move their ends. -/
theorem mk_vline_ne : mk (vline 0) ≠ mk (vline 1) := fun h =>
  not_isotopic_vline (mk_eq_mk_iff.1 h)

end Strip

section Parametrised

open Rep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] in
/-- In a Hausdorff manifold, the support of a graph given with parametrised edges and loops, with
its vertices off the boundary of the manifold as internal vertices, is a graph. -/
theorem isRep_ofManifoldGraph (Γ : ManifoldGraph I M) :
    IsRep I Γ.support (Γ.V \ I.boundary M) :=
  ⟨Γ.isCompact_support, fun _ hx => ⟨Γ.mem_support_iff.2 (Or.inl hx.1), hx.2⟩,
    fun _ hx hb => Γ.isCurveAt_of_notMem hx.1 fun hV => hx.2 ⟨hV, hb⟩,
    fun _ hx hb => Γ.isCurveAt_of_mem_boundary (Γ.mem_V_of_mem_boundary hx.1 hb) hb,
    (Γ.finite_V.subset sdiff_subset).isClosed, (Γ.finite_V.subset sdiff_subset).isDiscrete,
    fun _ hv => ⟨_, Γ.hasStarAt_valence hv.1⟩,
    fun v hv h2 => Γ.valence_ne_two v hv.1 ((Γ.hasStarAt_valence hv.1).unique h2)⟩

/-- The graph traced out in a Hausdorff manifold by a graph given with parametrised edges and
loops: its carrier is the support, and its internal vertices are the vertices off the boundary of
the manifold. -/
noncomputable def ofManifoldGraph (Γ : ManifoldGraph I M) : Rep I M :=
  ⟨(Γ.support, Γ.V \ I.boundary M), isRep_ofManifoldGraph Γ⟩

/-- At each vertex of a parametrised graph, the valency in the graph which it traces out is the
number of ends of edges at the vertex. -/
theorem valency_ofManifoldGraph (Γ : ManifoldGraph I M) {v : M} (hv : v ∈ Γ.V) :
    (ofManifoldGraph Γ).valencyAt v = Γ.valence v :=
  valency_eq_of_hasStarAt _ (Γ.hasStarAt_valence hv)

/-- The external vertices of the graph traced out by a parametrised graph are the vertices of the
parametrised graph on the boundary of the manifold. -/
theorem extVertices_ofManifoldGraph (Γ : ManifoldGraph I M) :
    (ofManifoldGraph Γ).externalVertices = Γ.extVertices := by
  ext x
  exact ⟨fun h => ⟨Γ.mem_V_of_mem_boundary h.1 h.2, h.2⟩,
    fun h => ⟨Γ.mem_support_iff.2 (Or.inl h.1), h.2⟩⟩

/-- The vertices of the graph traced out by a parametrised graph are the vertices of the
parametrised graph. -/
theorem vertices_ofManifoldGraph (Γ : ManifoldGraph I M) : (ofManifoldGraph Γ).vertexSet = Γ.V := by
  rw [vertexSet, extVertices_ofManifoldGraph]
  exact sdiff_union_inter _ _

end Parametrised

section Tee

open Manifold Manifold.Strip ManifoldGraph Rep

/-- The tee in the strip `ℝ × [0, 1]`: the vertical line of abscissa `0` together with the
horizontal segment from its middle point `(0, 1/2)` to the point `(1, 1/2)`. Its vertices are the
middle point, the two ends of the line on the boundary of the strip, and the end `(1, 1/2)` of
the segment. -/
noncomputable def tee : Rep (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Icc (0 : ℝ) 1) :=
  ofManifoldGraph teeGraph

/-- The four vertices of the tee, written out. -/
theorem teeVtx_eq :
    teeVtx 0 = (0, ⟨1 / 2, by norm_num, by norm_num⟩) ∧ teeVtx 1 = (0, ⟨1, zero_le_one, le_rfl⟩) ∧
      teeVtx 2 = (0, ⟨0, le_rfl, zero_le_one⟩) ∧
      teeVtx 3 = (1, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (show teeVtx 0 = stripPt 0 (1 / 2) by simp [teeVtx, teeVtxX, teeVtxY]).trans
      (stripPt_eq _)
  · exact (show teeVtx 1 = stripPt 0 1 by simp [teeVtx, teeVtxX, teeVtxY]).trans (stripPt_eq _)
  · exact (show teeVtx 2 = stripPt 0 0 by simp [teeVtx, teeVtxX, teeVtxY]).trans (stripPt_eq _)
  · exact (show teeVtx 3 = stripPt 1 (1 / 2) by simp [teeVtx, teeVtxX, teeVtxY]).trans
      (stripPt_eq _)

/-- The points of the tee: the vertical line of abscissa `0` and the horizontal segment from
`(0, 1/2)` to `(1, 1/2)`. -/
theorem carrier_tee :
    tee.carrier = ({0} : Set ℝ) ×ˢ (univ : Set (Icc (0 : ℝ) 1)) ∪
      (fun t : ℝ => (t, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))) '' Icc 0 1 := by
  have h2 : ∀ t : ℝ, teeEdge 2 t = (t, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    fun t => (show teeEdge 2 t = stripPt t (1 / 2) by simp [teeEdge, teeX, teeY]).trans
      (stripPt_eq _)
  ext x
  change x ∈ teeGraph.support ↔ _
  rw [mem_support_teeGraph]
  constructor
  · rintro (⟨k, rfl⟩ | ⟨i, t, ht, rfl⟩)
    · fin_cases k
      · exact Or.inl ⟨by simp [teeVtx, stripPt, teeVtxX], mem_univ _⟩
      · exact Or.inl ⟨by simp [teeVtx, stripPt, teeVtxX], mem_univ _⟩
      · exact Or.inl ⟨by simp [teeVtx, stripPt, teeVtxX], mem_univ _⟩
      · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, teeVtx_eq.2.2.2.symm⟩
    · fin_cases i
      · exact Or.inl ⟨by simp [teeEdge, stripPt, teeX], mem_univ _⟩
      · exact Or.inl ⟨by simp [teeEdge, stripPt, teeX], mem_univ _⟩
      · exact Or.inr ⟨t, ht, (h2 t).symm⟩
  · rintro (⟨hx, -⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨x1, y⟩ := x
      obtain rfl : x1 = 0 := hx
      have e : stripPt 0 (y : ℝ) = (0, y) := Prod.ext rfl (projIcc_val zero_le_one y)
      refine Or.inr ?_
      rcases le_total (1 / 2 : ℝ) y with h | h
      · refine ⟨0, 2 * y - 1, ⟨by linarith, by linarith [y.2.2]⟩, ?_⟩
        rw [← e]
        change stripPt _ _ = _
        congr 1
        simp only [teeY, Matrix.cons_val_zero]
        ring
      · refine ⟨1, 1 - 2 * y, ⟨by linarith, by linarith [y.2.1]⟩, ?_⟩
        rw [← e]
        change stripPt _ _ = _
        congr 1
        simp only [teeY, Matrix.cons_val_one, Matrix.cons_val_zero]
        ring
    · exact Or.inr ⟨2, t, ht, h2 t⟩

/-- The tee has a vertex of valency three at its middle point, and its three ends, two of them on
the boundary of the strip, have valency one. -/
theorem valency_tee :
    tee.valencyAt (0, ⟨1 / 2, by norm_num, by norm_num⟩) = 3 ∧
      tee.valencyAt (0, ⟨1, zero_le_one, le_rfl⟩) = 1 ∧
      tee.valencyAt (0, ⟨0, le_rfl, zero_le_one⟩) = 1 ∧
      tee.valencyAt (1, ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
  have key : ∀ k : Fin 4, tee.valencyAt (teeVtx k) = ![3, 1, 1, 1] k := fun k =>
    (valency_ofManifoldGraph _ (mem_range_self k)).trans (valence_teeGraph k)
  obtain ⟨h0, h1, h2, h3⟩ := teeVtx_eq
  exact ⟨h0 ▸ key 0, h1 ▸ key 1, h2 ▸ key 2, h3 ▸ key 3⟩

/-- The external vertices of the tee are the two ends of its vertical line, on the boundary of
the strip, and its internal vertices are its middle point and the end of its horizontal leg. -/
theorem vertices_tee :
    tee.externalVertices = {(0, ⟨1, zero_le_one, le_rfl⟩), (0, ⟨0, le_rfl, zero_le_one⟩)} ∧
      tee.intVertices =
        {(0, ⟨1 / 2, by norm_num, by norm_num⟩), (1, ⟨1 / 2, by norm_num, by norm_num⟩)} := by
  obtain ⟨h0, h1, h2, h3⟩ := teeVtx_eq
  refine ⟨by rw [← h1, ← h2]; exact (extVertices_ofManifoldGraph _).trans extVertices_teeGraph,
    ?_⟩
  rw [← h0, ← h3]
  change range teeVtx \ _ = _
  ext x
  constructor
  · rintro ⟨⟨k, rfl⟩, hb⟩
    have hk := fun h => hb ((stripPt_mem_boundary_iff (teeVtxY_mem k)).2 h)
    fin_cases k <;> simp [teeVtxY] at hk ⊢
  · rintro (rfl | rfl)
    · exact ⟨mem_range_self _, fun hb => by
        have := (stripPt_mem_boundary_iff (teeVtxY_mem 0)).1 hb
        simp [teeVtxY] at this⟩
    · exact ⟨mem_range_self _, fun hb => by
        have := (stripPt_mem_boundary_iff (teeVtxY_mem 3)).1 hb
        simp [teeVtxY] at this⟩

/-- The tee is not the same graph as a vertical line of the strip: it has internal vertices. -/
theorem mk_tee_ne_mk_vline (a : ℝ) : mk tee ≠ mk (vline a) := fun h => by
  have h1 := (mk_eq_mk_iff.1 h).ncard_intVertices_eq
  rw [vertices_tee.2, show (vline a).intVertices = ∅ from rfl, ncard_empty, ncard_pair] at h1
  · exact absurd h1 (by decide)
  · simp

end Tee

section Kink

open ManifoldGraph.KinkModel Rep

/-- The kink in the plane traces out a graph whose double point `0` has valency four and whose
two ends `-3` and `3` have valency one. -/
theorem valency_kink :
    (ofManifoldGraph kinkGraph.toManifoldGraph).valencyAt 0 = 4 ∧
      (ofManifoldGraph kinkGraph.toManifoldGraph).valencyAt (-3) = 1 ∧
      (ofManifoldGraph kinkGraph.toManifoldGraph).valencyAt 3 = 1 := by
  have key : ∀ k : Fin 3, (ofManifoldGraph kinkGraph.toManifoldGraph).valencyAt (kinkVtx k) =
      Fintype.card {p : Fin 3 × Bool // kinkEndIdx p = k} := fun k => by
    rw [valency_ofManifoldGraph _ (mem_range_self k)]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun p => kinkEnd_eq_iff p k)).trans
      Nat.card_eq_fintype_card
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  simp only [kinkVtx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [Fintype.card_subtype] at h0 h1 h2
  exact ⟨h1.trans (by decide), h0.trans (by decide), h2.trans (by decide)⟩

end Kink

section Tripod

open Complex ManifoldGraph Rep

/-- The ends of the legs of a tripod in the plane: one leg points up, one down to the left and
one down to the right. -/
noncomputable def yDir : Fin 3 → ℂ := ![I, -1 - I, 1 - I]

/-- The three legs of the tripod lie on distinct rays from the origin. -/
theorem distinctRays_yDir : DistinctRays yDir := by
  refine DistinctRays.of_cross_ne_zero (fun i => ?_) fun i j hij => ?_
  · fin_cases i <;> simp [yDir, Complex.ext_iff]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [yDir]; try norm_num)

/-- The images of the ends of the legs under the pleat with slope `1`: the leg which points up
now points up to the right, the leg down to the left now points straight down, and the leg down
to the right leans further to the right. -/
theorem pleat_one_yDir : pleat 1 ∘ yDir = ![1 + I, -I, 2 - I] := by
  funext i
  fin_cases i
  · simp [yDir, pleat, Complex.ext_iff]
  · simp [yDir, pleat, Complex.ext_iff]
  · simp [yDir, pleat, Complex.ext_iff]
    norm_num

/-- The tripod in the plane with its vertex of valency three at the origin and straight legs to
`i`, `-1 - i` and `1 - i`. -/
noncomputable def yTripod : Rep 𝓘(ℝ, ℂ) ℂ :=
  ofManifoldGraph (starGraph yDir distinctRays_yDir (by decide))

/-- The tripod in the plane with its vertex of valency three at the origin and straight legs to
`1 + i`, `-i` and `2 - i`, the images of the legs of `yTripod` under the pleat with slope `1`. -/
noncomputable def arrowTripod : Rep 𝓘(ℝ, ℂ) ℂ :=
  ofManifoldGraph (starGraph (pleat 1 ∘ yDir) (distinctRays_yDir.pleat 1) (by decide))

/-- The points of the first tripod: the origin and the points of its three straight legs; its
internal vertices are the origin and the ends of the legs. -/
theorem carrier_yTripod :
    yTripod.carrier = {x | x = 0 ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, t • yDir i = x} ∧
      yTripod.intVertices = insert 0 (range yDir) :=
  ⟨Set.ext fun _ => mem_support_starGraph _ _, by
    change insert 0 (range yDir) \ _ = _
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]⟩

/-- Both tripods have a vertex of valency three at the origin. -/
theorem valency_tripod : yTripod.valencyAt 0 = 3 ∧ arrowTripod.valencyAt 0 = 3 :=
  ⟨(valency_ofManifoldGraph _ (mem_insert _ _)).trans (valence_starGraph_zero _ _),
    (valency_ofManifoldGraph _ (mem_insert _ _)).trans (valence_starGraph_zero _ _)⟩

/-- The two tripods are carried to one another by an isotopy of the plane, through the pleats
`z ↦ z + t |Im z|`, which are not smooth along the real axis. -/
theorem isotopic_yTripod_arrowTripod : Rel yTripod arrowTripod := by
  have hslice : (fun x : ℂ => (pleatIsotopy 1 (1, x)).2) = pleat 1 := by
    funext x
    simp [pleatIsotopy_apply]
  refine ⟨pleatIsotopy 1, fun p => rfl, fun x => ?_, fun t x hx => ?_, ?_, ?_⟩
  · simp [pleatIsotopy_apply, pleat_zero]
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · rw [hslice]
    exact image_pleat_support_starGraph _ _ 1
  · rw [hslice]
    change pleat 1 '' ((starGraph yDir _ _).V \ _) = (starGraph (pleat 1 ∘ yDir) _ _).V \ _
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty, sdiff_empty]
    exact image_pleat_V_starGraph _ _ 1

/-- The two tripods are the same graph, although their legs leave the vertex in directions which
no linear map matches: an isotopy is free to change these directions. -/
theorem mk_yTripod_eq_mk_arrowTripod : mk yTripod = mk arrowTripod :=
  mk_eq_mk_iff.2 isotopic_yTripod_arrowTripod

/-- No linear map of the plane sends the three legs of the first tripod to positive multiples of
the three legs of the second, in any order: the legs of the first have a positive combination
equal to zero, and those of the second have none. The derivative at the vertex of a
diffeomorphism of the plane carrying the first tripod onto the second would be such a map. -/
theorem not_exists_linearMap_yDir :
    ¬ ∃ (L : ℂ →ₗ[ℝ] ℂ) (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ), (∀ i, 0 < c i) ∧
      ∀ i, L (yDir i) = c i • (pleat 1 ∘ yDir) (σ i) := by
  rintro ⟨L, σ, c, hc, hL⟩
  have hsum : (2 : ℝ) • yDir 0 + yDir 1 + yDir 2 = 0 := by
    simp [yDir, Complex.ext_iff]
    norm_num
  have h := congrArg L hsum
  rw [L.map_add, L.map_add, L.map_smul, hL, hL, hL, L.map_zero] at h
  have key : ∀ k, 0 ≤ ((pleat 1 ∘ yDir) k).re ∧ (((pleat 1 ∘ yDir) k).re = 0 → k = 1) := by
    rw [pleat_one_yDir]
    intro k
    fin_cases k <;> simp
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
  have h0 := (key (σ 0)).1
  have h1 := (key (σ 1)).1
  have h2 := (key (σ 2)).1
  have e0 : ((pleat 1 ∘ yDir) (σ 0)).re = 0 := by
    nlinarith [hc 0, hc 1, hc 2, mul_nonneg (hc 0).le h0, mul_nonneg (hc 1).le h1,
      mul_nonneg (hc 2).le h2]
  have e1 : ((pleat 1 ∘ yDir) (σ 1)).re = 0 := by
    nlinarith [hc 0, hc 1, hc 2, mul_nonneg (hc 0).le h0, mul_nonneg (hc 1).le h1,
      mul_nonneg (hc 2).le h2]
  have := σ.injective (((key (σ 0)).2 e0).trans ((key (σ 1)).2 e1).symm)
  exact absurd this (by decide)

end Tripod

section Loop

open Complex ManifoldGraph Rep

/-- The circle of radius `r` about the origin of the plane: a graph with one loop and no vertex. -/
noncomputable def circle (r : ℝ) (hr : 0 < r) : Rep 𝓘(ℝ, ℂ) ℂ :=
  ofManifoldGraph (circleGraph r hr.ne')

/-- The circle is the set of points at distance `r` from the origin, and it has no vertex. -/
theorem carrier_circle {r : ℝ} (hr : 0 < r) :
    (circle r hr).carrier = Metric.sphere 0 r ∧ (circle r hr).vertexSet = ∅ :=
  ⟨(support_circleGraph r hr.ne').trans (by rw [abs_of_pos hr]), vertices_ofManifoldGraph _⟩

/-- The circle passes through each of its points: every point of it has valency two. -/
theorem valency_circle {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : ‖x‖ = r) :
    (circle r hr).valencyAt x = 2 := by
  refine valency_of_notMem_vertices _ ⟨?_, ?_⟩
  · rw [(carrier_circle hr).1]
    exact mem_sphere_zero_iff_norm.2 hx
  · rw [(carrier_circle hr).2]
    exact notMem_empty _

/-- Any two circles about the origin are carried to one another by an isotopy of the plane, the
dilations `z ↦ e^{ta} z`. -/
theorem isotopic_circle {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    Rel (circle r hr) (circle r' hr') := by
  have hslice : (fun x : ℂ => (dilationIsotopy (Real.log (r' / r)) (1, x)).2) =
      fun x : ℂ => (r' / r) • x := by
    funext x
    rw [dilationIsotopy_apply, one_mul, Real.exp_log (div_pos hr' hr)]
  refine ⟨dilationIsotopy (Real.log (r' / r)), fun p => rfl, fun x => ?_, fun t x hx => ?_, ?_, ?_⟩
  · simp [dilationIsotopy_apply]
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · rw [hslice, (carrier_circle hr).1, (carrier_circle hr').1,
      image_smul_sphere_zero (div_pos hr' hr), div_mul_cancel₀ _ hr.ne']
  · rw [hslice]
    change _ '' ((∅ : Set ℂ) \ _) = (∅ : Set ℂ) \ _
    simp

/-- All the circles about the origin of the plane are the same graph. -/
theorem mk_circle_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    mk (circle r hr) = mk (circle r' hr') :=
  mk_eq_mk_iff.2 (isotopic_circle hr hr')

/-- A circle and a tripod are different graphs: a circle has no vertex. -/
theorem mk_circle_ne_mk_yTripod {r : ℝ} (hr : 0 < r) : mk (circle r hr) ≠ mk yTripod := fun h => by
  have h1 := (externalVertices_eq_of_mk_eq h).2
  have h2 : (circle r hr).intVertices = ∅ := by
    change (∅ : Set ℂ) \ _ = ∅
    simp
  have h3 : (0 : ℂ) ∈ yTripod.intVertices := by
    change (0 : ℂ) ∈ insert 0 (range yDir) \ _
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    exact mem_insert _ _
  rw [h2, ncard_empty] at h1
  exact absurd h3 (by
    rw [(ncard_eq_zero yTripod.finite_intVertices).1 h1.symm]
    exact notMem_empty _)

end Loop

section Corner

open Complex Manifold Rep

/-- A subset of the plane is not a smooth curve passing through a point `p` of it at which it has
a corner: if two real linear functions on the plane with no common zero but the origin both take
near `p` their least values on the subset at `p`, then a smooth arc in the subset which is at `p`
at an inner parameter would have velocity zero there. -/
theorem not_isCurveAt_of_eventually_le {S : Set ℂ} {p : ℂ} {f g : ℂ →L[ℝ] ℝ}
    (hfg : ∀ v, f v = 0 → g v = 0 → v = 0) (h : ∀ᶠ z in 𝓝[S] p, f p ≤ f z ∧ g p ≤ g z) :
    ¬ IsCurveAt 𝓘(ℝ, ℂ) S p (Ioo (-1) 1) := by
  rintro ⟨U, -, γ, hγ0, ⟨hsm, hd, -⟩, hSU⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hdiff : HasDerivAt γ (deriv γ 0) 0 :=
    ((((contMDiffOn_iff_contDiffOn.1 hsm).differentiableOn (by simp)) 0 h0).differentiableAt
      hnhds).hasDerivAt
  have htend : Filter.Tendsto γ (𝓝 0) (𝓝[S] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ0 ▸ hdiff.continuousAt.tendsto, Filter.mem_of_superset hnhds
      fun t ht => (hSU ▸ mem_image_of_mem γ ht : γ t ∈ S ∩ U).1⟩
  have hev := htend.eventually h
  have hf : f (deriv γ 0) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (f := fun t => f (γ t))
      (hev.mono fun t ht => by simpa [hγ0] using ht.1) (f.hasFDerivAt.comp_hasDerivAt 0 hdiff)
  have hg : g (deriv γ 0) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero (f := fun t => g (γ t))
      (hev.mono fun t ht => by simpa [hγ0] using ht.2) (g.hasFDerivAt.comp_hasDerivAt 0 hdiff)
  have hz : fderiv ℝ γ 0 = 0 := by
    rw [← toSpanSingleton_deriv, hfg _ hf hg]
    simp
  refine hd 0 h0 ?_
  rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hnhds]
  exact hz

/-- A corner is not allowed inside an edge: the union of the segments from `0` to `1` and from
`0` to `i` in the complex plane, with the two ends `1` and `i` as its internal vertices, is not a
representative of a graph, because it is not a smooth curve near the corner `0`. -/
theorem not_isRep_corner :
    ¬ IsRep 𝓘(ℝ, ℂ) (segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) I) {1, I} := by
  intro h
  have hquad : segment ℝ (0 : ℂ) 1 ∪ segment ℝ (0 : ℂ) I ⊆ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} := by
    rintro z (hz | hz)
    · obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ (0 : ℂ) 1 ▸ hz : _)
      simpa using ht.1
    · obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ (0 : ℂ) I ▸ hz : _)
      simpa using ht.1
  refine not_isCurveAt_of_eventually_le (f := reCLM) (g := imCLM)
    (fun v hre him => Complex.ext hre him) ?_
    (h.2.2.1 0 ⟨Or.inl (left_mem_segment ℝ 0 1), ?_⟩ ?_)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hquad hz.1
  · simp [Complex.ext_iff]
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- Smoothness is kept by diffeomorphisms only: the unit circle about the origin of the plane is a
graph, but its image under the pleat `z ↦ z + |Im z|`, a homeomorphism of the plane which bends
the circle where it crosses the real axis, is not a representative of a graph, because it has a
corner at the point `1`. -/
theorem not_isRep_pleat_sphere : ¬ IsRep 𝓘(ℝ, ℂ) (pleat 1 '' Metric.sphere 0 1) ∅ := by
  intro h
  have h1 : (1 : ℂ) ∈ pleat 1 '' Metric.sphere (0 : ℂ) 1 := ⟨1, by simp, by simp [pleat]⟩
  refine not_isCurveAt_of_eventually_le (p := 1) (f := (2 : ℝ) • reCLM - imCLM)
    (g := (2 : ℝ) • reCLM + imCLM) (fun v hf hg => ?_) ?_ (h.2.2.1 1 ⟨h1, notMem_empty _⟩
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]))
  · simp at hf hg
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  · rw [sdiff_empty]
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (1 : ℂ) (by norm_num :
      (0 : ℝ) < 1 / 2))] with z hz
    obtain ⟨⟨u, hu, rfl⟩, hball⟩ := hz
    have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := Complex.sq_norm u
      rw [mem_sphere_zero_iff_norm.1 hu, Complex.normSq_apply] at h
      linarith
    have hd : ‖pleat 1 u - 1‖ < 1 / 2 := by simpa [dist_eq_norm] using hball
    have hre : |u.re + |u.im| - 1| < 1 / 2 :=
      lt_of_le_of_lt (by simpa [pleat] using Complex.abs_re_le_norm (pleat 1 u - 1)) hd
    have him : |u.im| < 1 / 2 :=
      lt_of_le_of_lt (by simpa [pleat] using Complex.abs_im_le_norm (pleat 1 u - 1)) hd
    have hb0 := abs_nonneg u.im
    have ha0 : 0 < u.re := by have := (abs_lt.1 hre).1; linarith
    have hbb : u.im ^ 2 = |u.im| ^ 2 := (sq_abs u.im).symm
    have h1 : 1 - u.re ≤ |u.im| ^ 2 := by nlinarith
    have h2 : |u.im| ^ 2 ≤ |u.im| / 2 := by nlinarith
    have h3 := le_abs_self u.im
    have h4 := neg_abs_le u.im
    simp only [pleat]
    constructor <;> simp <;> linarith

/-- A double point must be a vertex: the kink in the plane with only its two ends `-3` and `3`
as internal vertices, and not its double point `0`, is not a representative of a graph, because
near the double point it is a star of four arcs and not a curve. -/
theorem not_isRep_kink_ends :
    ¬ IsRep 𝓘(ℝ, ℂ) ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.support {-3, 3} := by
  intro h
  have hV0 : (0 : ℂ) ∈ ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.V := ⟨1, rfl⟩
  have hsub : ({-3, 3} : Set ℂ) ⊆
      ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.V \ 𝓘(ℝ, ℂ).boundary ℂ := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
    rintro z (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨γ, h1, h2, h3, h4⟩ :=
    ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.hasStarAt_valence hV0
  have hstar : HasStarAt 𝓘(ℝ, ℂ) ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.support
      {-3, 3} 0 (ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.valence 0) :=
    ⟨γ, h1, h2, h3, h4.trans (sdiff_subset_sdiff_right hsub)⟩
  have hcurve : HasStarAt 𝓘(ℝ, ℂ) ManifoldGraph.KinkModel.kinkGraph.toManifoldGraph.support
      {-3, 3} 0 2 :=
    IsCurveAt.hasStarAt_two (Set.toFinite _).isClosed
      (h.2.2.1 0 ⟨(ManifoldGraph.mem_support_iff _).2 (Or.inl hV0), by norm_num⟩
        (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]))
  have h24 := (hcurve.unique hstar).trans
    ((valency_ofManifoldGraph _ hV0).symm.trans valency_kink.1)
  exact absurd h24 (by decide)

end Corner

end SmoothManifoldGraph
