/-
Tests of drawings of a graph in the plane.
-/
import Canon.Graph.Planar.Sanity
import Canon.Lemmas.FurtherNotions.PlaneDrawing.OfPlanar
import Canon.Lemmas.FurtherNotions.PlaneDrawing.PlanarOfDrawing
import Canon.FurtherNotions.Agreement.PlaneDrawing
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Tests of drawings of a graph in the plane

* Agreement: a finite multigraph can be drawn in the plane exactly when it is planar in the
  combinatorial sense `Graph.IsPlanar`, by a rotation system with Euler's formula.
* Values: the complete graph on four vertices can be drawn, those on five or more vertices and the
  complete bipartite graphs with three or more vertices on either side cannot.
* Drawings: the vertices on the curve of an edge are its ends, two edges meet in common ends only,
  the curve of a loop is closed and that of any other edge is an arc.
* Examples: a loop drawn as a circle, an edge drawn as a segment, and two segments that cross.
* Infinite graphs: a graph without edges can be drawn exactly when it has at most as many vertices
  as the plane has points.
-/

namespace FurtherNotions.PlaneDrawingSanity

open Set

variable {α β : Type*} {G : Graph α β}

/-! ### Finite graphs -/

/-- **Agreement with rotation systems.** A finite multigraph can be drawn in the plane without
crossings exactly when it has a rotation system that satisfies Euler's formula on every
component. -/
theorem hasPlaneDrawing_iff_isPlanar (hV : G.vertexSet.Finite) (hE : G.edgeSet.Finite) :
    HasPlaneDrawing G ↔ G.IsPlanar := by
  constructor
  · rintro ⟨P⟩
    exact isPlanar_of_arcs hV hE P.injOn_point P.continuousOn_arc P.exists_isLink P.eq_of_arc_eq
      P.arc_ne_point
  · intro h
    obtain ⟨point, arc, h1, h2, h3, h4, h5⟩ := exists_arcs_of_isPlanar h
    exact ⟨⟨point, arc, h1, h2, h3, h4, h5⟩⟩

/-- The complete graph on four vertices can be drawn in the plane. -/
theorem hasPlaneDrawing_completeGraph_four :
    HasPlaneDrawing (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) :=
  (hasPlaneDrawing_iff_isPlanar (toFinite _) (toFinite _)).2 Graph.isPlanar_completeGraph_four

/-- The complete graph on five or more vertices cannot be drawn in the plane. -/
theorem not_hasPlaneDrawing_completeGraph {n : ℕ} (hn : 5 ≤ n) :
    ¬ HasPlaneDrawing (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) := fun h =>
  Graph.not_isPlanar_completeGraph hn
    ((hasPlaneDrawing_iff_isPlanar (toFinite _) (toFinite _)).1 h)

/-- Three houses cannot be joined to three wells without crossings. -/
theorem not_hasPlaneDrawing_completeBipartiteGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ¬ HasPlaneDrawing (Graph.ofSimpleGraph (completeBipartiteGraph (Fin m) (Fin n))) := fun h =>
  Graph.not_isPlanar_completeBipartiteGraph hm hn
    ((hasPlaneDrawing_iff_isPlanar (toFinite _) (toFinite _)).1 h)

/-! ### The curves of a drawing -/

/-- The parameters of a curve are its two ends and the inner ones. -/
theorem eq_or_eq_or_mem_Ioo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s = 0 ∨ s = 1 ∨ s ∈ Ioo (0 : ℝ) 1 := by
  rcases hs.1.eq_or_lt with h | h
  · exact .inl h.symm
  · exact .inr (hs.2.eq_or_lt.imp id fun h' => ⟨h, h'⟩)

/-- The vertices on the curve of an edge are the ends of the edge. -/
theorem point_mem_image_arc_iff (P : PlaneDrawing G) {e : β} (he : e ∈ G.edgeSet) {v : α}
    (hv : v ∈ G.vertexSet) : P.point v ∈ P.arc e '' Icc 0 1 ↔ G.Inc e v := by
  obtain ⟨x, y, hxy, h0, h1⟩ := P.exists_isLink e he
  constructor
  · rintro ⟨s, hs, hsv⟩
    rcases eq_or_eq_or_mem_Ioo hs with rfl | rfl | hs
    · rw [← P.injOn_point hxy.left_mem hv (h0.symm.trans hsv)]
      exact hxy.inc_left
    · rw [← P.injOn_point hxy.right_mem hv (h1.symm.trans hsv)]
      exact hxy.inc_right
    · exact absurd hsv (P.arc_ne_point e he s hs v hv)
  · rintro ⟨w, hvw⟩
    rcases hvw.left_eq_or_eq hxy with rfl | rfl
    · exact ⟨0, by simp, h0⟩
    · exact ⟨1, by simp, h1⟩

/-- Two edges meet at most in common ends. -/
theorem image_arc_inter_subset (P : PlaneDrawing G) {e f : β} (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    P.arc e '' Icc 0 1 ∩ P.arc f '' Icc 0 1 ⊆ P.point '' {v | G.Inc e v ∧ G.Inc f v} := by
  rintro _ ⟨⟨s, hs, rfl⟩, hst⟩
  have hpoint : ∃ v ∈ G.vertexSet, P.arc e s = P.point v := by
    obtain ⟨x, y, hxy, h0, h1⟩ := P.exists_isLink e he
    rcases eq_or_eq_or_mem_Ioo hs with rfl | rfl | hs
    · exact ⟨x, hxy.left_mem, h0⟩
    · exact ⟨y, hxy.right_mem, h1⟩
    · obtain ⟨t, ht, h⟩ := hst
      exact absurd (P.eq_of_arc_eq e he f hf s hs t ht h.symm).1 hef
  obtain ⟨v, hv, h⟩ := hpoint
  rw [h] at hst ⊢
  exact ⟨v, ⟨(point_mem_image_arc_iff P he hv).1 ⟨s, hs, h⟩,
    (point_mem_image_arc_iff P hf hv).1 hst⟩, rfl⟩

/-- The curve of an edge is closed exactly when the edge is a loop. -/
theorem arc_zero_eq_arc_one_iff (P : PlaneDrawing G) {e : β} {x y : α} (h : G.IsLink e x y) :
    P.arc e 0 = P.arc e 1 ↔ x = y := by
  obtain ⟨x', y', h', h0, h1⟩ := P.exists_isLink e h.edge_mem
  rw [h0, h1, P.injOn_point.eq_iff h'.left_mem h'.right_mem]
  rcases h.eq_and_eq_or_eq_and_eq h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Iff.rfl, eq_comm]

/-- The curve of an edge that is not a loop is an arc. -/
theorem injOn_arc (P : PlaneDrawing G) {e : β} {x y : α} (h : G.IsLink e x y) (hxy : x ≠ y) :
    InjOn (P.arc e) (Icc 0 1) := by
  have he := h.edge_mem
  have h01 : P.arc e 0 ≠ P.arc e 1 := fun h' => hxy ((arc_zero_eq_arc_one_iff P h).1 h')
  intro s hs t ht hst
  rcases eq_or_eq_or_mem_Ioo hs with rfl | rfl | hs'
  · rcases eq_or_eq_or_mem_Ioo ht with rfl | rfl | ht'
    · rfl
    · exact absurd hst h01
    · exact (P.eq_of_arc_eq e he e he t ht' 0 hs hst.symm).2.symm
  · rcases eq_or_eq_or_mem_Ioo ht with rfl | rfl | ht'
    · exact absurd hst.symm h01
    · rfl
    · exact (P.eq_of_arc_eq e he e he t ht' 1 hs hst.symm).2.symm
  · exact (P.eq_of_arc_eq e he e he s hs' t ht hst).2

/-! ### Examples -/

/-- A loop can be drawn as the unit circle. -/
theorem exists_planeDrawing_circle (v : α) (e : β) :
    ∃ P : PlaneDrawing (Graph.banana v v {e}), P.arc e '' Icc 0 1 = Metric.sphere 0 1 := by
  have hpi := Real.pi_pos
  have hinj : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      circleMap 0 1 (2 * Real.pi * s) = circleMap 0 1 (2 * Real.pi * t) → s = t := by
    intro s hs t ht h
    refine mul_left_cancel₀ (by positivity) (eq_of_circleMap_eq one_ne_zero ?_ h)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact mul_lt_of_lt_one_right (by positivity) (abs_lt.2 ⟨by linarith [hs.1, ht.2],
      by linarith [hs.2, ht.1]⟩)
  refine ⟨{
    point := fun _ => 1
    arc := fun _ t => circleMap 0 1 (2 * Real.pi * t)
    injOn_point := ?_
    continuousOn_arc := ?_
    exists_isLink := ?_
    eq_of_arc_eq := ?_
    arc_ne_point := ?_ }, ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) - <;> rfl
  · exact fun _ _ => ((continuous_circleMap 0 1).comp (continuous_const_mul _)).continuousOn
  · rintro _ rfl
    exact ⟨v, v, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, by simp [circleMap], by simp [circleMap]⟩
  · rintro _ rfl _ rfl s hs t ht h
    exact ⟨rfl, hinj s hs t ht h⟩
  · intro _ _ s hs _ _ h
    refine hs.1.ne' (hinj s hs 0 (by simp) (h.trans ?_))
    simp [circleMap]
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact circleMap_mem_sphere 0 zero_le_one _
    · rw [← abs_one, ← image_circleMap_Ioc] at hz
      obtain ⟨θ, hθ, rfl⟩ := hz
      refine ⟨θ / (2 * Real.pi), ⟨by have := hθ.1; positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        exact hθ.2
      · show circleMap 0 1 _ = _
        rw [mul_div_cancel₀ _ (by positivity)]

/-- An edge between two vertices can be drawn as a segment. -/
theorem exists_planeDrawing_segment {u v : α} (huv : u ≠ v) (e : β) :
    ∃ P : PlaneDrawing (Graph.banana u v {e}), P.arc e '' Icc 0 1 = Complex.ofReal '' Icc 0 1 := by
  classical
  refine ⟨{
    point := fun x => if x = u then 0 else 1
    arc := fun _ t => t
    injOn_point := ?_
    continuousOn_arc := ?_
    exists_isLink := ?_
    eq_of_arc_eq := ?_
    arc_ne_point := ?_ }, rfl⟩
  · rintro x (rfl | rfl) y (rfl | rfl) h <;> simp_all [eq_comm]
  · exact fun _ _ => Complex.continuous_ofReal.continuousOn
  · rintro _ rfl
    exact ⟨u, v, ⟨rfl, .inl ⟨rfl, rfl⟩⟩, by simp, by simp [huv.symm]⟩
  · rintro _ rfl _ rfl s hs t ht h
    exact ⟨rfl, Complex.ofReal_injective h⟩
  · intro _ _ s hs x _
    split_ifs
    · exact_mod_cast hs.1.ne'
    · exact_mod_cast hs.2.ne

/-- The two diagonals of a square are not the curves of two edges of a drawing. -/
theorem not_crossing_diagonals (P : PlaneDrawing G) {e f : β} (he : e ∈ G.edgeSet)
    (hf : f ∈ G.edgeSet) (hef : e ≠ f) :
    ¬ ((∀ t : ℝ, P.arc e t = 2 * t - 1) ∧ ∀ t : ℝ, P.arc f t = (2 * t - 1) * Complex.I) := by
  rintro ⟨h1, h2⟩
  refine hef (P.eq_of_arc_eq e he f hf (1 / 2) (by norm_num) (1 / 2) (by norm_num) ?_).1
  rw [h1, h2]
  norm_num

/-! ### Infinite graphs -/

/-- A graph without edges can be drawn exactly when its vertices can be put at different points. -/
theorem hasPlaneDrawing_noEdge_iff (V : Set α) :
    HasPlaneDrawing (Graph.noEdge V β) ↔ Nonempty (V ↪ ℂ) := by
  classical
  constructor
  · rintro ⟨P⟩
    exact ⟨⟨fun v => P.point v, fun v w h => Subtype.ext (P.injOn_point v.2 w.2 h)⟩⟩
  · rintro ⟨f⟩
    refine ⟨⟨fun v => if h : v ∈ V then f ⟨v, h⟩ else 0, fun _ => 0, fun v hv w hw h => ?_,
      nofun, nofun, nofun, nofun⟩⟩
    have hv' : v ∈ V := hv
    have hw' : w ∈ V := hw
    simp only [dif_pos hv', dif_pos hw'] at h
    exact congrArg Subtype.val (f.injective h)

end FurtherNotions.PlaneDrawingSanity
