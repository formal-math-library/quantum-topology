import Canon.FockGoncharov.MarkedTrivalentGraph
import Canon.Lemmas.FockGoncharov.CircleLoop
import Canon.Lemmas.FockGoncharov.DiscDiameter
import Canon.Lemmas.FockGoncharov.DiscFold
import Canon.Lemmas.FockGoncharov.DiscTripod
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for marked trivalent graphs
-/

noncomputable section

namespace FockGoncharov

open scoped unitInterval

namespace IsMarkedTrivalentGraph

variable {S : Type*} [TopologicalSpace S] {ι : Type*} {X X' : Set S} {V : Finset S}
  {edge : ι → C(I, S)}

/-! ### Graphs drawn on a space -/

/-- An edge of a graph whose two ends are different passes once through each of its points. -/
theorem IsGraphOn.injective_edge (h : IsGraphOn V edge) {i : ι} (hi : edge i 0 ≠ edge i 1) :
    Function.Injective (edge i) := by
  intro s t hst
  by_cases hs : s ≠ 0 ∧ s ≠ 1
  · exact (h.2 i i s t hs.1 hs.2 hst).2
  by_cases ht : t ≠ 0 ∧ t ≠ 1
  · exact (h.2 i i t s ht.1 ht.2 hst.symm).2.symm
  have hs' : s = 0 ∨ s = 1 := by tauto
  have ht' : t = 0 ∨ t = 1 := by tauto
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · rfl
  · exact absurd hst hi
  · exact absurd hst.symm hi
  · rfl

/-- In a Hausdorff space an edge of a graph whose two ends are different is a closed embedding
of the unit interval: the graph is embedded in the space. -/
theorem IsGraphOn.isClosedEmbedding_edge [T2Space S] (h : IsGraphOn V edge) {i : ι}
    (hi : edge i 0 ≠ edge i 1) : Topology.IsClosedEmbedding (edge i) :=
  (edge i).continuous.isClosedEmbedding (h.injective_edge hi)

/-- Edges of a graph meet at their ends only. -/
theorem IsGraphOn.eq_or_eq_of_edge_eq (h : IsGraphOn V edge) {i j : ι} (hij : i ≠ j) {s t : I}
    (hst : edge i s = edge j t) : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  constructor
  · by_contra hs
    exact hij (h.2 i j s t (fun h0 => hs (Or.inl h0)) (fun h1 => hs (Or.inr h1)) hst).1
  · by_contra ht
    exact hij (h.2 j i t s (fun h0 => ht (Or.inl h0)) (fun h1 => ht (Or.inr h1)) hst.symm).1.symm

/-! ### General properties -/

/-- The marked points are vertices of the graph. -/
theorem subset_vertices (h : IsMarkedTrivalentGraph X V edge) : X ⊆ ↑V := by
  rw [← h.2.2.1]
  exact fun v hv => hv.1

/-- A marked trivalent graph has finitely many marked points. -/
theorem finite_marked (h : IsMarkedTrivalentGraph X V edge) : X.Finite :=
  V.finite_toSet.subset h.subset_vertices

/-- One edge ends at a marked point. -/
theorem valence_eq_one (h : IsMarkedTrivalentGraph X V edge) {v : S} (hv : v ∈ X) :
    valence edge v = 1 := by
  rw [← h.2.2.1] at hv
  exact hv.2

/-- Three edge ends lie at a vertex that is not marked. -/
theorem valence_eq_three (h : IsMarkedTrivalentGraph X V edge) {v : S} (hv : v ∈ V)
    (hX : v ∉ X) : valence edge v = 3 := by
  rcases h.2.1 v hv with h1 | h3
  · exact absurd (h.2.2.1 ▸ (⟨hv, h1⟩ : v ∈ {v | v ∈ V ∧ valence edge v = 1})) hX
  · exact h3

/-- The marked points are determined by the graph. -/
theorem marked_unique (h : IsMarkedTrivalentGraph X V edge)
    (h' : IsMarkedTrivalentGraph X' V edge) : X = X' :=
  h.2.2.1.symm.trans h'.2.2.1

/-- An edge of a marked trivalent graph passes through a vertex at its ends only. -/
theorem eq_zero_or_eq_one_of_edge_mem (h : IsMarkedTrivalentGraph X V edge) {i : ι} {t : I}
    (ht : edge i t ∈ V) : t = 0 ∨ t = 1 := by
  by_contra hne
  have hv : valence edge (edge i t) ≠ 0 := by
    rcases h.2.1 _ ht with h1 | h3 <;> omega
  obtain ⟨⟨j, b⟩, hd⟩ := Set.nonempty_of_ncard_ne_zero hv
  have hd' : edge j (cond b 1 0) = edge i t := hd
  have h2 := (h.1.2 i j t (cond b 1 0) (fun h0 => hne (Or.inl h0)) (fun h1 => hne (Or.inr h1))
    hd'.symm).2
  cases b
  · exact hne (Or.inl h2)
  · exact hne (Or.inr h2)

/-- A marked trivalent graph has finitely many edges. -/
theorem finite_edges (h : IsMarkedTrivalentGraph X V edge) : Finite ι := by
  have hfin : (Set.univ : Set (ι × Bool)).Finite := by
    have hsub : (Set.univ : Set (ι × Bool)) ⊆ ⋃ v ∈ V, {d | edgeEnd edge d = v} :=
      fun d _ =>
      Set.mem_biUnion (h.1.1 d) rfl
    refine (Set.Finite.biUnion V.finite_toSet fun v hv => ?_).subset hsub
    refine Set.finite_of_ncard_ne_zero ?_
    have h13 := h.2.1 v hv
    unfold valence at h13
    omega
  have : Finite (ι × Bool) := Set.finite_univ_iff.1 hfin
  exact Finite.of_injective (fun i : ι => (i, false)) fun i j hij => (Prod.ext_iff.1 hij).1

/-- The count of edge ends of a marked trivalent graph: the number of marked points plus three
times the number of vertices of valence three is twice the number of edges. -/
theorem ncard_marked_add_three_mul [Fintype ι] (h : IsMarkedTrivalentGraph X V edge) :
    X.ncard + 3 * {v | v ∈ V ∧ valence edge v = 3}.ncard = 2 * Fintype.card ι := by
  classical
  obtain ⟨hg, hv, hX, -⟩ := h
  have hval : ∀ v, valence edge v =
      (Finset.univ.filter fun d : ι × Bool => edgeEnd edge d = v).card := by
    intro v
    rw [valence, ← Set.ncard_coe_finset]
    congr 1
    ext d
    simp
  have hsum : ∑ v ∈ V, valence edge v = 2 * Fintype.card ι := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := edgeEnd edge)
      (s := (Finset.univ : Finset (ι × Bool))) (t := V) fun d _ => hg.1 d
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h1
    rw [Finset.sum_congr rfl fun v _ => hval v, ← h1, mul_comm]
  have h1 : X.ncard = (V.filter fun v => valence edge v = 1).card := by
    rw [← hX, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have h3 : {v | v ∈ V ∧ valence edge v = 3}.ncard =
      (V.filter fun v => valence edge v = 3).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hnot : V.filter (fun v => ¬ valence edge v = 1) = V.filter fun v => valence edge v = 3 := by
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv', hne⟩
      exact ⟨hv', (hv v hv').resolve_left hne⟩
    · rintro ⟨hv', h3'⟩
      exact ⟨hv', by omega⟩
  rw [h1, h3, ← hsum, ← Finset.sum_filter_add_sum_filter_not V (fun v => valence edge v = 1),
    hnot, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun v hv' => ((Finset.mem_filter.1 hv').2).symm
  · exact Finset.sum_congr rfl fun v hv' => by rw [(Finset.mem_filter.1 hv').2, mul_one]

/-- The space has the homotopy type of a marked trivalent graph drawn on it. -/
theorem nonempty_homotopyEquiv (h : IsMarkedTrivalentGraph X V edge) :
    Nonempty (ContinuousMap.HomotopyEquiv S (support V edge)) := by
  obtain ⟨-, -, -, r, hr, hrel⟩ := h
  have hfix : ∀ x ∈ support V edge, r x = x := fun x hx => (hrel.fst_eq_snd hx).symm
  refine ⟨⟨⟨fun x => ⟨r x, hr x⟩, r.continuous.subtype_mk _⟩,
    ⟨Subtype.val, continuous_subtype_val⟩, ?_, ?_⟩⟩
  · exact hrel.homotopic.symm
  · have he : (⟨fun x => ⟨r x, hr x⟩, r.continuous.subtype_mk _⟩ :
        C(S, support V edge)).comp ⟨Subtype.val, continuous_subtype_val⟩ =
        ContinuousMap.id (support V edge) :=
      ContinuousMap.ext fun x => Subtype.ext (hfix x x.2)
    rw [he]

/-- A marked trivalent graph drawn on a connected space is connected. -/
theorem isPreconnected_support [PreconnectedSpace S] (h : IsMarkedTrivalentGraph X V edge) :
    IsPreconnected (support V edge) := by
  obtain ⟨-, -, -, r, hr, hrel⟩ := h
  have hfix : ∀ x ∈ support V edge, r x = x := fun x hx => (hrel.fst_eq_snd hx).symm
  have himg : r '' Set.univ = support V edge := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact hr y
    · exact fun hx => ⟨x, Set.mem_univ x, hfix x hx⟩
  rw [← himg]
  exact isPreconnected_univ.image r r.continuous.continuousOn

end IsMarkedTrivalentGraph

open IsMarkedTrivalentGraph

/-! ### Stars in the closed unit disc -/

section Star

variable {ι : Type*} (d : ι → ℂ) (hd : ∀ i, ‖d i‖ = 1)

/-- The segments from the centre of the closed unit disc to distinct points of the unit circle
form a graph drawn on the disc, with the centre and these points as vertices. -/
theorem isGraphOn_star [Fintype ι] (hinj : Function.Injective d) :
    IsGraphOn (Disc.starVertices d hd) (Disc.starEdge d hd) :=
  ⟨Disc.starEdge_end_mem d hd, fun _ _ _ _ hs _ h => Disc.starEdge_eq_starEdge d hd hinj hs h⟩

/-- The valence of the centre of a star is the number of its segments. -/
theorem valence_star_centre [Fintype ι] :
    valence (Disc.starEdge d hd) Disc.centre = Fintype.card ι :=
  Disc.ncard_starEdge_end_centre d hd

/-- The valence of a vertex of a star on the unit circle is one. -/
theorem valence_star_tip (hinj : Function.Injective d) (k : ι) :
    valence (Disc.starEdge d hd) (Disc.tip d hd k) = 1 :=
  Disc.ncard_starEdge_end_tip d hd hinj k

end Star

/-! ### Examples -/

/-- Example of the source's kind. The closed unit disc with the three marked boundary points
`1`, `i`, `-1` is a hyperbolic marked surface: genus `0`, one boundary circle, cut by the marked
points into three intervals.  The three segments from the centre to the marked points form a
marked trivalent graph on it: the centre has valence three, the marked points have valence one,
and the disc retracts onto the three segments. -/
theorem isMarkedTrivalentGraph_tripod :
    IsMarkedTrivalentGraph (Set.range (Disc.tip Disc.tDir Disc.norm_tDir))
      (Disc.starVertices Disc.tDir Disc.norm_tDir) (Disc.starEdge Disc.tDir Disc.norm_tDir) := by
  have hc : valence (Disc.starEdge Disc.tDir Disc.norm_tDir) Disc.centre = 3 :=
    valence_star_centre Disc.tDir Disc.norm_tDir
  have ht := valence_star_tip Disc.tDir Disc.norm_tDir Disc.tDir_injective
  refine ⟨isGraphOn_star _ _ Disc.tDir_injective, fun v hv => ?_, ?_, Disc.tRetract,
    Disc.tRetract_mem, Disc.homotopicRel_id _ _ fun x => Disc.tRetract_eq_self⟩
  · rcases (Disc.mem_starVertices _ _).1 hv with rfl | ⟨i, rfl⟩
    · exact Or.inr hc
    · exact Or.inl (ht i)
  · ext v
    constructor
    · rintro ⟨hv, h1⟩
      rcases (Disc.mem_starVertices _ _).1 hv with rfl | ⟨i, rfl⟩
      · rw [hc] at h1
        exact absurd h1 (by norm_num)
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(Disc.mem_starVertices _ _).2 (Or.inr ⟨i, rfl⟩), ht i⟩

/-- The three marked points of the tripod are the points `1`, `i` and `-1` of the unit circle. -/
theorem isMarkedTrivalentGraph_tripod_points (i : Fin 3) :
    ‖(Disc.tip Disc.tDir Disc.norm_tDir i : ℂ)‖ = 1 ∧
      (Disc.tip Disc.tDir Disc.norm_tDir i : ℂ) = ![1, Complex.I, -1] i ∧
      IsMarkedTrivalentGraph (Set.range (Disc.tip Disc.tDir Disc.norm_tDir))
        (Disc.starVertices Disc.tDir Disc.norm_tDir) (Disc.starEdge Disc.tDir Disc.norm_tDir) :=
  ⟨Disc.norm_tDir i, rfl, isMarkedTrivalentGraph_tripod⟩

/-- Value. The tripod has one vertex of valence three, its centre; with the three marked points
and the three edges this is the count `3 + 3 * 1 = 2 * 3` of edge ends. -/
theorem ncard_trivalent_tripod :
    {v | v ∈ Disc.starVertices Disc.tDir Disc.norm_tDir ∧
      valence (Disc.starEdge Disc.tDir Disc.norm_tDir) v = 3}.ncard = 1 := by
  have h := isMarkedTrivalentGraph_tripod.ncard_marked_add_three_mul
  have h3 : (Set.range (Disc.tip Disc.tDir Disc.norm_tDir)).ncard = 3 := by
    have hinj : Function.Injective (Disc.tip Disc.tDir Disc.norm_tDir) := fun i j hij =>
      Disc.tDir_injective (congrArg Subtype.val hij)
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    simp
  rw [h3, Fintype.card_fin] at h
  omega

/-- Example outside the source's domain. The closed unit disc with the two marked boundary
points `-1` and `1` is not hyperbolic, but its real diameter, one edge between the marked points,
has the three properties of a marked trivalent graph: the conditions of the definition do not
ask the marked surface to be hyperbolic. -/
theorem isMarkedTrivalentGraph_diameter :
    IsMarkedTrivalentGraph {Disc.negOne, Disc.one} Disc.diameterVertices
      fun _ : Unit => Disc.diameterEdge := by
  refine ⟨⟨Disc.diameterEdge_end_mem,
      fun _ _ _ _ _ _ h => ⟨rfl, Disc.diameterEdge_injective h⟩⟩, fun v hv => ?_, ?_,
    Disc.reRetract, Disc.reRetract_mem_diameter,
    Disc.homotopicRel_id _ _ fun x => Disc.reRetract_eq_self_of_mem_diameter⟩
  · rcases Disc.mem_diameterVertices.1 hv with rfl | rfl
    · exact Or.inl Disc.ncard_diameterEdge_end_negOne
    · exact Or.inl Disc.ncard_diameterEdge_end_one
  · ext v
    constructor
    · rintro ⟨hv, -⟩
      exact Disc.mem_diameterVertices.1 hv
    · rintro (rfl | rfl)
      · exact ⟨Disc.mem_diameterVertices.2 (Or.inl rfl), Disc.ncard_diameterEdge_end_negOne⟩
      · exact ⟨Disc.mem_diameterVertices.2 (Or.inr rfl), Disc.ncard_diameterEdge_end_one⟩

/-! ### Non-examples -/

/-- Non-example. With a fourth marked point at `-i` the tripod is not a marked trivalent graph of
the disc: the new marked point is not a vertex of valence one. -/
theorem not_isMarkedTrivalentGraph_tripod_insert :
    ¬ IsMarkedTrivalentGraph (insert Disc.negI (Set.range (Disc.tip Disc.tDir Disc.norm_tDir)))
      (Disc.starVertices Disc.tDir Disc.norm_tDir) (Disc.starEdge Disc.tDir Disc.norm_tDir) :=
  fun h => Disc.negI_notMem_starVertices (h.subset_vertices (Set.mem_insert _ _))

/-- Non-example. The real diameter of the disc with a vertex at the centre, two segments from
the centre to the marked points `1` and `-1`, is not a marked trivalent graph: the centre has
valence two. -/
theorem not_isMarkedTrivalentGraph_star_two :
    ¬ IsMarkedTrivalentGraph (Set.range (Disc.tip Disc.pmDir Disc.norm_pmDir))
      (Disc.starVertices Disc.pmDir Disc.norm_pmDir)
      (Disc.starEdge Disc.pmDir Disc.norm_pmDir) := by
  intro h
  have hc : valence (Disc.starEdge Disc.pmDir Disc.norm_pmDir) Disc.centre = 2 :=
    valence_star_centre Disc.pmDir Disc.norm_pmDir
  rcases h.2.1 Disc.centre ((Disc.mem_starVertices _ _).2 (Or.inl rfl)) with h1 | h3 <;> omega

/-- Non-example. A path from `-1` to `1` along the diameter of the disc that turns back and
passes through `-1` a second time is not an edge of a graph drawn on the disc, although it has
the same ends and covers the same set as the diameter, which is a marked trivalent graph for
the marked points `-1` and `1`. -/
theorem not_isMarkedTrivalentGraph_folded :
    ¬ IsMarkedTrivalentGraph {Disc.negOne, Disc.one} Disc.diameterVertices
      fun _ : Unit => Disc.foldedEdge := fun h =>
  Disc.threeQuarters_ne_zero (h.1.2 () () Disc.threeQuarters 0 Disc.threeQuarters_ne_zero
    Disc.threeQuarters_ne_one (Disc.foldedEdge_threeQuarters.trans Disc.foldedEdge_zero.symm)).2

/-- Value. A loop has two ends at its vertex: the vertex of the loop going once around the
circle `ℝ / ℤ` has valence two. -/
theorem valence_circleLoop : valence (fun _ : Unit => circleLoop) (0 : UnitAddCircle) = 2 :=
  ncard_circleLoop_end

/-- Non-example. The circle with one marked point and the loop going once around it: the circle
is the graph itself, but the vertex has valence two, not one, because a loop counts twice. -/
theorem not_isMarkedTrivalentGraph_circleLoop :
    ¬ IsMarkedTrivalentGraph ({0} : Set UnitAddCircle) {0} fun _ : Unit => circleLoop := by
  intro h
  have hv := valence_circleLoop
  rcases h.2.1 0 (Finset.mem_singleton_self 0) with h1 | h3 <;> omega

/-- Non-example. A graph drawn on one part `S` of a disjoint union `S ⊔ T` is not a marked
trivalent graph of the union when `T` is not empty: the part `T` cannot be shrunk onto it.  So a
marked trivalent graph meets every component of the surface; a retraction of the surface onto
the graph is not enough. -/
theorem not_isMarkedTrivalentGraph_inl {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [Nonempty T] {ι : Type*} (X : Set S) (V : Finset S) (edge : ι → C(I, S)) :
    ¬ IsMarkedTrivalentGraph (Sum.inl '' X : Set (S ⊕ T))
      (V.map ⟨Sum.inl, Sum.inl_injective⟩)
      fun i => (⟨Sum.inl, continuous_inl⟩ : C(S, S ⊕ T)).comp (edge i) := by
  rintro ⟨-, -, -, r, hr, ⟨F⟩⟩
  obtain ⟨w⟩ := ‹Nonempty T›
  have hsupp : support (V.map ⟨Sum.inl, Sum.inl_injective⟩)
      (fun i => (⟨Sum.inl, continuous_inl⟩ : C(S, S ⊕ T)).comp (edge i)) ⊆
      Set.range Sum.inl := by
    rintro x (hx | hx)
    · obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨v, rfl⟩
    · obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨edge i t, rfl⟩
  have hclopen : IsClopen {t : I | F (t, Sum.inr w) ∈ Set.range (Sum.inr : T → S ⊕ T)} :=
    isClopen_range_inr.preimage (F.continuous.comp (Continuous.prodMk_left (Sum.inr w)))
  have h0 : (0 : I) ∈ {t : I | F (t, Sum.inr w) ∈ Set.range (Sum.inr : T → S ⊕ T)} := by
    show F (0, Sum.inr w) ∈ Set.range (Sum.inr : T → S ⊕ T)
    rw [F.apply_zero]
    exact ⟨w, rfl⟩
  have huniv := (isClopen_iff.1 hclopen).resolve_left (Set.nonempty_of_mem h0).ne_empty
  have h1 : (1 : I) ∈ {t : I | F (t, Sum.inr w) ∈ Set.range (Sum.inr : T → S ⊕ T)} :=
    huniv ▸ Set.mem_univ 1
  have h1' : F (1, Sum.inr w) ∈ Set.range (Sum.inr : T → S ⊕ T) := h1
  rw [F.apply_one] at h1'
  obtain ⟨s, hs⟩ := hsupp (hr (Sum.inr w))
  obtain ⟨t, ht⟩ := h1'
  exact Sum.inl_ne_inr (hs.trans ht.symm)

end FockGoncharov

end
