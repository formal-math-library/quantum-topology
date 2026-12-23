import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarShrink
import Canon.Lemmas.BordismPresentation.StringNet.Value.Invariants

/-!
# A coloured graph without one of its edges

An edge can be left out of a coloured graph, the vertices keeping their places and their other
half-edges in their order, with any new colours of the vertices.  Stars stay stars, on the legs
that are left.

## Main definitions and results

* `BordismPresentation.StringNets.eraseEdgeData`, `eraseEdgeGraph`: the graph.
* `BordismPresentation.StringNets.isStar_eraseEdgeData`: stars stay stars.
* `BordismPresentation.StringNets.occursOutside_of_affine`: agreement by affine changes of the
  parameters.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

theorem exists_map_eq {α β : Type*} [Inhabited β] {l : List α} {q : List β} (hl : l.Nodup)
    (h : q.length = l.length) : ∃ f : α → β, l.map f = q := by
  classical
  refine ⟨fun a => q.getD (l.idxOf a) default, List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_⟩
  rw [List.getElem_map, hl.idxOf_getElem]
  simp [List.getD, h₂]

/-- A part of a triplewise related list is triplewise related. -/
theorem triplewise_of_sublist {α : Type*} {p : α → α → α → Prop} {l₁ l₂ : List α}
    (hs : l₁.Sublist l₂) (h : l₂.Triplewise p) : l₁.Triplewise p := by
  induction hs with
  | slnil => exact h
  | cons _ _ ih => exact ih (List.triplewise_cons.1 h).2
  | cons_cons _ hs ih =>
    obtain ⟨h1, h2⟩ := List.triplewise_cons.1 h
    exact List.triplewise_cons.2 ⟨h1.sublist hs, ih h2⟩

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The half-edges kept when an edge is left out. -/
abbrev otherHalves {n : ℕ} (e₀ : Fin n) (L : List (Fin n × Bool)) : List (Fin n × Bool) :=
  L.filter fun a => decide (a.1 ≠ e₀)

/-- The signed colours of the half-edges kept at a vertex. -/
abbrev otherEnds (G : GraphData C S) (e₀ : Fin G.numEdges) (v : Fin G.numVertices) :
    List (C × Bool) :=
  (otherHalves e₀ (G.halfEdges v)).map fun a => (G.colour a.1, a.2)

/-- The old edge of an edge that is kept. -/
noncomputable def keptEdge {n : ℕ} (e₀ : Fin n) (j : Fin (Fintype.card {e : Fin n // e ≠ e₀})) :
    Fin n :=
  ((Fintype.equivFin _).symm j).1

/-- A kept half-edge in the numbering of the edges that are left. -/
noncomputable def keptHalf {n : ℕ} (e₀ : Fin n) (a : Fin n × Bool) :
    Option (Fin (Fintype.card {e : Fin n // e ≠ e₀}) × Bool) :=
  if h : a.1 = e₀ then none else some (Fintype.equivFin _ ⟨a.1, h⟩, a.2)

variable {n : ℕ} {e₀ : Fin n}

theorem keptEdge_injective : Injective (keptEdge e₀) :=
  Subtype.val_injective.comp (Equiv.injective _)

theorem keptEdge_ne (j : Fin (Fintype.card {e : Fin n // e ≠ e₀})) : keptEdge e₀ j ≠ e₀ :=
  ((Fintype.equivFin _).symm j).2

theorem exists_keptEdge {e : Fin n} (he : e ≠ e₀) : ∃ j, keptEdge e₀ j = e :=
  ⟨Fintype.equivFin _ ⟨e, he⟩, by simp [keptEdge]⟩

theorem map_keptHalf (L : List (Fin n × Bool)) :
    (L.filterMap (keptHalf e₀)).map (fun a => (keptEdge e₀ a.1, a.2)) = otherHalves e₀ L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases ha : a.1 = e₀
    · rw [List.filterMap_cons_none (by simp [keptHalf, ha]), ih]
      simp [otherHalves, ha]
    · rw [List.filterMap_cons_some (b := (Fintype.equivFin _ ⟨a.1, ha⟩, a.2))
        (by simp [keptHalf, ha]), List.map_cons, ih]
      simp [otherHalves, ha, keptEdge]

/-- The data of the graph without the edge `e₀`, with the colours `c` at the vertices. -/
noncomputable def eraseEdgeData (G : GraphData C S) (e₀ : Fin G.numEdges)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G e₀ v)) : GraphData C S where
  numVertices := G.numVertices
  numEdges := Fintype.card {e : Fin G.numEdges // e ≠ e₀}
  vertex := G.vertex
  edge j := G.edge (keptEdge e₀ j)
  source j := G.source (keptEdge e₀ j)
  target j := G.target (keptEdge e₀ j)
  colour j := G.colour (keptEdge e₀ j)
  halfEdges v := (G.halfEdges v).filterMap (keptHalf e₀)
  vertexColour v := c v ≫ castLine (by
    rw [otherEnds, ← map_keptHalf, List.map_map]
    rfl)

variable (G : GraphData C S) (e₀ : Fin G.numEdges) (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G e₀ v))

theorem map_eraseEdgeData_halfEdges (v : Fin G.numVertices) :
    ((eraseEdgeData G e₀ c).halfEdges v).map (fun a => (keptEdge e₀ a.1, a.2)) =
      otherHalves e₀ (G.halfEdges v) :=
  map_keptHalf (e₀ := e₀) _

theorem ends_eraseEdgeData (v : Fin G.numVertices) :
    (eraseEdgeData G e₀ c).ends v = otherEnds G e₀ v := by
  rw [otherEnds, ← map_eraseEdgeData_halfEdges G e₀ c, List.map_map]
  rfl

/-- Agreement outside a set from affine changes of the parameters. -/
theorem occursOutside_of_affine {A B : GraphData C S} {K : Set S}
    (he : ∀ e, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Icc a b, A.edge e t ∉ K) →
      ∃ e' p r, 0 < r ∧ 0 ≤ p + r * a ∧ p + r * b ≤ 1 ∧ B.colour e' = A.colour e ∧
        ∀ t ∈ Icc a b, B.edge e' (p + r * t) = A.edge e t)
    (hv : ∀ v, A.vertex v ∉ K → ∃ v', B.vertex v' = A.vertex v ∧ ∃ hl : A.ends v = B.ends v',
      A.vertexColour v ≫ castLine hl = B.vertexColour v' ∧
        ∀ (i : ℕ) a, (A.halfEdges v)[i]? = some a → ∃ a', (B.halfEdges v')[i]? = some a' ∧
          ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, r * t ≤ 1 → B.germ a' (r * t) = A.germ a t) :
    A.OccursOutside B K := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv' => ?_⟩
  · obtain ⟨e', p, r, hr, h0, h1, hc, he'⟩ := he e a b ha.1 hab hb.2 hn
    exact ⟨e', fun t => p + r * t, hc,
      fun x _ y _ hxy => by nlinarith, by fun_prop,
      fun t ht => ⟨h0.trans (by nlinarith [ht.1]), le_trans (by nlinarith [ht.2]) h1⟩, he'⟩
  · obtain ⟨v', hv'', hl, hc, hg⟩ := hv v hv'
    refine ⟨v', hv'', hl, hc, fun i a hi => ?_⟩
    obtain ⟨a', ha', r, hr, hg'⟩ := hg i a hi
    refine ⟨a', ha', min 1 (1 / r), ⟨lt_min one_pos (one_div_pos.2 hr), min_le_left _ _⟩,
      fun t => r * t, mul_zero r, (strictMono_mul_left_of_pos hr).strictMonoOn _, by fun_prop,
      fun t ht => ⟨mul_nonneg hr.le ht.1, ?_⟩, fun t ht => ?_⟩
    · have := (le_div_iff₀' hr).1 (ht.2.trans (min_le_right _ _))
      exact this
    · exact hg' t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
        ((le_div_iff₀' hr).1 (ht.2.trans (min_le_right _ _)))

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- **A star stays a star without an edge**, on the legs that are left. -/
theorem isStar_eraseEdgeData (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h) {Q : Set ℂ}
    (hQ : IsPiece Q) (e₀ : Fin G.numEdges)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₀ v)) {v : Fin G.numVertices} {m : ℂ}
    {pt : Fin G.numEdges × Bool → ℂ}
    (hs : G.toGraphData.IsStar h Q v m ((G.halfEdges v).map pt)) :
    (eraseEdgeData G.toGraphData e₀ c).IsStar h Q v m
      ((otherHalves e₀ (G.halfEdges v)).map pt) := by
  obtain ⟨hm, hfr, -, hv, hlegs, huniq, hedge⟩ := hs
  set A := eraseEdgeData G.toGraphData e₀ c
  have hmap : (A.halfEdges v).map (fun a => (keptEdge e₀ a.1, a.2)) =
      otherHalves e₀ (G.halfEdges v) := map_eraseEdgeData_halfEdges G.toGraphData e₀ c v
  have hsub : ∀ z ∈ (otherHalves e₀ (G.halfEdges v)).map pt, z ∈ (G.halfEdges v).map pt :=
    fun z hz => ((List.filter_sublist (l := G.halfEdges v)).map pt).subset hz
  refine ⟨hm, fun z hz => hfr z (hsub z hz), ?_, hv, fun i a z ha hz => ?_, huniq,
    fun j t ht hjt => ?_⟩
  · rw [List.length_map, ← hmap, List.length_map]
  · have ha' : (otherHalves e₀ (G.halfEdges v))[i]? = some (keptEdge e₀ a.1, a.2) := by
      rw [← hmap, List.getElem?_map, ha]
      rfl
    rw [List.getElem?_map, ha'] at hz
    obtain rfl : pt (keptEdge e₀ a.1, a.2) = z := Option.some.inj hz
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_filter (List.mem_of_getElem? ha'))
    obtain ⟨ψ, p0, pm, pc, pI, pg⟩ := hlegs k _ _ hk (by rw [List.getElem?_map, hk]; rfl)
    exact ⟨ψ, p0, pm, pc, pI, pg⟩
  · obtain ⟨z, hz, hzm⟩ := hedge (keptEdge e₀ j) t ht hjt
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    by_cases hx0 : x.1 ≠ e₀
    · exact ⟨pt x, List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hx0⟩), hzm⟩
    rw [not_not] at hx0
    obtain ⟨w, hw, hwt⟩ := hzm
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff_exists.1 hw
    have hwQ : ((1 - s : ℝ) : ℂ) * m + (s : ℂ) * pt x ∈ Q := hQ.segment_subset hm (hfr _ hz) hw
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hx
    obtain ⟨ψ, p0, pm, pc, pI, pg⟩ := hlegs k x (pt x) hk (by rw [List.getElem?_map, hk]; rfl)
    have hpt : G.germ x (ψ s) = G.edge (keptEdge e₀ j) t := (pg s hs).trans hwt
    obtain ⟨xe, xb⟩ := x
    have hx0 : xe = e₀ := hx0
    subst hx0
    have hT : cond xb (ψ s) (1 - ψ s) ∈ Icc (0 : ℝ) 1 := by
      cases xb
      · exact ⟨sub_nonneg.2 (pI hs).2, sub_le_self _ (pI hs).1⟩
      · exact pI hs
    by_cases hin : cond xb (ψ s) (1 - ψ s) ∈ Ioo (0 : ℝ) 1
    · exact absurd (eq_of_edge_eq G hin ht hpt).1 (keptEdge_ne (e₀ := xe) j)
    -- the point is the vertex
    have hu : ∃ u, G.edge xe (cond xb (ψ s) (1 - ψ s)) = G.vertex u := by
      rcases hT.1.eq_or_lt with h0 | h0
      · exact ⟨_, h0 ▸ G.edge_zero xe⟩
      rcases hT.2.eq_or_lt with h1 | h1
      · exact ⟨_, h1.symm ▸ G.edge_one xe⟩
      · exact absurd ⟨h0, h1⟩ hin
    obtain ⟨u, hu⟩ := hu
    obtain rfl := huniq u ⟨_, hwQ, (hwt.trans hpt.symm).trans hu⟩
    have hwm : ((1 - s : ℝ) : ℂ) * m + (s : ℂ) * pt (xe, xb) = m :=
      hd.injOn (hQ.subset hwQ) (hQ.subset (interior_subset hm))
        ((hwt.trans hpt.symm).trans (hu.trans hv))
    have hjv : G.edge (keptEdge xe j) t = G.vertex u := hpt.symm.trans hu
    obtain ⟨β, hβ⟩ : ∃ β, (keptEdge xe j, β) ∈ G.halfEdges u := by
      rcases ht.1.eq_or_lt with h0 | h0
      · refine ⟨true, (G.mem_halfEdges u _).2 (G.vertex_injective ?_)⟩
        rw [← G.edge_zero, h0, hjv]
      rcases ht.2.eq_or_lt with h1 | h1
      · refine ⟨false, (G.mem_halfEdges u _).2 (G.vertex_injective ?_)⟩
        rw [← G.edge_one, ← h1, hjv]
      · exact absurd ⟨u, hjv.symm⟩ (G.edge_mem _ t ⟨h0, h1⟩).2
    exact ⟨_, List.mem_map_of_mem (List.mem_filter.2 ⟨hβ, by simpa using keptEdge_ne (e₀ := xe) j⟩),
      m, left_mem_segment ℝ m _, hwm ▸ hwt⟩

/-- The star discs of the graph without the edge. -/
theorem exists_star_eraseEdgeData (G : ColouredGraph C σ U) (e₀ : Fin G.numEdges)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₀ v)) (v : Fin G.numVertices) :
    ∃ g : ℂ → S, IsEmbeddedDisc σ U g ∧ (eraseEdgeData G.toGraphData e₀ c).IsStar g unitSquare v
      squareCentre ((List.range ((eraseEdgeData G.toGraphData e₀ c).halfEdges v).length).map
        fun i => bottomPoint ((eraseEdgeData G.toGraphData e₀ c).halfEdges v).length i) := by
  obtain ⟨g, hg, hst⟩ := G.star v
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
    comp_def] at hst
  obtain ⟨pt, hpt⟩ := exists_map_eq (G.nodup_halfEdges v) hst.2.2.1
  rw [← hpt] at hst
  have hsub : ((otherHalves e₀ (G.halfEdges v)).map pt).Sublist ((G.halfEdges v).map pt) :=
    (List.filter_sublist (l := G.halfEdges v)).map pt
  refine exists_isStar_disc hg isPiece_unitSquare
    (isStar_eraseEdgeData G hg isPiece_unitSquare e₀ c hst) ?_ ?_
  · refine List.Nodup.sublist hsub (hpt ▸ ?_)
    refine List.Nodup.map_on (fun i _ j _ e => ?_) List.nodup_range
    have e1 := congrArg Complex.re e
    simp only at e1
    have hne : ((G.halfEdges v).length : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' hne] at e1
    exact_mod_cast add_right_cancel e1
  · exact triplewise_of_sublist hsub (isCcwList_of_isStar (G.ofSubset (subset_univ U))
      (hg.mono (subset_univ U)) (isPiece_unitSquare.interior_subset_openUnitSquare hst.1) hst)

/-- **The graph without an edge.** -/
noncomputable def eraseEdgeGraph (G : ColouredGraph C σ U) (e₀ : Fin G.numEdges)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₀ v)) : ColouredGraph C σ U where
  toGraphData := eraseEdgeData G.toGraphData e₀ c
  vertex_injective := G.vertex_injective
  vertex_mem := G.vertex_mem
  isPLPath _ := G.isPLPath _
  edge_zero _ := G.edge_zero _
  edge_one _ := G.edge_one _
  edge_injOn _ := G.edge_injOn _
  edge_mem j := G.edge_mem (keptEdge e₀ j)
  edge_disjoint j j' hne := G.edge_disjoint _ _ fun e => hne (keptEdge_injective e)
  nodup_halfEdges v := by
    refine List.Nodup.of_map (fun a => (keptEdge e₀ a.1, a.2)) ?_
    erw [map_eraseEdgeData_halfEdges]
    exact (G.nodup_halfEdges v).filter _
  mem_halfEdges v a := by
    obtain ⟨j, β⟩ := a
    have hinj : Injective fun a : Fin (Fintype.card {e // e ≠ e₀}) × Bool =>
        (keptEdge e₀ a.1, a.2) := fun x y e => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.injEq _ _ _ _ ▸ e
      exact Prod.ext (keptEdge_injective h₁) h₂
    refine (List.mem_map_of_injective hinj (a := (j, β))).symm.trans ?_
    erw [map_keptHalf]
    refine List.mem_filter.trans ((and_iff_left ?_).trans (G.mem_halfEdges v _))
    simpa using keptEdge_ne (e₀ := e₀) j
  star v := by
    simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map, comp_def]
    exact exists_star_eraseEdgeData G e₀ c v

end BordismPresentation.StringNets
