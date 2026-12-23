import Canon.Lemmas.BordismPresentation.StringNet.Forest.Keys
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Times

/-!
# Rules for values of forests in a piece

The node of a piece with at most one vertex is that vertex with its half-edges or the empty one.
The rules of values for no graph, a star and a strand give pictures keyed by the stops of the
legs with this node.

## Main definitions and results

* `BordismPresentation.StringNets.IsNode`: the node of a piece.
* `BordismPresentation.StringNets.isForest_of_isStar`, `isForest_of_strand`: star and strand.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- The half-edges at a vertex as legs with the keys of their ends. -/
def nodeLegs (G : GraphData C S) (v : Fin G.numVertices) : List ((C × Bool) × PartKey) :=
  (G.halfEdges v).map fun a => ((G.colour a.1, a.2), Sum.inr ((a.1 : ℕ), a.2))

/-- The word of the half-edges at a vertex. -/
theorem map_fst_nodeLegs (G : GraphData C S) (v : Fin G.numVertices) :
    (nodeLegs G v).map Prod.fst = G.ends v := by
  simp [nodeLegs, Function.comp_def]

/-- The node of a piece: its vertex or the empty node. -/
inductive IsNode (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) :
    (nl : List ((C × Bool) × PartKey)) →
      (listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)) → Prop
  /-- No vertex. -/
  | empty : (∀ v, G.vertex v ∉ h '' Q) → IsNode G h Q [] (𝟙 _)
  /-- The vertex. -/
  | vertex (v : Fin G.numVertices) : G.vertex v ∈ h '' Q →
      IsNode G h Q (nodeLegs G v) (G.vertexColour v ≫ castLine (map_fst_nodeLegs G v).symm)

/-- Every piece has a node. -/
theorem exists_isNode (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) :
    ∃ nl f, IsNode G h Q nl f := by
  by_cases hv : ∃ v, G.vertex v ∈ h '' Q
  · obtain ⟨v, hv⟩ := hv
    exact ⟨_, _, .vertex v hv⟩
  · exact ⟨_, _, .empty fun v hm => hv ⟨v, hm⟩⟩

/-- The keys of a node are ends of intervals. -/
theorem IsNode.exists_inr {G : GraphData C S} {h : ℂ → S} {Q : Set ℂ}
    {nl : List ((C × Bool) × PartKey)}
    {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)} (H : IsNode G h Q nl f) :
    ∀ x ∈ nl, ∃ p, x.2 = Sum.inr p := by
  cases H with
  | empty _ => simp
  | vertex v _ =>
    intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, rfl⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {G : ColouredGraph C σ U'} {s : ℂ → Stop} {L : List (Leg C)}

/-- The keys of a node are different. -/
theorem IsNode.nodup_keys {nl : List ((C × Bool) × PartKey)}
    {f : listObj lineLetter [] ⟶ listObj lineLetter (nl.map Prod.fst)}
    (H : IsNode G.toGraphData h Q nl f) : (nl.map Prod.snd).Nodup := by
  cases H with
  | empty _ => simp
  | vertex v _ =>
    rw [nodeLegs, List.map_map]
    refine (G.nodup_halfEdges v).map fun a b e => ?_
    simp only [Function.comp, Sum.inr.injEq, Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext e.1) e.2

variable [T2Space S]

/-- The legs of a star are the keyed half-edges of its vertex. -/
theorem keyed_legs_of_isStar (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) {v : Fin G.numVertices} {m : ℂ}
    (he : G.ends v = L.map Leg.colour) (hst : G.toGraphData.IsStar h Q v m (L.map Leg.point)) :
    keyed (legStops s L) (L.map (markLeg s)) = nodeLegs G.toGraphData v := by
  have H := hasLegs_of_isStar G hd hQ he hst
  obtain ⟨hm, -, hlen, hv, hlegs, -, -⟩ := hst
  rw [List.length_map] at hlen
  refine List.ext_getElem (by simp [nodeLegs, hlen]) fun i hi hi' => ?_
  simp only [List.length_map] at hi
  have hi2 : i < (G.halfEdges v).length := hlen ▸ hi
  obtain ⟨ψ, hψ0, hψ, hψc, hψI, hg⟩ := hlegs i _ L[i].point (List.getElem?_eq_getElem hi2)
    (by simp [List.getElem?_eq_getElem hi])
  have hcol : (G.colour (G.halfEdges v)[i].1, (G.halfEdges v)[i].2) = L[i].colour := by
    have := List.getElem_of_eq he (i := i) (by simpa using hi2)
    simpa only [GraphData.ends, List.getElem_map] using this
  generalize ha : (G.halfEdges v)[i] = a at hg hcol
  obtain ⟨e, b⟩ := a
  have hqf := H.mem_frontier _ (List.getElem_mem hi)
  have h1 : G.germ (e, b) (ψ 1) = h L[i].point := by
    simpa using hg 1 (right_mem_Icc.2 zero_le_one)
  set τ := cond b (ψ 1) (1 - ψ 1) with hτdef
  have hτ : τ ∈ Icc (0 : ℝ) 1 := by
    have := hψI (right_mem_Icc.2 zero_le_one)
    cases b
    · exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
    · exact this
  have hτe : G.edge e τ = h L[i].point := h1
  have hτ' := mem_Ioo_of_edge_eq G hτ hτe (H.vertex_ne _ hqf)
  have hstop : s L[i].point = ((e : ℕ), τ) :=
    hs _ (hQ.subset (hQ.frontier_subset hqf)) e τ hτ' hτe
  -- no leg lies between the vertex and this one
  have hnone : ∀ t, ψ 0 < t → t < ψ 1 → ((e : ℕ), cond b t (1 - t)) ∉ legStops s L := by
    intro t ht0 ht1 hmem
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc zero_le_one hψc
      (show t ∈ Icc (ψ 0) (ψ 1) from ⟨ht0.le, ht1.le⟩)
    have hr1 : r ≠ 1 := fun e1 => ht1.ne (by rw [e1])
    have hr0 : r ≠ 0 := fun e1 => ht0.ne (by rw [e1])
    obtain ⟨y, hy, hys⟩ := mem_legStops.1 hmem
    have hyf := H.mem_frontier y hy
    obtain ⟨e', τ', -, he', -, hsy, -⟩ :=
      (H.isLegAt y hy).exists_stop hs (hQ.subset (hQ.frontier_subset hyf))
    rw [hsy, Prod.mk.injEq] at hys
    obtain ⟨e1, rfl⟩ := hys
    obtain rfl := Fin.ext e1
    have hz : ((1 - r : ℝ) : ℂ) * m + (r : ℝ) * L[i].point ∈ openSegment ℝ m L[i].point :=
      ⟨1 - r, r, sub_pos.2 (hr.2.lt_of_ne hr1), hr.1.lt_of_ne' hr0, by ring,
        by simp [Complex.real_smul]⟩
    have hzi := hQ.convex.openSegment_interior_closure_subset_interior hm hqf.1 hz
    have := hd.injOn (hQ.subset (hQ.frontier_subset hyf)) (hQ.subset (interior_subset hzi))
      (he'.symm.trans (hg r hr))
    exact hyf.2 (this ▸ hzi)
  simp only [keyed, nodeLegs, List.getElem_map, markLeg, ha, hstop]
  rw [← hcol]
  refine Prod.ext rfl ?_
  cases b
  · simp only [stopKey]
    rw [if_neg]
    rintro ⟨t, ht, hmem⟩
    simp only [hτdef, cond_false] at ht
    have hmemI : t ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨y, hy, hys⟩ := mem_legStops.1 hmem
      obtain ⟨e', τ', hτ'', -, -, hsy, -⟩ :=
        (H.isLegAt y hy).exists_stop hs (hQ.subset (hQ.frontier_subset (H.mem_frontier y hy)))
      rw [hsy, Prod.mk.injEq] at hys
      exact hys.2 ▸ hτ''
    refine hnone (1 - t) ?_ ?_ (by simpa using hmem)
    · rw [hψ0]; linarith [hmemI.2]
    · linarith
  · simp only [stopKey]
    rw [if_neg]
    rintro ⟨t, ht, hmem⟩
    simp only [hτdef, cond_true] at ht
    have hmemI : t ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨y, hy, hys⟩ := mem_legStops.1 hmem
      obtain ⟨e', τ', hτ'', -, -, hsy, -⟩ :=
        (H.isLegAt y hy).exists_stop hs (hQ.subset (hQ.frontier_subset (H.mem_frontier y hy)))
      rw [hsy, Prod.mk.injEq] at hys
      exact hys.2 ▸ hτ''
    refine hnone t ?_ ht (by simpa using hmem)
    rw [hψ0]; exact hmemI.1

variable [PivotalCategoryB C]

/-- **A star is its node.** -/
theorem isForest_of_isStar (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hs : IsStopMap G.toGraphData h s) {v : Fin G.numVertices} {m : ℂ}
    (he : G.ends v = L.map Leg.colour) (hst : G.toGraphData.IsStar h Q v m (L.map Leg.point)) :
    linePairing.IsForest (nodeLegs G.toGraphData v)
      (G.vertexColour v ≫ castLine (map_fst_nodeLegs G.toGraphData v).symm)
      (keyed (legStops s L) (L.map (markLeg s))) (L.map Leg.colour)
      (G.vertexColour v ≫ castLine he) := by
  refine LetterPairing.IsForest.node.congr (keyed_legs_of_isStar hd hQ hs he hst).symm
    ((map_fst_nodeLegs G.toGraphData v).trans he) ?_
  simp [castLine, castIso]

omit [T2Space S] in
/-- **A strand is a pair of legs with one key.** -/
theorem isForest_of_strand (hQ : IsPiece Q) (hs : IsStopMap G.toGraphData h s)
    {e : Fin G.numEdges} {p q : ℂ} {τ₀ τ₁ : ℝ} (hp : p ∈ Q) (hq : q ∈ Q) (h0 : G.edge e τ₀ = h p)
    (h1 : G.edge e τ₁ = h q) (hv : ∀ z ∈ Q, ∀ v, G.vertex v ≠ h z) (hlt : τ₀ < τ₁)
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hτ₁ : τ₁ ∈ Icc (0 : ℝ) 1) :
    linePairing.IsForest ([] : List ((C × Bool) × PartKey)) (𝟙 _)
      (keyed (legStops s [⟨q, (G.colour e, true)⟩, ⟨p, (G.colour e, false)⟩])
        ([⟨q, (G.colour e, true)⟩, ⟨p, (G.colour e, false)⟩].map (markLeg s)))
      [(G.colour e, true), (G.colour e, false)] (turnOn (G.colour e, true)) := by
  have hsp := hs p (hQ.subset hp) e τ₀ (mem_Ioo_of_edge_eq G hτ₀ h0 (hv p hp)) h0
  have hsq := hs q (hQ.subset hq) e τ₁ (mem_Ioo_of_edge_eq G hτ₁ h1 (hv q hq)) h1
  have hmem : ∀ r, r ∈ legStops s [(⟨q, (G.colour e, true)⟩ : Leg C), ⟨p, (G.colour e, false)⟩] ↔
      r = ((e : ℕ), τ₁) ∨ r = ((e : ℕ), τ₀) := by
    intro r
    simp [hsp, hsq]
  have hbefore : stopsBefore (legStops s [(⟨q, (G.colour e, true)⟩ : Leg C),
      ⟨p, (G.colour e, false)⟩]) ((e : ℕ), τ₁) = {τ₀} := by
    ext r
    simp only [stopsBefore, mem_ofPred_eq, hmem, Prod.mk.injEq, true_and, mem_singleton_iff]
    constructor
    · rintro ⟨hr, rfl | rfl⟩
      · exact absurd hr (lt_irrefl _)
      · rfl
    · rintro rfl
      exact ⟨hlt, .inr rfl⟩
  have key : keyed (legStops s [(⟨q, (G.colour e, true)⟩ : Leg C), ⟨p, (G.colour e, false)⟩])
      ([(⟨q, (G.colour e, true)⟩ : Leg C), ⟨p, (G.colour e, false)⟩].map (markLeg s)) =
      [((G.colour e, true), Sum.inl ((e : ℕ), τ₀)),
          ((G.colour e, false), Sum.inl ((e : ℕ), τ₀))] := by
    simp only [keyed, List.map_cons, List.map_nil, markLeg, hsp, hsq, stopKey, hbefore,
      singleton_nonempty, if_true, csSup_singleton]
    rw [if_pos ⟨τ₁, hlt, (hmem _).2 (.inl rfl)⟩]
  rw [key]
  refine ((LetterPairing.IsForest.node (P := linePairing) (nl := ([] : List ((C × Bool) × PartKey)))
    (f := 𝟙 _)).pair (G.colour e, false) (Sum.inl ((e : ℕ), τ₀))
      (L' := [opposite (G.colour e, false), (G.colour e, false)]) rfl (by simp) (by simp)).congr
        (by simp) (by simp) ?_
  simp [inWord_whole, linePairing, castLine_eq, opposite]
  rfl

end BordismPresentation.StringNets
