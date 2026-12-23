/-
The hidden faces of a Feynman diagram.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.PlacedGraphs
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace.SameDiagram

/-!
# The hidden faces of a Feynman diagram

A numbered graph with the places of its residual fields is given, up to the components of the fields
and the monomials, by the vertices of its edges and of these fields.  The integrals over a face of
all graphs with the same vertices of edges and fields are terms in Stokes' formula.  Hence the faces
where more than two vertices come together contribute zero for every Feynman diagram if, at every
point of the bulk, the graphs that collapse there contribute zero.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.sum_faceIntegral_eq_sum`: the integrals over a face as terms in
  Stokes' formula.
* `FieldTheoryResults.BVBFV.ResidualSpace.sum_bulkFaces_eq_zero`: **the hidden faces of a diagram vanish if
  they do at every point of the bulk.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Finset

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K : ℕ} {l : List (G.variables ι).Point} {τ : Fin K → V.Monomial}

/-- The edges from one vertex to another one in the list of all insertions. -/
theorem edgesBetween_eq_countP (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (a b : Fin K ⊕ Fin (boundaryCount G l)) :
    edgesBetween Γ a b = (insertionList V G τ l).countP fun h => decide (h.vertex = a) &&
      (h.field.isLeft && decide ((Γ h).map HalfEdge.vertex id = Sum.inl b)) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_insertionList.filter _)]
  refine congrArg Finset.card (Finset.ext fun h => ?_)
  simp [mem_insertionList]

end BVBFV

namespace FieldTheoryResults.BVBFV.ResidualSpace

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} (W : ResidualSpace P)
  {V : BFLikeTheory n P.M (1 : ι → ℤ)} {k : ℕ} {l : List (W.fields ι).Point}
  {Γ : FeynmanGraph V k (boundaryWord l)}

/-- The two readings of the vertex of a half-edge. -/
theorem halfEdge_vertex {τ : Fin k → V.Monomial}
    (h : _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l) :
    _root_.BVBFV.HalfEdge.vertex h =
      FeynmanGraph.HalfEdge.vertex (V := V) (τ := τ) (J := boundaryWord l) h := by
  rcases h with h | h <;> rfl

/-- The vertices of the edges of a graph and of its residual fields. -/
def places (x : Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration) :
    Multiset ((Fin k ⊕ Fin (boundaryVertices l).length) ×
        (Fin k ⊕ Fin (boundaryVertices l).length)) ×
      ({a : Fin l.length // CompositeIndex.block? (l.get a).1 = none} →
        Fin k ⊕ Fin (boundaryVertices l).length) :=
  (x.1.edges.map fun h => (h.1.vertex, h.2.vertex), fun a => (x.2.1.symm a).1.vertex)

/-- The edges of a graph from one vertex to another one in the two readings. -/
theorem edgesBetween_next (δ : Γ.Decoration) (a b : Fin k ⊕ Fin (boundaryVertices l).length) :
    edgesBetween (V := V.toInteraction) (G := W.gaugeData) δ.next a b =
      (W.places ⟨Γ, δ⟩).1.count (a, b) := by
  have hl : Γ.halfEdges = insertionList V.toInteraction W.gaugeData Γ.monomial l := by
    simp only [halfEdges, List.flatMap_append, List.flatMap_map]
    rfl
  have key (h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l))
      (z : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) ⊕ Fin l.length) :
      (decide (h.vertex = a) && (h.field.isLeft &&
        decide (Sum.map (FeynmanGraph.HalfEdge.vertex (V := V)) id z = Sum.inl b))) =
      (Option.map ((fun x => decide ((a, b) = x)) ∘
        fun h : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) ×
          FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) => (h.1.vertex, h.2.vertex))
          (if h.field.isLeft = true then Option.map (fun h' => (h, h')) z.getLeft? else none)).getD
            false := by
    by_cases hh : h.field.isLeft <;> rcases z with h' | c <;>
      simp [hh, eq_comm (a := a), eq_comm (a := b)]
  rw [places, Multiset.count, Multiset.coe_countP, List.countP_map, FeynmanGraph.edges,
    List.countP_filterMap]
  refine (edgesBetween_eq_countP (V := V.toInteraction) (G := W.gaugeData) δ.next a b).trans
    ((congrArg _ hl.symm).trans (List.countP_congr fun h _ => ?_))
  refine Eq.to_iff (congrArg (· = true) (Eq.trans ?_ ((key h (δ.next h)).trans ?_)))
  · exact congrArg₂ (fun (x : Fin k ⊕ Fin (boundaryVertices l).length) y => decide (x = a) && y)
      (W.halfEdge_vertex h) (congrArg₂ (fun (x : ι ⊕ ι) y => x.isLeft && y) (W.halfEdge_field h)
        (congrArg (fun f : FeynmanGraph.HalfEdge V Γ.monomial (boundaryWord l) →
          Fin k ⊕ Fin (boundaryVertices l).length =>
            decide (Sum.map f id (δ.next h) = Sum.inl b)) (funext W.halfEdge_vertex)))
  · rw [W.getLeft?_next δ h]

/-- The graphs with given places in the two readings. -/
theorem isPlacedGraph_next (x : Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration)
    (E : Multiset ((Fin k ⊕ Fin (boundaryVertices l).length) ×
      (Fin k ⊕ Fin (boundaryVertices l).length)))
    (p : {a : Fin l.length // CompositeIndex.block? (l.get a).1 = none} →
      Fin k ⊕ Fin (boundaryVertices l).length) :
    IsPlacedGraph (V := V.toInteraction) (G := W.gaugeData) (fun a b => E.count (a, b)) p
      x.2.next ↔ W.places x = (E, p) := by
  rw [Prod.ext_iff]
  refine and_congr ?_ ⟨fun h => funext fun a => ?_, fun h g c hg => ?_⟩
  · rw [Multiset.ext]
    refine ⟨fun h p => ?_, fun h a b => ?_⟩
    · exact (W.edgesBetween_next x.2 p.1 p.2).symm.trans (h p.1 p.2)
    · exact (W.edgesBetween_next x.2 a b).trans (h (a, b))
  · refine (W.halfEdge_vertex (x.2.1.symm a).1).symm.trans (h _ a (Decoration.next_eq_inr.2
      ⟨(x.2.1.symm a).2, congrArg Subtype.val (x.2.1.apply_symm_apply a)⟩))
  · obtain ⟨hn, hc⟩ := Decoration.next_eq_inr.1 hg
    have hc' : x.2.1 ⟨g, hn⟩ = c := Subtype.ext hc
    refine (W.halfEdge_vertex g).trans ((congrArg (fun z => z.1.vertex)
      (x.2.1.symm_apply_apply ⟨g, hn⟩)).symm.trans ?_)
    rw [hc']
    exact congrFun h c

open Classical in
/-- **The integrals over a face** of the graphs with given places are terms in Stokes' formula. -/
theorem sum_faceIntegral_eq_sum (E : Multiset ((Fin k ⊕ Fin (boundaryVertices l).length) ×
      (Fin k ⊕ Fin (boundaryVertices l).length)))
    (p : {a : Fin l.length // CompositeIndex.block? (l.get a).1 = none} →
      Fin k ⊕ Fin (boundaryVertices l).length) {s : Finset (Fin k)} (hs : 2 ≤ s.card) :
    ∑ x : (Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration) with W.places x = (E, p),
        faceIntegral (W.graphForm x.1 x.2) s =
      ((((configurationDimension n k (boundaryVertices l).length : ℤ) +
        (W.fields ι).listDegree l).negOnePow : ℤˣ) : ℤ) *
        ∑ τ : Fin k → V.toInteraction.Monomial,
          ∑ Γ ∈ (univ.filter (IsGraph V.toInteraction W.gaugeData τ l)).filter
              (IsPlacedGraph (fun a b => E.count (a, b)) p),
            graphFaceValue Γ (Sum.inr ⟨s, hs⟩) := by
  rw [mul_sum]
  simp only [mul_sum]
  rw [sum_sigma']
  refine sum_bij (fun x _ => ⟨x.1.monomial, x.2.next⟩) (fun x hx => ?_)
    (fun x _ y _ h => eq_of_next_eq h) (fun x hx => ?_)
    fun x _ => W.faceIntegral_graphForm x.2 hs
  · exact mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, W.isGraph_next x.2⟩,
      (W.isPlacedGraph_next x E p).2 (mem_filter.1 hx).2⟩⟩
  · obtain ⟨hx, hp⟩ := mem_filter.1 (mem_sigma.1 hx).2
    obtain ⟨Γ, δ, h⟩ := W.exists_next_eq (mem_filter.1 hx).2
    refine ⟨⟨Γ, δ⟩, mem_filter.2 ⟨mem_univ _, (W.isPlacedGraph_next ⟨Γ, δ⟩ E p).1
      ((congrArg (fun z : Σ τ : Fin k → V.toInteraction.Monomial,
        _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l →
          _root_.BVBFV.HalfEdge V.toInteraction W.gaugeData τ l ⊕ Fin l.length =>
        IsPlacedGraph (fun a b => E.count (a, b)) p z.2) h).mpr hp)⟩, h⟩

/-- Two graphs with the same places have the same diagram. -/
theorem sameDiagram_of_places_eq {x y : Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration}
    (h : W.places x = W.places y) : x.1.SameDiagram y.1 := by
  refine sameDiagram_of_perm (Multiset.coe_eq_coe.1 (congrArg Prod.fst h))
    (x.2.1.trans y.2.1.symm) fun g => ⟨?_, ?_⟩
  · exact (congrFun (congrArg Prod.snd h) (x.2.1 g)).symm.trans
      (congrArg (fun z => z.1.vertex) (x.2.1.symm_apply_apply g))
  · obtain ⟨i, r, hi⟩ := x.2.2 g
    obtain ⟨i', r', hi'⟩ := y.2.2 (y.2.1.symm (x.2.1 g))
    rw [Equiv.apply_symm_apply] at hi'
    rw [Equiv.trans_apply]
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h1, h1']; rfl
    · cases h2.symm.trans h2'
    · cases h2.symm.trans h2'
    · rw [h1, h1']; rfl

open Classical in
/-- **The hidden faces of every Feynman diagram contribute zero** if, at every point of the bulk,
the graphs of more than two vertices that collapse there contribute zero. -/
theorem sum_bulkFaces_eq_zero [Fintype ι] [DecidableEq ι]
    (h : HiddenFacesVanishBeyondTwo V.toInteraction W.gaugeData)
    (Γ₀ : FeynmanGraph V k (boundaryWord l)) :
    ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ₀.SameDiagram Γ, W.bulkFaces Γ (2 < ·) = 0 := by
  obtain ⟨C, hC⟩ : ∃ C : _ → Prop, ∀ x : (Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration),
      Γ₀.SameDiagram x.1 ↔ C (W.places x) :=
    ⟨fun y => ∃ z, Γ₀.SameDiagram z.1 ∧ W.places z = y, fun x =>
      ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨z, hz, hy⟩ => hz.trans (W.sameDiagram_of_places_eq hy)⟩⟩
  have key (s : Finset (Fin k)) (hs : 2 < s.card) :
      ∑ x : (Σ Γ : FeynmanGraph V k (boundaryWord l), Γ.Decoration) with Γ₀.SameDiagram x.1,
        faceIntegral (W.graphForm x.1 x.2) s = 0 := by
    refine Eq.trans (sum_congr (filter_congr fun x _ => hC x) fun _ _ => rfl)
      (sum_filter_eq_zero_of_fibres univ (fun x : Σ Γ : FeynmanGraph V k (boundaryWord l),
        Γ.Decoration => faceIntegral (W.graphForm x.1 x.2) s) W.places (fun y => ?_) C)
    exact (sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl).trans
      ((W.sum_faceIntegral_eq_sum y.1 y.2 hs.le).trans (mul_eq_zero_of_right _
        (sum_placed_graphFaceValue_eq_zero (QuantisationTheory.BVBFV.isStokesGaugeData W) h
          ⟨s, hs.le⟩ hs _ _)))
  simp only [bulkFaces]
  rw [sum_congr rfl fun Γ _ => sum_comm, sum_comm]
  refine sum_eq_zero fun s hs => Eq.trans ?_ (key s (mem_filter.1 hs).2)
  rw [sum_filter, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun Γ _ => ?_
  split_ifs
  exacts [rfl, sum_const_zero.symm]

end FieldTheoryResults.BVBFV.ResidualSpace
