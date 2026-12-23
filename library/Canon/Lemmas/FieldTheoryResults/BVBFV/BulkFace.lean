/-
The objects of the assumptions on Feynman graphs in terms of the plain data of a residual space.
-/
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.ReorderingSign
import Canon.Lemmas.FieldTheory.BVBFV.ResidualKernel
import Canon.Lemmas.Supplements.BVBFV.SphereFace
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.SmoothCollapse
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.TwoVertexSum
import Canon.Lemmas.FieldTheoryResults.BVBFV.InteriorPullback
import Canon.FieldTheoryResults.BVBFV.BulkFace

/-!
# Short loops and collapses in the bulk, in terms of plain data

A Feynman graph without boundary vertices is a joining of the field insertions at its vertices, and
an order of its leaves numbers the external insertions.  So the face where a graph collapses in the
bulk is the sum over these joinings.

## Main definitions

* `FieldTheoryResults.BVBFV.BulkGraph.joining`: the joining of a graph.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.shortLoopsContributeZero_iff`: short loops.
* `FieldTheoryResults.BVBFV.ResidualSpace.bulkFace_eq_collapsedGraphTotal`: **the face of a graph.**
* `FieldTheoryResults.BVBFV.ResidualSpace.hiddenFacesVanishBeyondTwo_iff_bulkFace`,
  `FieldTheoryResults.BVBFV.ResidualSpace.twoVertexFacesVanish_iff_bulkFace`: the faces of all graphs.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV
open FurtherTheorems.BVBFVGluing

variable {n k N : ℕ} {P : PolarisedManifold n} {ι : Type} {V : BFLikeTheory n P.M (1 : ι → ℤ)}

section Ranks

variable {I : Interaction n P.M ι} {G : GaugeData n P.M P.N} {τ : Fin k → I.Monomial}
  {Q : BulkInsertion I G τ → Option (BulkInsertion I G τ)} {key : BulkInsertion I G τ → ℕ}
  {h h' : BulkInsertion I G τ}

/-- An external insertion comes after all edges. -/
theorem collapsedRank_of_eq_none (hQ : Q h = none) :
    collapsedRank I G τ [] Q key h = k + (2 * ∑ v, I.arity (τ v) + key h) := by
  rw [collapsedRank_eq, hQ]
  rfl

/-- An edge stands at its field `A`, which comes first. -/
theorem collapsedRank_of_isLeft (hQ : Q h = some h') (hh : h.field.isLeft) :
    collapsedRank I G τ [] Q key h = k + 2 * h.position := by
  rw [collapsedRank_eq, hQ]
  exact congrArg (_ + ·) (if_pos hh)

theorem collapsedRank_of_not_isLeft (hQ : Q h = some h') (hh : ¬h.field.isLeft) :
    collapsedRank I G τ [] Q key h = k + (2 * h'.position + 1) := by
  rw [collapsedRank_eq, hQ]
  exact congrArg (_ + ·) (if_neg hh)

end Ranks

section Joinings

variable (G : GaugeData n P.M P.N)

/-- The half-edges of graphs without boundary vertices as field insertions. -/
def halfEdgeEquiv (τ : Fin k → V.Monomial) :
    FeynmanGraph.HalfEdge V τ (![] : Fin 0 → Bool × List ι) ≃
      BulkInsertion V.toInteraction G τ where
  toFun := Sum.map id fun g => g.1.elim0
  invFun := Sum.map id fun g => (g.1 : Fin 0).elim0
  left_inv := by rintro (g | g); exacts [rfl, g.1.elim0]
  right_inv := by rintro (g | g); exacts [rfl, (g.1 : Fin 0).elim0]

variable {G} {τ : Fin k → V.Monomial}

theorem field_halfEdgeEquiv (h : FeynmanGraph.HalfEdge V τ (![] : Fin 0 → Bool × List ι)) :
    (halfEdgeEquiv G τ h).field = h.field := by
  rcases h with g | g
  exacts [rfl, g.1.elim0]

variable (G) in
/-- The field insertions in order. -/
theorem insertionList_eq (Γ : BulkGraph V k) :
    insertionList V.toInteraction G Γ.monomial [] =
      Γ.halfEdges.map (halfEdgeEquiv G Γ.monomial) := by
  refine (List.append_nil _).trans ?_
  simp only [FeynmanGraph.halfEdges, List.finRange_zero, List.map_nil, List.append_nil,
    List.flatMap_map, List.map_flatMap, FeynmanGraph.halfEdgesAt, List.map_map]
  rfl

namespace BulkGraph

variable (G) in
/-- The joining of the field insertions in a graph. -/
def joining (Γ : BulkGraph V k) (h : BulkInsertion V.toInteraction G Γ.monomial) :
    Option (BulkInsertion V.toInteraction G Γ.monomial) :=
  (Γ.partner ((halfEdgeEquiv G _).symm h)).map (halfEdgeEquiv G _)

variable {Γ : BulkGraph V k}

theorem vertex_eq (h : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι)) :
    insertionVertex (halfEdgeEquiv G _ h) = Γ.vertex h := by
  rcases h with g | g
  exacts [rfl, g.1.elim0]

theorem joining_halfEdgeEquiv
    (h : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι)) :
    Γ.joining G (halfEdgeEquiv G _ h) = (Γ.partner h).map (halfEdgeEquiv G _) := by
  rw [joining, Equiv.symm_apply_apply]

/-- A graph joins fields that may be joined. -/
theorem isJoining_joining (Γ : BulkGraph V k) :
    IsJoining V.toInteraction G Γ.monomial [] (Γ.joining G) := by
  intro h h' e
  obtain ⟨g, rfl⟩ := (halfEdgeEquiv G Γ.monomial).surjective h
  obtain ⟨g', rfl⟩ := (halfEdgeEquiv G Γ.monomial).surjective h'
  rw [joining_halfEdgeEquiv] at e
  obtain ⟨_, hg, he⟩ := Option.map_eq_some_iff.1 e
  cases (halfEdgeEquiv G Γ.monomial).injective he
  refine ⟨by rw [joining_halfEdgeEquiv, Γ.partner_partner hg]; rfl, ?_, ?_⟩
  · rw [field_halfEdgeEquiv, field_halfEdgeEquiv, Γ.field_partner hg]
    rcases g.field with i | i
    exacts [Or.inl ⟨i, rfl, rfl⟩, Or.inr ⟨i, rfl, rfl⟩]
  · intro x y hx hy hxy
    rcases g with g | g
    swap; · exact g.1.elim0
    rcases g' with g' | g'
    swap; · exact g'.1.elim0
    obtain rfl : g = x := Sum.inl_injective hx
    obtain rfl : g' = y := Sum.inl_injective hy
    exact Γ.vertex_partner hg (congrArg Sum.inl hxy.symm)

/-- The edges of a graph by their vertices. -/
theorem joinEdges_joining (Γ : BulkGraph V k) :
    joinEdges (V := V.toInteraction) (G := G) Γ.monomial (Γ.joining G) =
      Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2) := by
  refine joinEdges_eq.trans ((congrArg _ (insertionList_eq G Γ)).trans ?_)
  rw [List.filterMap_map, FeynmanGraph.edges, List.map_filterMap]
  refine List.filterMap_congr fun h _ => ?_
  show (if (halfEdgeEquiv G Γ.monomial h).field.isLeft then
    (Γ.joining G (halfEdgeEquiv G _ h)).map fun h' =>
      (insertionVertex (halfEdgeEquiv G Γ.monomial h), insertionVertex h') else none) = _
  rw [field_halfEdgeEquiv, joining_halfEdgeEquiv]
  by_cases hh : h.field.isLeft
  · rw [if_pos hh, if_pos hh, Option.map_map, Option.map_map]
    refine congrArg (Option.map · _) (funext fun h' => ?_)
    exact Prod.ext (vertex_eq h) (vertex_eq h')
  · rw [if_neg hh, if_neg hh]
    rfl

/-- The half-edges are listed by position. -/
theorem pairwise_halfEdges (Γ : BulkGraph V k) : Γ.halfEdges.Pairwise fun h h' =>
    (halfEdgeEquiv G _ h).position < (halfEdgeEquiv G _ h').position := by
  have h := pairwise_position_insertionList (V := V.toInteraction) (G := G) (τ := Γ.monomial)
    (l := [])
  rw [insertionList_eq G Γ] at h
  exact (List.pairwise_map (R := fun h h' : BulkInsertion V.toInteraction G Γ.monomial =>
    h.position < h'.position)).1 h

/-- An edge goes from a field `A` to its partner. -/
theorem mem_edges {e : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι) ×
      FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι)} :
    e ∈ Γ.edges ↔ Γ.partner e.1 = some e.2 ∧ e.1.field.isLeft := by
  rw [FeynmanGraph.edges, List.mem_filterMap]
  constructor
  · rintro ⟨h, -, hh⟩
    split_ifs at hh with hf
    obtain ⟨h', hp, rfl⟩ := Option.map_eq_some_iff.1 hh
    exact ⟨hp, hf⟩
  · rintro ⟨hp, hf⟩
    refine ⟨e.1, ?_, by rw [if_pos hf, hp]; rfl⟩
    rcases e.1 with ⟨a, i⟩ | g
    · simp [FeynmanGraph.halfEdges, FeynmanGraph.halfEdgesAt]
    · exact g.1.elim0

/-- No edge of a graph ends where it begins. -/
theorem vertex_ne {e : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι) ×
      FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι)} (he : e ∈ Γ.edges) :
    Γ.vertex e.1 ≠ Γ.vertex e.2 := fun h => by
  have hv : ∀ g : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι),
      g.vertex = Sum.inl (Γ.vertex g) := by
    rintro (g | g)
    exacts [rfl, g.1.elim0]
  exact Γ.vertex_partner (mem_edges.1 he).1 (by rw [hv, hv, h])

variable (G) in
/-- The edges are listed by the positions of their fields `A`. -/
theorem pairwise_edges (Γ : BulkGraph V k) : Γ.edges.Pairwise fun e e' =>
    (halfEdgeEquiv G _ e.1).position < (halfEdgeEquiv G _ e'.1).position := by
  rw [FeynmanGraph.edges, List.pairwise_filterMap]
  refine (pairwise_halfEdges (G := G) Γ).imp fun {h h'} hh e he e' he' => ?_
  have key : ∀ {h e}, (if h.field.isLeft then (Γ.partner h).map fun h' => (h, h') else none) =
      some e → e.1 = h := fun {h e} he => by
    split_ifs at he
    obtain ⟨h', -, rfl⟩ := Option.map_eq_some_iff.1 he
    rfl
  rwa [key he, key he']

/-- **The signs of a graph** agree. -/
theorem joiningSign_joining (σ : Fin N ≃ {h // Γ.partner h = none}) :
    joiningSign (Γ.joining G) (fun p => halfEdgeEquiv G _ (σ p).1) = Γ.sign σ := by
  classical
  set rank : BulkInsertion V.toInteraction G Γ.monomial → ℕ :=
    collapsedRank V.toInteraction G Γ.monomial [] (Γ.joining G)
      (extend (fun p => halfEdgeEquiv G _ (σ p).1) (fun c => c.1) 0) with hrank
  refine Eq.trans ?_ (reorderingSign_eq_sortingSign _
    (key := Sum.elim Fin.val fun h => rank (halfEdgeEquiv G _ h)) ?_ ?_).symm
  · refine congrArg sortingSign ((List.append_nil _).trans ?_)
    rw [keyed, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    simp only [List.map_cons, List.map_map, FeynmanGraph.halfEdgesAt, bulkInsertions]
    rfl
  · have hleaf (p : Fin N) : rank (halfEdgeEquiv G _ (σ p).1) =
        k + (2 * ∑ v, V.arity (Γ.monomial v) + p) :=
      (collapsedRank_of_eq_none ((joining_halfEdgeEquiv _).trans (congrArg _ (σ p).2))).trans
        (congrArg (_ + ·) (congrArg (_ + ·) (Injective.extend_apply (fun p p' h =>
          σ.injective (Subtype.ext ((halfEdgeEquiv G _).injective h))) _ _ p)))
    have hedge {e} (he : e ∈ Γ.edges) :
        rank (halfEdgeEquiv G _ e.1) = k + 2 * (halfEdgeEquiv G _ e.1).position ∧
          rank (halfEdgeEquiv G _ e.2) = k + (2 * (halfEdgeEquiv G _ e.1).position + 1) := by
      obtain ⟨hp, hf⟩ := mem_edges.1 he
      have hf' : ¬e.2.field.isLeft := by
        rw [Γ.field_partner hp]
        rcases hh : e.1.field with i | i
        · simp
        · exact absurd (hh ▸ hf) (by simp)
      exact ⟨collapsedRank_of_isLeft ((joining_halfEdgeEquiv _).trans (congrArg _ hp))
          (field_halfEdgeEquiv (G := G) e.1 ▸ hf),
        collapsedRank_of_not_isLeft ((joining_halfEdgeEquiv _).trans
          (congrArg _ (Γ.partner_partner hp))) (field_halfEdgeEquiv (G := G) e.2 ▸ hf')⟩
    have hpos : ∀ h : FeynmanGraph.HalfEdge V Γ.monomial (![] : Fin 0 → Bool × List ι),
        (halfEdgeEquiv G _ h).position < ∑ v, V.arity (Γ.monomial v) := by
      rintro (g | g)
      exacts [position_inl_lt_sum (V := V.toInteraction) (G := G) (l := []) g, g.1.elim0]
    simp only [List.pairwise_append, List.pairwise_map, List.pairwise_flatMap, List.mem_append,
      List.mem_map, List.mem_flatMap, Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨List.pairwise_lt_finRange k, ⟨fun e he => ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, Sum.elim_inr, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
      have := hedge he
      omega
    · refine (pairwise_edges G Γ).imp_of_mem fun {e e'} he he' h a ha b hb => ?_
      have := hedge he
      have := hedge he'
      rcases List.mem_pair.1 ha with rfl | rfl <;> rcases List.mem_pair.1 hb with rfl | rfl <;>
        simp only [Sum.elim_inr] <;> omega
    · rintro _ ⟨a, -, rfl⟩ b ⟨e, he, hb⟩
      have := hedge he
      have := a.2
      rcases List.mem_pair.1 hb with rfl | rfl <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
    · refine (List.pairwise_lt_finRange N).imp fun {p p'} h => ?_
      rw [hleaf, hleaf]
      omega
    · rintro a ha _ ⟨p, -, rfl⟩
      have hp := hleaf p
      simp only [Sum.elim_inr]
      rcases ha with ⟨a, -, rfl⟩ | ⟨e, he, ha⟩
      · have := a.2
        simp only [Sum.elim_inl]
        omega
      · have := hedge he
        have := hpos e.1
        rcases List.mem_pair.1 ha with rfl | rfl <;> simp only [Sum.elim_inr] <;> omega
  · rintro (a | h) ha
    · simp
    · rcases hp : Γ.partner h with _ | h'
      · refine List.mem_append_right _ (List.mem_map.2 ⟨σ.symm ⟨h, hp⟩, List.mem_finRange _, ?_⟩)
        rw [Equiv.apply_symm_apply]
      · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ?_))
        by_cases hf : h.field.isLeft
        · exact ⟨(h, h'), mem_edges.2 ⟨hp, hf⟩, by simp⟩
        · refine ⟨(h', h), mem_edges.2 ⟨Γ.partner_partner hp, ?_⟩, by simp⟩
          rw [Γ.field_partner hp]
          rcases hh : h.field with i | i
          · exact absurd (hh ▸ rfl) hf
          · rfl

/-- The joinings of the graphs with the edges `E` and the leaves `w` at the vertices `place`. -/
theorem isPlaced_joining (σ : Fin N ≃ {h // Γ.partner h = none}) {w : Fin N → ι ⊕ ι}
    {place : Fin N → Fin k} {E : Fin k → Fin k → ℕ} :
    IsPlaced (V := V.toInteraction) (G := G) w place E
        (Γ.joining G, fun p => halfEdgeEquiv G _ (σ p).1) ↔
      (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
        ∀ p, (σ p).1.field = w p ∧ Γ.vertex (σ p).1 = place p := by
  have hE : ∀ a b, edgeMatrix (V := V.toInteraction) (G := G) (Γ.joining G) a b =
      Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) := fun a b => by
    refine (count_joinEdges _ a b).symm.trans ((congrArg _ (joinEdges_joining Γ)).trans ?_)
    rw [List.count, List.countP_map]
    refine List.countP_congr fun e _ => ?_
    simp
  have hx : Enumerates (fun p => halfEdgeEquiv G Γ.monomial (σ p).1)
      fun h => Γ.joining G h = none := by
    refine ⟨fun p p' h => σ.injective (Subtype.ext ((halfEdgeEquiv G _).injective h)), fun h => ?_⟩
    obtain ⟨g, rfl⟩ := (halfEdgeEquiv G Γ.monomial).surjective h
    refine (Eq.congr_left (joining_halfEdgeEquiv g)).trans (Option.map_eq_none_iff.trans ?_)
    exact ⟨fun hg => ⟨σ.symm ⟨g, hg⟩, congrArg (fun h : {h // Γ.partner h = none} =>
      halfEdgeEquiv G _ h.1) (σ.apply_symm_apply ⟨g, hg⟩)⟩, fun ⟨p, hp⟩ =>
        (halfEdgeEquiv G _).injective hp ▸ (σ p).2⟩
  constructor
  · rintro ⟨⟨-, -, hw⟩, hp, rfl⟩
    exact ⟨fun a b => (hE a b).symm, fun p => ⟨(field_halfEdgeEquiv _).symm.trans (hw p),
      (vertex_eq _).symm.trans (hp p)⟩⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨isJoining_joining Γ, hx, fun p => (field_halfEdgeEquiv _).trans (hp p).1⟩,
      fun p => (vertex_eq _).trans (hp p).2, funext fun a => funext fun b => (hE a b).trans (h a b)⟩

/-- A graph with an order of its leaves is determined by its joining. -/
theorem eq_of_joining_eq {z z' : Σ Γ : BulkGraph V k, Fin N ≃ {h // Γ.partner h = none}}
    (h : (⟨z.1.monomial, z.1.joining G, fun p => halfEdgeEquiv G _ (z.2 p).1⟩ :
      Σ τ : Fin k → V.Monomial, (BulkInsertion V.toInteraction G τ →
        Option (BulkInsertion V.toInteraction G τ)) × (Fin N → BulkInsertion V.toInteraction G τ)) =
      ⟨z'.1.monomial, z'.1.joining G, fun p => halfEdgeEquiv G _ (z'.2 p).1⟩) : z = z' := by
  obtain ⟨⟨⟨τ, h0, p, h1, h2⟩, h3⟩, σ⟩ := z
  obtain ⟨⟨⟨τ', h0', p', h1', h2'⟩, h3'⟩, σ'⟩ := z'
  obtain rfl : τ = τ' := congrArg Sigma.fst h
  obtain ⟨hQ, hx⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  obtain rfl : p = p' := funext fun h => Option.map_injective (halfEdgeEquiv G τ).injective
    (by simpa [joining] using congrFun hQ (halfEdgeEquiv G τ h))
  exact congrArg (Sigma.mk _) (Equiv.ext fun c => Subtype.ext
    ((halfEdgeEquiv G τ).injective (congrFun hx c)))

/-- Every joining with its external insertions is that of a graph. -/
theorem exists_joining_eq {τ : Fin k → V.Monomial}
    {Q : BulkInsertion V.toInteraction G τ → Option (BulkInsertion V.toInteraction G τ)}
    {x : Fin N → BulkInsertion V.toInteraction G τ}
    (hQ : IsJoining V.toInteraction G τ [] Q) (hx : Enumerates x fun h => Q h = none) :
    ∃ z : Σ Γ : BulkGraph V k, Fin N ≃ {h // Γ.partner h = none},
      (⟨z.1.monomial, z.1.joining G, fun p => halfEdgeEquiv G _ (z.2 p).1⟩ :
        Σ τ : Fin k → V.Monomial, (BulkInsertion V.toInteraction G τ →
          Option (BulkInsertion V.toInteraction G τ)) ×
            (Fin N → BulkInsertion V.toInteraction G τ)) = ⟨τ, Q, x⟩ := by
  let Γ : BulkGraph V k :=
    { monomial := τ
      word_ne_nil := fun b => b.elim0
      partner := fun h => (Q (halfEdgeEquiv G τ h)).map (halfEdgeEquiv G τ).symm
      partner_partner := fun {h h'} e => by
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
        rw [Equiv.apply_symm_apply, (hQ _ _ hg).1]
        exact congrArg some (Equiv.symm_apply_apply _ _)
      field_partner := fun {h h'} e => by
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
        rw [← field_halfEdgeEquiv (G := G), ← field_halfEdgeEquiv (G := G) h,
          Equiv.apply_symm_apply]
        obtain ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ := (hQ _ _ hg).2.1 <;> exact h2.trans (h1 ▸ rfl)
      vertex_partner := fun {h h'} e hv => by
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
        rcases h with h | h
        swap; · exact h.1.elim0
        rcases g with g | g
        swap; · exact (g.1 : Fin 0).elim0
        exact (hQ _ _ hg).2.2 h g rfl rfl (Sum.inl_injective hv).symm }
  have hΓ : Γ.joining G = Q := funext fun h => by
    show ((Q (halfEdgeEquiv G τ ((halfEdgeEquiv G τ).symm h))).map _).map _ = _
    rw [Equiv.apply_symm_apply, Option.map_map, Equiv.self_comp_symm, Option.map_id]
    rfl
  have hnone (h) : Γ.partner h = none ↔ Q (halfEdgeEquiv G τ h) = none := Option.map_eq_none_iff
  let σ : Fin N ≃ {h // Γ.partner h = none} := Equiv.ofBijective
    (fun p => ⟨(halfEdgeEquiv G τ).symm (x p), (hnone _).2
      ((hx.2 _).2 ⟨p, (Equiv.apply_symm_apply _ _).symm⟩)⟩)
    ⟨fun p p' h => hx.1 ((halfEdgeEquiv G τ).symm.injective (congrArg Subtype.val h)), fun h => by
      obtain ⟨p, hp⟩ := (hx.2 _).1 ((hnone h.1).1 h.2)
      exact ⟨p, Subtype.ext ((Equiv.symm_apply_eq _).2 hp)⟩⟩
  exact ⟨⟨Γ, σ⟩, congrArg (Sigma.mk τ)
    (Prod.ext hΓ (funext fun p => Equiv.apply_symm_apply _ _))⟩

open Classical in
/-- **The sum over the graphs is the sum over the joinings.** -/
theorem sum_eq_graphSum (w : Fin N → ι ⊕ ι) (place : Fin N → Fin k) (E : Fin k → Fin k → ℕ)
    (F : (Fin k → V.Monomial) → List (Fin k × Fin k) → ℝ) :
    (∑ Γ : BulkGraph V k, ∑ σ : Fin N ≃ {h // Γ.partner h = none},
      if (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
          ∀ p, (σ p).1.field = w p ∧ Γ.vertex (σ p).1 = place p then
        ((Γ.sign σ : ℤ) : ℝ) * F Γ.monomial (Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2))
      else 0) = graphSum V.toInteraction G w place E F := by
  unfold graphSum
  rw [Finset.sum_sigma', Finset.sum_sigma', ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ => ⟨z.1.monomial, z.1.joining G,
    fun p => halfEdgeEquiv G _ (z.2 p).1⟩) (fun z hz => ?_) (fun z _ z' _ h => eq_of_joining_eq h)
    (fun z hz => ?_) fun z _ => ?_
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (isPlaced_joining z.2).2 (Finset.mem_filter.1 hz).2⟩⟩
  · obtain ⟨τ, Q, x⟩ := z
    have hz := (Finset.mem_filter.1 (Finset.mem_sigma.1 hz).2).2
    obtain ⟨z, h⟩ := exists_joining_eq hz.1.1 hz.1.2.1
    exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, (isPlaced_joining z.2).1
      ((congrArg (fun y : Σ τ : Fin k → V.toInteraction.Monomial,
        (BulkInsertion V.toInteraction G τ → Option (BulkInsertion V.toInteraction G τ)) ×
          (Fin N → BulkInsertion V.toInteraction G τ) => IsPlaced w place E y.2) h).mpr hz)⟩, h⟩
  · exact congrArg₂ (fun (s : ℤˣ) l => ((s : ℤ) : ℝ) * F z.1.monomial l)
      (joiningSign_joining z.2).symm (joinEdges_joining z.1).symm

end BulkGraph

end Joinings

variable {j : ℕ}

/-- A product on pairs of points at one point. -/
theorem crossValue_diagonal {p q N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (u : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (u i, u i)) = wedgeValue [⟨p, a⟩, ⟨q, b⟩] u := by
  have h := wedgeValue_map_comp
    [⟨p, a.compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin (n + 1))))⟩,
      ⟨q, b.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (n + 1))) _)⟩]
    ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _)) u
  exact h.symm.trans (congrArg
    (fun l : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))) => wedgeValue l u) rfl)

namespace ResidualSpace

variable (W : ResidualSpace P)

/-- The differential of a short loop. -/
theorem shortLoopDifferential_apply (x : P.M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    W.shortLoopDifferential x u = _root_.BVBFV.shortLoopDifferential W.gaugeData x u :=
  (congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ => f u)
    (Finset.sum_apply x _ _)).trans ((ContinuousAlternatingMap.sum_apply _ u).trans
      (Finset.sum_congr rfl fun r _ => congrArg ((-1 : ℝ) ^ (n + (n + 1) * W.deg r) * ·)
        ((Manifold.LocalCohomology.castForm_apply _ _ x u).trans
          ((crossValue_diagonal ((W.chi r).1 x) ((W.chiDual r).1 x) u).trans
            (wedgeValue_pair _ _ (Nat.add_sub_cancel' (W.deg_le r)) u)).symm)))

/-- The coefficients and limiting propagators of a graph as limits of constant forms and of forms on
pairs of points. -/
theorem bulkFactors_eq_collapseForms (x : P.M) (Γ : BulkGraph V (j + 2)) :
    W.bulkFactors Γ x = Supplements.collapseForms W.propagator x
      (coeffList V.toInteraction Γ.monomial x)
        (Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2)) := by
  funext u
  refine congrArg₂ (· ++ ·) (Eq.trans rfl (List.map_map (l := List.finRange (j + 2))
    (g := (·.comp (ContinuousLinearMap.fst ℝ _ (Supplements.RelativePositions n j))))
    (f := fun i => V.toInteraction.coeffAt (Γ.monomial i) x)).symm) ?_
  rw [List.map_map]
  rfl

/-- **The contribution of one graph** by slices and the limit form of an edge. -/
theorem bulkPiece_eq_markedFace {x : P.M} (hx : (𝓡∂ (n + 1)).IsInteriorPoint x)
    {α : EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    (hα : IsClusterEdgeLimit W.propagator x α) (Γ : BulkGraph V (j + 2)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkPiece Γ x v = markedFace α α (coeffList V.toInteraction Γ.monomial x)
      ((Γ.edges.map fun e => (Γ.vertex e.1, Γ.vertex e.2)).map (Prod.mk false)) v :=
  Supplements.sphereIntegral_eq_markedFace hx W.smooth_propagator
    (fun e he => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact BulkGraph.vertex_ne he')
    (fun u _ => congrFun (W.bulkFactors_eq_collapseForms x Γ) u) v hα

variable (V) in
/-- There are no such faces at boundary points. -/
theorem bulkFace_of_not_isInteriorPoint (E : Fin (j + 2) → Fin (j + 2) → ℕ) (w : List (ι ⊕ ι))
    (place : Fin w.length → Fin (j + 2)) {x : P.M} (hx : ¬(𝓡∂ (n + 1)).IsInteriorPoint x) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : W.bulkFace V E w place x v = 0 :=
  mul_eq_zero_of_right _
    (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun h => hx h.1)

variable [Fintype ι] [DecidableEq ι] (V)

/-- **Short loops contribute zero** in terms of the plain data. -/
theorem shortLoopsContributeZero_iff :
    ShortLoopsContributeZero V.toInteraction W.gaugeData ↔ ∀ (w : List (ι ⊕ ι)) (x : P.M),
      V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) •
        W.shortLoopDifferential x = 0 := by
  refine forall₂_congr fun w x => ?_
  have h : ∀ u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)),
      V.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) *
        W.shortLoopDifferential x u = (-1) ^ (n + 1) *
      (V.toInteraction.loopCoefficient w x (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) *
        _root_.BVBFV.shortLoopDifferential W.gaugeData x u) := fun u => by
    rw [V.loopCoefficient_toInteraction, W.shortLoopDifferential_apply, mul_assoc]
  constructor
  · exact fun hw => ContinuousAlternatingMap.ext fun u => (h u).trans (by rw [hw u, mul_zero]; rfl)
  · exact fun hw u => (mul_eq_zero.1 ((h u).symm.trans (congrArg (· u) hw))).resolve_left
      (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- **The face of a graph collapsing in the bulk** is the total of its collapses, up to the sign of
the chart. -/
theorem bulkFace_eq_collapsedGraphTotal (E : Fin (j + 2) → Fin (j + 2) → ℕ)
    (w : List (ι ⊕ ι)) (place : Fin w.length → Fin (j + 2)) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    W.bulkFace V E w place x v = chartSign P x ^ (j + 1) *
      collapsedGraphTotal V.toInteraction W.gaugeData j E w place x v := by
  classical
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit W.smooth_propagator hx
  rw [collapsedGraphTotal_eq E w place v (F := fun τ es => markedFace α α
      (coeffList V.toInteraction τ x) (es.map (Prod.mk false)) v)
    fun τ Q hQ => hiddenFaceIntegral_eq_markedFace hα hx hQ v]
  refine congrArg (_ * ·) (Eq.trans ?_ (BulkGraph.sum_eq_graphSum _ _ _ _))
  refine Finset.sum_congr rfl fun Γ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [W.bulkPiece_eq_markedFace hx hα]
  by_cases h : (∀ a b, Γ.edges.countP (fun e => Γ.vertex e.1 = a ∧ Γ.vertex e.2 = b) = E a b) ∧
      ∀ p, (σ p).1.field = w.get p ∧ Γ.vertex (σ p).1 = place p
  · rw [if_pos ⟨hx, h⟩, if_pos h]
  · rw [if_neg fun h' => h h'.2, if_neg h]

/-- The sign of a chart is not zero. -/
theorem chartSign_ne_zero (x : P.M) : chartSign P x ≠ 0 := fun h => by
  have h1 := abs_frameSign (P.orientation.toFun x) fun i =>
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
      EuclideanSpace ℝ (Fin (n + 1)))
  exact zero_ne_one ((abs_zero.symm.trans (congrArg abs h.symm)).trans h1)

/-- **The faces of more than two vertices vanish** in terms of the plain data. -/
theorem hiddenFacesVanishBeyondTwo_iff_bulkFace :
    HiddenFacesVanishBeyondTwo V.toInteraction W.gaugeData ↔
      ∀ (j : ℕ) (E : Fin (j + 3) → Fin (j + 3) → ℕ) (w : List (ι ⊕ ι))
        (place : Fin w.length → Fin (j + 3)) (x : P.M) (q : ℕ)
        (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          W.bulkFace V (j := j + 1) E w place x v = 0 := by
  constructor
  · intro h j E w place x q v
    by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
    · exact (W.bulkFace_eq_collapsedGraphTotal V E w place hx v).trans
        (mul_eq_zero_of_right _ (h j w x hx q v E place))
    · exact W.bulkFace_of_not_isInteriorPoint V E w place hx v
  · exact fun h j w x hx q v E place => (mul_eq_zero.1
      ((W.bulkFace_eq_collapsedGraphTotal V (j := j + 1) E w place hx v).symm.trans
        (h j E w place x q v))).resolve_left (pow_ne_zero _ (chartSign_ne_zero x))

/-- **The faces of two vertices cancel** if and only if they do for each number `e` of edges. -/
theorem twoVertexFacesVanish_iff_bulkFace :
    TwoVertexFacesVanish V.toInteraction W.gaugeData ↔
      ∀ (e : ℕ) (w : List (ι ⊕ ι)) (x : P.M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        ∑ p ∈ Finset.antidiagonal e, ∑ place : Fin w.length → Fin 2,
          W.bulkFace V ![![0, p.1], ![p.2, 0]] w place x v = 0 := by
  have hsum : ∀ (e : ℕ) (w : List (ι ⊕ ι)) {x : P.M}, (𝓡∂ (n + 1)).IsInteriorPoint x →
      ∀ {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ p ∈ Finset.antidiagonal e, ∑ place : Fin w.length → Fin 2,
        W.bulkFace V ![![0, p.1], ![p.2, 0]] w place x v =
      chartSign P x ^ (0 + 1) * edgesTotal V.toInteraction W.gaugeData w x v e := by
    intro e w x hx q v
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    refine Finset.sum_congr rfl fun p _ => Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    exact Finset.sum_congr rfl fun place _ => W.bulkFace_eq_collapsedGraphTotal V _ w place hx v
  constructor
  · intro h e w x q v
    by_cases hx : (𝓡∂ (n + 1)).IsInteriorPoint x
    · exact (hsum e w hx v).trans
        (mul_eq_zero_of_right _ ((twoVertexFaceTotal_eq_zero_iff w x v).1 (h w x hx q v) e))
    · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun place _ =>
        W.bulkFace_of_not_isInteriorPoint V _ w place hx v
  · exact fun h w x hx q v => (twoVertexFaceTotal_eq_zero_iff w x v).2 fun e =>
      (mul_eq_zero.1 ((hsum e w hx v).symm.trans (h e w x q v))).resolve_left
        (pow_ne_zero _ (chartSign_ne_zero x))

end ResidualSpace

end FieldTheoryResults.BVBFV

end
