/-
Tests for the subgraphs that collapse to a point of the boundary.
-/
import Canon.FieldTheoryResults.BVBFV.CollapsingGraph
import Canon.FieldTheory.BVBFV.FeynmanGraph.Sanity
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheoryResults.BVBFV.HeisenbergVertex

/-!
# Tests for collapsing subgraphs
-/

namespace FieldTheoryResults.BVBFV.CollapsingGraphSanity

noncomputable section

open scoped Manifold ContDiff
open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type}

section Order

variable {s : ι → ℤ} {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
  (Γ : FeynmanGraph V k J)

open Classical in
/-- **Each half-edge is a leaf or one of the two halves of an edge.** -/
theorem two_mul_length_edges :
    2 * Γ.edges.length + Γ.leaves.length = Γ.halfEdges.length := by
  have hc (P : HalfEdge V Γ.monomial J → Bool) :
      (Γ.halfEdges.filter P).length = (Finset.univ.filter fun h => P h).card := by
    rw [← List.toFinset_card_of_nodup ((nodup_halfEdges Γ).filter _)]
    exact congrArg Finset.card (Finset.ext fun h => by simp [mem_halfEdges])
  have h1 : Γ.edges.length =
      (Γ.halfEdges.filter fun h => h.field.isLeft && (Γ.partner h).isSome).length := by
    rw [FeynmanGraph.edges]
    induction Γ.halfEdges with
    | nil => rfl
    | cons h l ih =>
      rw [List.filterMap_cons, List.filter_cons]
      rcases Option.eq_none_or_eq_some (Γ.partner h) with e | ⟨h', e⟩ <;>
        cases hl : h.field.isLeft <;> simp [e, ih]
  have h2 : Γ.edges.length =
      (Γ.halfEdges.filter fun h => h.field.isRight && (Γ.partner h).isSome).length := by
    rw [h1, hc, hc]
    have ho {h : HalfEdge V Γ.monomial J} (hh : (Γ.partner h).isSome = true) :
        Γ.partner ((Γ.partner h).get hh) = some h := Γ.partner_partner (Option.some_get hh).symm
    have hf {h : HalfEdge V Γ.monomial J} (hh : (Γ.partner h).isSome = true) :
        ((Γ.partner h).get hh).field = h.field.swap := Γ.field_partner (Option.some_get hh).symm
    have hm {P : HalfEdge V Γ.monomial J → Bool} {h} (hh : h ∈ Finset.univ.filter fun h =>
        (P h && (Γ.partner h).isSome) = true) : P h = true ∧ (Γ.partner h).isSome = true :=
      Bool.and_eq_true_iff.1 (Finset.mem_filter.1 hh).2
    refine Finset.card_bij' (fun h hh => (Γ.partner h).get (hm hh).2)
      (fun h hh => (Γ.partner h).get (hm hh).2) (fun h hh => ?_) (fun h hh => ?_)
      (fun h hh => ?_) fun h hh => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.and_eq_true_iff.2 ⟨?_, ?_⟩⟩
      · rw [hf, Sum.isRight_swap]
        exact (hm hh).1
      · rw [ho]
        rfl
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.and_eq_true_iff.2 ⟨?_, ?_⟩⟩
      · rw [hf, Sum.isLeft_swap]
        exact (hm hh).1
      · rw [ho]
        rfl
    · exact Option.get_of_eq_some _ (ho (hm hh).2)
    · exact Option.get_of_eq_some _ (ho (hm hh).2)
  have h3 : Γ.halfEdges.length =
      (Γ.halfEdges.filter fun h => h.field.isLeft && (Γ.partner h).isSome).length +
      (Γ.halfEdges.filter fun h => h.field.isRight && (Γ.partner h).isSome).length +
      Γ.leaves.length := by
    rw [FeynmanGraph.leaves]
    induction Γ.halfEdges with
    | nil => rfl
    | cons h l ih =>
      simp only [List.filter_cons, List.length_cons, ih]
      rcases Option.eq_none_or_eq_some (Γ.partner h) with e | ⟨h', e⟩ <;>
        cases hl : h.field <;> simp [e] <;> omega
  omega

/-- The edges are the joined half-edges `A`, each with its partner. -/
theorem mem_edges {e : HalfEdge V Γ.monomial J × HalfEdge V Γ.monomial J} :
    e ∈ Γ.edges ↔ e.1.field.isLeft ∧ Γ.partner e.1 = some e.2 := by
  obtain ⟨h, h'⟩ := e
  refine List.mem_filterMap.trans ⟨?_, fun hh => ⟨h, mem_halfEdges Γ h, ?_⟩⟩
  · rintro ⟨a, -, ha⟩
    split_ifs at ha with hl
    obtain ⟨b, hb, hab⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨rfl, rfl⟩ := Prod.mk_inj.1 hab
    exact ⟨hl, hb⟩
  · rw [if_pos hh.1, show Γ.partner h = some h' from hh.2]
    rfl

/-- The leaves are the half-edges that are not joined. -/
theorem mem_leaves {h : HalfEdge V Γ.monomial J} : h ∈ Γ.leaves ↔ Γ.partner h = none := by
  rw [FeynmanGraph.leaves, List.mem_filter, Option.isNone_iff_eq_none]
  exact and_iff_right (mem_halfEdges Γ h)

end Order

section Lone

variable {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool}

/-- A graph with one bulk vertex and no boundary fields has no edges. -/
theorem partner_lone (Γ : CollapsingGraph V inA 0 (![] : Fin 0 → List ι)) (h) :
    Γ.partner h = none := by
  rcases Option.eq_none_or_eq_some (Γ.partner h) with e | ⟨h', e⟩
  · exact e
  · have hv : ∀ x : HalfEdge V Γ.monomial fun b : Fin 0 => (inA, (![] : Fin 0 → List ι) b),
        x.vertex = Sum.inl 0 := by
      rintro (⟨v, _⟩ | ⟨b, _⟩)
      · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) v 0)
      · exact b.elim0
    exact absurd ((hv h').trans (hv h).symm) (Γ.vertex_partner e)

/-- **A vertex alone collapses to a point of `∂₁M` if and only if all its fields are `B`**, and to a
point of `∂₂M` if and only if all are `A`. -/
theorem exists_lone_iff (t : V.Monomial) :
    (∃ Γ : CollapsingGraph V inA 0 (![] : Fin 0 → List ι), Γ.monomial 0 = t) ↔
      ∀ p, (V.field t p).isRight = inA := by
  constructor
  · rintro ⟨Γ, rfl⟩ p
    exact Γ.field_leaf (Sum.inl ⟨0, p⟩) (partner_lone Γ _)
  · refine fun h => ⟨⟨⟨⟨fun _ => t, fun b => b.elim0, fun _ => none,
      fun e => (Option.some_ne_none _ e.symm).elim, fun e => (Option.some_ne_none _ e.symm).elim⟩,
      fun e => (Option.some_ne_none _ e.symm).elim⟩, ?_⟩, rfl⟩
    rintro (⟨v, p⟩ | ⟨b, _⟩) -
    · exact h p
    · exact b.elim0

end Lone

section OneVertex

variable {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {m : ℕ}

open Classical in
/-- The subgraph of one bulk vertex with the monomial `t`, whose fields at the places `e` are joined
to boundary vertices with one field each. -/
def oneVertex (t : V.Monomial) (i : Fin m → ι) (e : Fin m ↪ Fin (V.arity t))
    (he : ∀ b, V.field t (e b) = bif inA then Sum.inl (i b) else Sum.inr (i b))
    (hl : ∀ p, p ∉ Set.range e → (V.field t p).isRight = inA) :
    CollapsingGraph V inA 0 fun b => [i b] where
  monomial _ := t
  word_ne_nil _ := List.cons_ne_nil _ _
  partner
    | Sum.inl h => if hp : ∃ b, e b = h.2 then some (Sum.inr ⟨hp.choose, (0 : Fin 1)⟩) else none
    | Sum.inr h => some (Sum.inl ⟨0, e h.1⟩)
  partner_partner := by
    rintro (⟨v, p⟩ | ⟨b, q⟩) h' hh
    · dsimp only at hh
      split_ifs at hh with hp
      obtain rfl := Option.some.inj hh
      obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show some (Sum.inl (⟨0, e hp.choose⟩ : Σ _ : Fin (0 + 1), Fin (V.arity t))) = _
      rw [hp.choose_spec]
    · obtain rfl := Option.some.inj hh
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have hp : ∃ b', e b' = e b := ⟨b, rfl⟩
      refine (dif_pos hp).trans ?_
      rw [e.injective hp.choose_spec]
  field_partner := by
    rintro (⟨v, p⟩ | ⟨b, q⟩) h' hh
    · dsimp only at hh
      split_ifs at hh with hp
      obtain rfl := Option.some.inj hh
      have h := hp.choose_spec
      simp only [FeynmanGraph.HalfEdge.field]
      rw [show V.field t p = V.field t (e hp.choose) from congrArg _ h.symm, he]
      cases inA <;> simp
    · obtain rfl := Option.some.inj hh
      simp only [FeynmanGraph.HalfEdge.field, he]
      cases inA <;> simp
  vertex_partner := by
    rintro (⟨v, p⟩ | ⟨b, q⟩) h' hh
    · dsimp only at hh
      split_ifs at hh with hp
      obtain rfl := Option.some.inj hh
      exact Sum.inr_ne_inl
    · obtain rfl := Option.some.inj hh
      exact Sum.inl_ne_inr
  field_leaf := by
    rintro (⟨v, p⟩ | ⟨b, q⟩) hh
    · dsimp only at hh
      split_ifs at hh with hp
      exact hl p fun ⟨b, hb⟩ => hp ⟨b, hb⟩
    · exact absurd hh (Option.some_ne_none _)

variable {t : V.Monomial} {i : Fin m → ι} {e : Fin m ↪ Fin (V.arity t)}
  {he : ∀ b, V.field t (e b) = bif inA then Sum.inl (i b) else Sum.inr (i b)}
  {hl : ∀ p, p ∉ Set.range e → (V.field t p).isRight = inA}

open Classical in
/-- Its leaves are the other fields. -/
theorem leaves_oneVertex : (oneVertex t i e he hl).leaves =
    ((List.finRange (V.arity t)).filter fun p => p ∉ Set.range e).map fun p => Sum.inl ⟨0, p⟩ := by
  have h1 : ∀ p : Fin (V.arity t), ((oneVertex t i e he hl).partner (Sum.inl ⟨0, p⟩)).isNone =
      decide (p ∉ Set.range e) := fun p => by
    by_cases hp : ∃ b, e b = p
    · rw [show (oneVertex t i e he hl).partner (Sum.inl ⟨0, p⟩) = _ from dif_pos hp]
      refine Eq.symm ?_
      exact decide_eq_false (not_not_intro hp)
    · rw [show (oneVertex t i e he hl).partner (Sum.inl ⟨0, p⟩) = _ from dif_neg hp]
      refine Eq.symm ?_
      exact decide_eq_true hp
  have h2 : ∀ h ∈ ((List.finRange m).map Sum.inr).flatMap
      (FeynmanGraph.halfEdgesAt V (oneVertex t i e he hl).monomial fun b => (inA, [i b])),
      ¬ ((oneVertex t i e he hl).partner h).isNone = true := by
    intro h hh
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hh
    obtain ⟨_, ⟨b, rfl⟩, hh⟩ := hh
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hh
    exact Bool.false_ne_true
  have h3 : ((List.finRange (0 + 1)).map Sum.inl).flatMap (FeynmanGraph.halfEdgesAt V
      (oneVertex t i e he hl).monomial fun b => (inA, [i b])) =
        (List.finRange (V.arity t)).map fun p => Sum.inl ⟨0, p⟩ := List.append_nil _
  rw [FeynmanGraph.leaves, FeynmanGraph.halfEdges, List.flatMap_append, List.filter_append,
    List.filter_eq_nil_iff.2 h2, List.append_nil, h3, List.filter_map]
  exact congrArg (List.map _) (List.filter_congr fun p _ => h1 p)


/-- One vertex makes no loops. -/
theorem loops_one {I : Fin m → List ι} (Γ : CollapsingGraph V inA 0 I) : Γ.loops = 0 := by
  rw [CollapsingGraph.loops, Nat.cast_zero, sub_zero, Nat.cast_eq_zero, List.countP_eq_zero]
  rintro ⟨h, h'⟩ he hh
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hh
  obtain ⟨a, rfl⟩ := Sum.isLeft_iff.1 h1
  obtain ⟨a', rfl⟩ := Sum.isLeft_iff.1 h2
  exact Γ.vertex_partner ((mem_edges Γ.toFeynmanGraph).1 he).2
    (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _))

open Classical in
/-- Its word is that of the other fields. -/
theorem word_oneVertex : (oneVertex t i e he hl).word =
    ((List.finRange (V.arity t)).filter fun p => p ∉ Set.range e).map fun p =>
      (V.field t p).elim id id := by
  rw [CollapsingGraph.word, leaves_oneVertex, List.map_map]
  rfl

open Classical in
/-- The leaves are as many as the fields less the edges. -/
theorem length_leaves_oneVertex : (oneVertex t i e he hl).leaves.length + m = V.arity t := by
  rw [leaves_oneVertex, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange _).filter _), List.toFinset_filter, List.toFinset_finRange]
  have h : (Finset.univ.filter fun p => p ∈ Set.range e).card = m := by
    rw [show (Finset.univ.filter fun p => p ∈ Set.range e) = Finset.univ.map e from
      Finset.ext fun p => by simp, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h' := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun p => p ∈ Set.range e
  rw [h, Finset.card_univ, Fintype.card_fin] at h'
  refine (add_comm _ _).trans (Eq.trans (congrArg (m + Finset.card ·) ?_) h')
  exact Finset.filter_congr fun p _ => by simp

/-- All leaves stand for derivatives. -/
theorem derivatives_oneVertex :
    (oneVertex t i e he hl).derivatives = (oneVertex t i e he hl).leaves.length := by
  rw [CollapsingGraph.derivatives, leaves_oneVertex]
  refine List.countP_eq_length.2 fun h hh => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hh
  rfl

/-- There is an edge for each boundary field. -/
theorem length_edges_oneVertex : (oneVertex t i e he hl).edges.length = m := by
  have h1 := two_mul_length_edges (oneVertex t i e he hl).toFeynmanGraph
  have h2 := length_leaves_oneVertex (t := t) (i := i) (e := e) (he := he) (hl := hl)
  have h3 : (oneVertex t i e he hl).halfEdges.length = V.arity t + m := by
    have ha : ∀ l : List (Fin m), ((l.map Sum.inr).flatMap (halfEdgesAt V
        (oneVertex t i e he hl).monomial fun b => (inA, [i b]))).length = l.length := fun l => by
      induction l with
      | nil => rfl
      | cons b l ih => exact congrArg Nat.succ ih
    rw [FeynmanGraph.halfEdges, List.flatMap_append, List.length_append, ha, List.length_finRange]
    refine congrArg (· + m) ((congrArg List.length (List.append_nil _)).trans ?_)
    exact (List.length_map _).trans List.length_finRange
  omega

/-- The form on the boundary has the degree of the coefficient. -/
theorem formDegree_oneVertex : (oneVertex t i e he hl).formDegree = V.coeffDegree t := by
  rw [CollapsingGraph.formDegree, length_edges_oneVertex, CollapsingGraph.fibreDim]
  simp [oneVertex]

end OneVertex

section Bracket

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] (b : Module.Basis ι ℝ 𝔤)

/-- The vertex `B_i A^j A^k` of BF theory at `∂₁M`, with the fields `𝔸^j` and `𝔸^k` on the boundary.
-/
def bracket (i j k : ι) : CollapsingGraph (BFLikeTheory.bf n M b) true 0
    fun c => [(![j, k] : Fin 2 → ι) c] :=
  oneVertex (V := BFLikeTheory.bf n M b) (i, j, k) ![j, k] (Fin.succEmb 2)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) fun p hp => by
      refine Fin.cases (fun _ => rfl) (fun q hq => absurd ⟨q, rfl⟩ hq) p hp

/-- It leaves a derivative by `𝔸^i`. -/
theorem word_bracket (i j k : ι) : (bracket (n := n) (M := M) b i j k).word = [i] := by
  classical
  have h : (List.finRange 3).filter (fun p => p ∉ Set.range (Fin.succEmb 2)) = [0] := by
    simp [List.finRange]
  exact (word_oneVertex (V := BFLikeTheory.bf n M b) (t := (i, j, k))).trans
    (congrArg (List.map _) h)

end Bracket

section Chain

variable {k : ℕ} (Γ : CollapsingGraph (quadratic n M) true k (![] : Fin 0 → List Unit))

/-- In the theory with the term `B A` and without boundary fields each vertex has an edge to the
next. -/
theorem length_edges_quadratic : Γ.edges.length = k + 1 := by
  have hA : ∀ v : Fin (k + 1), (Γ.partner (Sum.inl ⟨v, (1 : Fin 2)⟩)).isSome := fun v => by
    rw [Option.isSome_iff_ne_none]
    exact fun h => Bool.false_ne_true (Γ.field_leaf _ h)
  have h : ∀ l : List (Fin (k + 1)), (((l.map Sum.inl).flatMap (halfEdgesAt (quadratic n M)
      Γ.monomial fun b : Fin 0 => (true, (![] : Fin 0 → List Unit) b))).filterMap fun h =>
        if h.field.isLeft then (Γ.partner h).map fun h' => (h, h') else none).length =
          l.length := fun l => by
    induction l with
    | nil => rfl
    | cons v l ih =>
      obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 (hA v)
      rw [List.map_cons, List.flatMap_cons, List.filterMap_append, List.length_append, ih,
        show halfEdgesAt (quadratic n M) Γ.monomial (fun b : Fin 0 =>
          (true, (![] : Fin 0 → List Unit) b)) (Sum.inl v) =
            [Sum.inl ⟨v, (0 : Fin 2)⟩, Sum.inl ⟨v, (1 : Fin 2)⟩] from rfl,
        List.filterMap_cons_none (by rfl), add_comm]
      exact congrArg (l.length + ·) (congrArg List.length (List.filterMap_cons_some
        (f := fun h : HalfEdge (quadratic n M) Γ.monomial _ =>
          if h.field.isLeft then (Γ.partner h).map fun h' => (h, h') else none)
        (a := Sum.inl ⟨v, (1 : Fin 2)⟩) (l := [])
        ((if_pos rfl).trans (congrArg (Option.map _) e))))
  rw [FeynmanGraph.edges, FeynmanGraph.halfEdges, List.finRange_zero, List.map_nil,
    List.append_nil]
  exact (h (List.finRange (k + 1))).trans List.length_finRange

/-- **A closed chain has one loop.** -/
theorem loops_quadratic : Γ.loops = 1 := by
  have hl : ∀ x : HalfEdge (quadratic n M) Γ.monomial fun b : Fin 0 =>
      (true, (![] : Fin 0 → List Unit) b), x.isLeft := by
    rintro (_ | ⟨b, _⟩)
    · rfl
    · exact b.elim0
  rw [CollapsingGraph.loops, List.countP_eq_length.2 fun e _ => by simp [hl],
    length_edges_quadratic]
  push_cast
  ring

/-- It has no leaves. -/
theorem leaves_quadratic : Γ.leaves = [] := by
  have h1 := two_mul_length_edges Γ.toFeynmanGraph
  have h2 : ∀ l : List (Fin (k + 1)), ((l.map Sum.inl).flatMap (halfEdgesAt (quadratic n M)
      Γ.monomial fun b : Fin 0 => (true, (![] : Fin 0 → List Unit) b))).length = 2 * l.length :=
    fun l => by
      induction l with
      | nil => rfl
      | cons v l ih =>
        rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.length_cons, mul_add,
          add_comm]
        rfl
  have h3 : Γ.halfEdges.length = 2 * (k + 1) := by
    rw [FeynmanGraph.halfEdges, List.finRange_zero, List.map_nil, List.append_nil]
    exact (h2 (List.finRange (k + 1))).trans (congrArg _ List.length_finRange)
  rw [h3, length_edges_quadratic] at h1
  exact List.length_eq_zero_iff.1 (by omega)

end Chain

section Degrees

/-- **The sign of a word of fields `A`** is that of reversing as many factors of degree `d`. -/
theorem wordSign_true {α : Type} {l : List α} (h : l.Nodup) :
    wordSign n true l.length = reorderingSign (fun _ => (n : ℤ) + 1) l l.reverse := by
  classical
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 h
    have h1 : ∀ x ∈ l, (l.reverse ++ [a]).idxOf x = l.reverse.idxOf x := fun x hx =>
      List.idxOf_append_of_mem (List.mem_reverse.2 hx)
    have h2 : (l.reverse ++ [a]).idxOf a = l.length := by
      rw [List.idxOf_append_of_notMem fun h => ha (List.mem_reverse.1 h), List.length_reverse,
        List.idxOf_cons_self, add_zero]
    have h3 : (l.map fun x => ((n : ℤ) + 1, (l.reverse ++ [a]).idxOf x)) =
        l.map fun x => ((n : ℤ) + 1, l.reverse.idxOf x) :=
      List.map_congr_left fun x hx => by rw [h1 x hx]
    have h4 : ∀ y ∈ l.map fun x => ((n : ℤ) + 1, l.reverse.idxOf x), y.2 < l.length := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact (List.idxOf_lt_length_iff.2 (List.mem_reverse.2 hx)).trans_eq List.length_reverse
    rw [reorderingSign, List.map_cons, List.reverse_cons, h2, h3, sortingSign_cons,
      crossParity_eq_mul (by simpa using h4), ← show _ = sortingSign _ from ih hl, wordSign,
      wordSign, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
    have h5 : degreeTotal (l.map fun x => ((n : ℤ) + 1, l.reverse.idxOf x)) =
        l.length * (n + 1) := by
      simp [degreeTotal, Function.comp_def]
    obtain ⟨c, hc⟩ := Int.even_mul_succ_self n
    refine ⟨-(c * l.length), ?_⟩
    rw [h5, List.length_cons, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [degreeTotal, if_true]
    push_cast
    simp
    linear_combination (-l.length : ℤ) * hc

/-- The dimension of the space of relative positions. -/
theorem finrank_configurationVector {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {k m : ℕ}
    {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I) :
    Module.finrank ℝ (ConfigurationVector n k m) = Γ.fibreDim := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp [CollapsingGraph.fibreDim]

/-- Without boundary fields every leaf stands for a derivative. -/
theorem derivatives_eq_length {V : BFLikeTheory n M (1 : ι → ℤ)} {inA : Bool} {k : ℕ}
    (Γ : CollapsingGraph V inA k (![] : Fin 0 → List ι)) : Γ.derivatives = Γ.leaves.length := by
  refine List.countP_eq_length.2 fun h _ => ?_
  rcases h with _ | ⟨b, _⟩
  · rfl
  · exact b.elim0

end Degrees

section Form

open MeasureTheory

set_option maxSynthPendingDepth 3

variable {P : PolarisedManifold n} (W : ResidualSpace P) {V : BFLikeTheory n P.M (1 : ι → ℤ)}
  {inA : Bool} {k m : ℕ} {I : Fin m → List ι} (Γ : CollapsingGraph V inA k I)

/-- **The form lives on the part of the boundary where the subgraph collapses.** -/
theorem collapseForm_eq_zero_of_notMem {y : P.N}
    (hy : y ∉ (bif inA then P.aPart else P.aPartᶜ)) : W.collapseForm Γ y = 0 :=
  if_neg hy

/-- **A vertex whose coefficient vanishes on the boundary does not contribute.** -/
theorem collapseForm_eq_zero {v : Fin (k + 1)}
    (h : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (V.coeff (Γ.monomial v)) = 0) :
    W.collapseForm Γ = 0 := by
  funext y
  by_cases hy : y ∈ (bif inA then P.aPart else P.aPartᶜ)
  · refine (if_pos hy).trans ?_
    have hz : ∀ u, fibreContraction Γ.formDegree relativeFrame (W.collapseFactors Γ y u) = 0 :=
      fun u => ContinuousAlternatingMap.ext fun w => by
        rw [fibreContraction_apply]
        refine wedgeValue_eq_zero_of_mem (q := V.coeffDegree (Γ.monomial v))
          (List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_finRange v, ?_⟩)) _
        rw [h]
        rfl
    have hI : ∫ u in relativeDomain m, fibreContraction Γ.formDegree relativeFrame
        (W.collapseFactors Γ y u) = 0 := by simp only [hz, integral_zero]
    exact (congrArg (_ • ·) hI).trans
      (smul_zero (A := EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ) _)
  · exact if_neg hy

/-- **A top form does not contribute**, such as the term `v f(B)` of Yang–Mills theory on a surface.
-/
theorem collapseForm_of_top {v : Fin (k + 1)} (h : V.coeffDegree (Γ.monomial v) = n + 1) :
    W.collapseForm Γ = 0 := by
  have hlt : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) < V.coeffDegree (Γ.monomial v) := by
    rw [finrank_euclideanSpace_fin, h]
    exact n.lt_succ_self
  exact collapseForm_eq_zero W Γ (funext fun y =>
    ContinuousAlternatingMap.eq_zero_of_finrank_lt hlt _)

theorem degreeSum_collapseFactors (y : P.N) (u : ConfigurationVector n k m) :
    degreeSum (W.collapseFactors Γ y u) =
      (∑ v, V.coeffDegree (Γ.monomial v)) + Γ.edges.length * n := by
  rw [W.collapseFactors_eq, degreeSum_append, degreeSum_map_comp, Γ.degreeSum_boundaryCoefficients,
    degreeSum_map_mk (V := CollapseSpace n k m) Γ.edges (fun _ => n), List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- **The form vanishes if the propagators do not fill the fibre**, so for the most part where
vertices are not joined. -/
theorem collapseForm_eq_zero_of_lt (h : Γ.edges.length * n < Γ.fibreDim) :
    W.collapseForm Γ = 0 := by
  funext y
  by_cases hy : y ∈ (bif inA then P.aPart else P.aPartᶜ)
  · refine (if_pos hy).trans ?_
    have hz : ∀ u, fibreContraction Γ.formDegree relativeFrame (W.collapseFactors Γ y u) = 0 :=
      fun u => ContinuousAlternatingMap.ext fun w => by
        rw [fibreContraction_apply]
        by_cases hd : Γ.formDegree < ∑ v, V.coeffDegree (Γ.monomial v)
        · rw [W.collapseFactors_eq]
          exact wedgeValue_append_frame_eq_zero _ _ (by rwa [Γ.degreeSum_boundaryCoefficients]) w _
        · refine wedgeValue_of_degreeSum_ne ?_ _
          rw [degreeSum_collapseFactors]
          rw [CollapsingGraph.formDegree] at hd ⊢
          rw [CollapsingGraph.fibreDim] at hd h ⊢
          omega
    have hI : ∫ u in relativeDomain m, fibreContraction Γ.formDegree relativeFrame
        (W.collapseFactors Γ y u) = 0 := by simp only [hz, integral_zero]
    exact (congrArg (_ • ·) hI).trans
      (smul_zero (A := EuclideanSpace ℝ (Fin n) [⋀^Fin Γ.formDegree]→L[ℝ] ℝ) _)
  · exact if_neg hy

/-- **A vertex whose joined fields go to one boundary field each has the form of its coefficient**,
up to sign; so the boundary operator is the standard quantisation of the boundary action for such
vertices. -/
theorem collapseForm_star (Γ : CollapsingGraph V inA 0 I) (hn : n ≠ 0 ∨ m ≤ 1)
    (hΓ : Γ.edges.map (fun e =>
        bif inA then (e.1.vertex, e.2.vertex) else (e.2.vertex, e.1.vertex)) =
      (List.finRange m).map fun b => (Sum.inl 0, Sum.inr b))
    {y : P.N} (hy : y ∈ (bif inA then P.aPart else P.aPartᶜ))
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm Γ y w = ((Γ.sign : ℤ) : ℝ) * (bif inA then (-1) ^ ((n + 1) * m) else 1) *
      wedgeValue (Γ.boundaryCoefficients y) w :=
  W.collapseForm_star Γ hn hΓ hy w

/-- **One vertex alone has the form of its coefficient**, restricted to the boundary, up to sign. -/
theorem collapseForm_lone (Γ : CollapsingGraph V inA 0 (![] : Fin 0 → List ι)) {y : P.N}
    (hy : y ∈ (bif inA then P.aPart else P.aPartᶜ))
    (w : Fin Γ.formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm Γ y w = ((Γ.sign : ℤ) : ℝ) * wedgeValue (Γ.boundaryCoefficients y) w := by
  have he : Γ.edges = [] := by
    refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    exact Option.some_ne_none _
      (((mem_edges Γ.toFeynmanGraph).1 he).2.symm.trans (partner_lone Γ _))
  rw [W.collapseForm_star Γ (Or.inr zero_le_one) (by rw [he]; rfl) hy]
  simp

end Form

section Heisenberg

variable {P : PolarisedManifold n} (W : ResidualSpace P) {y : P.N}

/-- **The term `A⁰ A¹ B₂` collapses to `∂₁M` with the form one**, its fields `A` joined to the
boundary. -/
theorem collapseForm_vertexA (hn : n ≠ 0) (hy : y ∈ P.aPart)
    (w : Fin (Heisenberg.vertexA n P.M).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (Heisenberg.vertexA n P.M) y w = 1 :=
  Heisenberg.collapseForm_vertexA W hn hy w

/-- **It collapses to `∂₂M` with the form minus one**, its field `B` joined to the boundary. -/
theorem collapseForm_vertexB (hy : y ∈ P.aPartᶜ)
    (w : Fin (Heisenberg.vertexB n P.M).formDegree → EuclideanSpace ℝ (Fin n)) :
    W.collapseForm (Heisenberg.vertexB n P.M) y w = -1 :=
  Heisenberg.collapseForm_vertexB W hy w

end Heisenberg

end

end FieldTheoryResults.BVBFV.CollapsingGraphSanity
