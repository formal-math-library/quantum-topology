/-
Two vertices of BF theory of the affine Lie algebra, joined by one edge.
-/
import Canon.FieldTheory.BVBFV.GraphOrder
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CubicBracket

/-!
# Two vertices joined by one edge

BF theory of the two-dimensional Lie algebra with `[e₀, e₁] = c e₀` has the single monomial
`c A⁰ A¹ B₀`.  An edge between two of its vertices joins `A⁰` to `B₀`, so two vertices have only one
graph with an edge from the first to the second.

* `FieldTheoryResults.BVBFV.BulkFaceExample.affine`: the theory.
* `FieldTheoryResults.BVBFV.BulkFaceExample.graph`: the graph.
* `FieldTheoryResults.BVBFV.BulkFaceExample.sum_graphs`: it is the only one with its leaves.
* `FieldTheoryResults.BVBFV.BulkFaceExample.reorderingSign_graph`: its Koszul sign.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.BulkFaceExample

open _root_.BVBFV

/-- Exchanging two odd factors. -/
theorem sortingSign_exchange {α : Type*} [LinearOrder α] (m : ℤ) {x y z u : α} (hxy : x ≠ y)
    (hxz : x ≠ z) (hxu : x ≠ u) (hyu : y ≠ u) (hzu : z ≠ u) :
    sortingSign [((1 : ℤ), u), (m, y), (1, z), (1, x)] =
      -sortingSign [((1 : ℤ), x), (m, y), (1, z), (1, u)] := by
  have hc : ∀ (a b : α) (c : ℤ), a ≠ b → (if a < b then c else 0) = c - if b < a then c else 0 := by
    intro a b c h
    rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]
  rw [sortingSign, sortingSign, ← Int.negOnePow_succ, Int.negOnePow_eq_iff, sortingParity_four,
    sortingParity_four]
  simp only [one_mul, mul_one]
  rw [hc y u _ hyu, hc z u _ hzu, hc x u _ hxu, hc x y _ hxy, hc x z _ hxz]
  exact ⟨m + 1 - (if u < y then m else 0) - (if u < z then 1 else 0) - (if u < x then 1 else 0) -
    (if y < x then m else 0) - (if z < x then 1 else 0), by ring⟩

/-- The monomial. -/
abbrev letters : Fin 3 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]

section Theory

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The interaction `c A⁰ A¹ B₀` satisfies the master equation. -/
theorem masterCoefficient_affine (c : ℝ) (w : List (Fin 2 ⊕ Fin 2)) (x : M) (q : ℕ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient (1 : Fin 2 → ℤ) (fun _ : Unit => 3) (fun _ => letters)
      (fun _ => ⟨0, constantForm c x⟩) w v = 0 := by
  unfold masterCoefficient
  rw [shiftedDegree_one]
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a = 0 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := hab
    refine self_eq_neg.1 ?_
    rw [← Finset.sum_neg_distrib]
    let e : Equiv.Perm ({p : Fin 3 // p ≠ 0} ⊕ {p : Fin 3 // p ≠ 2}) :=
      Equiv.swap (Sum.inl ⟨1, by decide⟩) (Sum.inr ⟨1, by decide⟩)
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun σ => ?_
    set τ := e.arrowCongr (Equiv.refl (Fin w.length)) σ with hτ
    have h1 : τ (Sum.inl ⟨1, by decide⟩) = σ (Sum.inr ⟨1, by decide⟩) := rfl
    have h2 : τ (Sum.inr ⟨1, by decide⟩) = σ (Sum.inl ⟨1, by decide⟩) := rfl
    have h3 : τ (Sum.inl ⟨2, by decide⟩) = σ (Sum.inl ⟨2, by decide⟩) := rfl
    have h4 : τ (Sum.inr ⟨0, by decide⟩) = σ (Sum.inr ⟨0, by decide⟩) := rfl
    have ha : ∀ Q : {p : Fin 3 // p ≠ 0} → Prop,
        (∀ p, Q p) ↔ Q ⟨1, by decide⟩ ∧ Q ⟨2, by decide⟩ := fun Q =>
      ⟨fun h => ⟨h _, h _⟩, fun h p => by
        obtain ⟨p, hp⟩ := p
        fin_cases p
        exacts [absurd rfl hp, h.1, h.2]⟩
    have hb : ∀ Q : {p : Fin 3 // p ≠ 2} → Prop,
        (∀ p, Q p) ↔ Q ⟨0, by decide⟩ ∧ Q ⟨1, by decide⟩ := fun Q =>
      ⟨fun h => ⟨h _, h _⟩, fun h p => by
        obtain ⟨p, hp⟩ := p
        fin_cases p
        exacts [h.1, h.2, absurd rfl hp]⟩
    have hτb : Function.Bijective τ ↔ Function.Bijective σ :=
      Function.Bijective.of_comp_iff σ e.symm.bijective
    simp only [ha, hb, h1, h2, h3, h4, hτb, sortingSign_product_list]
    split_ifs with h h' h'
    · have hne : ∀ {a b}, a ≠ b → σ a ≠ σ b := fun hab hs => hab (h.2.1.1 hs)
      have hx : sortingSign
          [(fieldDegree n (letters (Fin.succAbove 0 0)), τ (Sum.inl (finSuccAboveEquiv 0 0))),
            (fieldDegree n (letters (Fin.succAbove 0 1)), τ (Sum.inl (finSuccAboveEquiv 0 1))),
            (fieldDegree n (letters (Fin.succAbove 2 0)), τ (Sum.inr (finSuccAboveEquiv 2 0))),
            (fieldDegree n (letters (Fin.succAbove 2 1)), τ (Sum.inr (finSuccAboveEquiv 2 1)))] =
          -sortingSign
          [(fieldDegree n (letters (Fin.succAbove 0 0)), σ (Sum.inl (finSuccAboveEquiv 0 0))),
            (fieldDegree n (letters (Fin.succAbove 0 1)), σ (Sum.inl (finSuccAboveEquiv 0 1))),
            (fieldDegree n (letters (Fin.succAbove 2 0)), σ (Sum.inr (finSuccAboveEquiv 2 0))),
            (fieldDegree n (letters (Fin.succAbove 2 1)), σ (Sum.inr (finSuccAboveEquiv 2 1)))] :=
        sortingSign_exchange (fieldDegree n (letters 2))
          (x := σ (Sum.inl ⟨1, by decide⟩)) (y := σ (Sum.inl ⟨2, by decide⟩))
          (z := σ (Sum.inr ⟨0, by decide⟩)) (u := σ (Sum.inr ⟨1, by decide⟩))
          (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
      rw [hx]
      simp only [mul_neg, Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    · exact absurd ⟨h.1, h.2.1, ⟨h.2.2.2.2, h.2.2.1.2⟩, h.2.2.2.1, h.2.2.1.1⟩ h'
    · exact absurd ⟨h'.1, h'.2.1, ⟨h'.2.2.2.2, h'.2.2.1.2⟩, h'.2.2.2.1, h'.2.2.1.1⟩ h
    · exact neg_zero.symm
  · refine Finset.sum_eq_zero fun σ _ => if_neg fun h => hab ?_
    exact (by decide : ∀ a b, (∃ i, letters a = Sum.inl i ∧ letters b = Sum.inr i) →
      a = 0 ∧ b = 2) a b h.1

variable (n M) [IsManifold (𝓡∂ (n + 1)) ∞ M]

/-- **BF theory of the affine Lie algebra**, with the single monomial `c A⁰ A¹ B₀`. -/
abbrev affine (c : ℝ) : BFLikeTheory n M (1 : Fin 2 → ℤ) where
  Monomial := Unit
  arity _ := 3
  field _ := letters
  coeffDegree _ := 0
  coeff _ := constantForm c
  degree_eq _ := by simp [Fin.sum_univ_three, shiftedDegree]; ring
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _
  masterEquation w x q v := masterCoefficient_affine c w x q v

end Theory

section Graph

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] (c : ℝ)

/-- The half-edges of two vertices. -/
abbrev Half : Type :=
  FeynmanGraph.HalfEdge (affine n M c) (fun _ : Fin 2 => ()) (![] : Fin 0 → Bool × List (Fin 2))

/-- The graphs with two vertices in the bulk. -/
abbrev PairGraph : Type :=
  FeynmanGraph (affine n M c) 2 (![] : Fin 0 → Bool × List (Fin 2))

variable {n M c}

/-- The half-edge of the field `p` at the vertex `a`. -/
abbrev half (a : Fin 2) (p : Fin 3) : Half n M c :=
  Sum.inl ⟨a, p⟩

/-- The vertex of a half-edge. -/
abbrev vertexOf (h : Half n M c) : Fin 2 :=
  h.vertex.elim id Fin.elim0

/-- Every half-edge belongs to a field at a vertex. -/
theorem exists_eq_half (h : Half n M c) : ∃ a p, h = half a p := by
  rcases h with ⟨a, p⟩ | ⟨b, _⟩
  · exact ⟨a, p, rfl⟩
  · exact b.elim0

/-- Different fields have different half-edges. -/
theorem half_eq_iff {a a' : Fin 2} {p p' : Fin 3} :
    (half a p : Half n M c) = half a' p' ↔ a = a' ∧ p = p' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h' := Sum.inl_injective h
  exact ⟨congrArg Sigma.fst h', congrArg (fun z : (_ : Fin 2) × Fin 3 => z.2) h'⟩

/-- A half-edge is determined by its field and its vertex. -/
theorem eq_of_field {h h' : Half n M c} (hf : h.field = h'.field) (hv : vertexOf h = vertexOf h') :
    h = h' := by
  obtain ⟨a, p, rfl⟩ := exists_eq_half h
  obtain ⟨a', p', rfl⟩ := exists_eq_half h'
  obtain rfl : a = a' := hv
  have hp : ∀ p p' : Fin 3, letters p = letters p' → p = p' := by decide
  rw [hp p p' hf]

variable (n M c) in
open Classical in
/-- **The graph** with one edge, from the first vertex to the second. -/
def graph : PairGraph n M c where
  monomial _ := ()
  word_ne_nil b := b.elim0
  partner h := if h = half 0 0 then some (half 1 2) else
    if h = half 1 2 then some (half 0 0) else none
  partner_partner {h h'} e := by
    split_ifs at e with h1 h2
    · cases e; subst h1; simp [half]
    · cases e; subst h2; simp [half]
  field_partner {h h'} e := by
    split_ifs at e with h1 h2
    · cases e; subst h1; rfl
    · cases e; subst h2; rfl
  vertex_partner {h h'} e := by
    split_ifs at e with h1 h2
    · cases e; subst h1; simp [half, FeynmanGraph.HalfEdge.vertex]
    · cases e; subst h2; simp [half, FeynmanGraph.HalfEdge.vertex]

/-- An edge joins `A⁰` to `B₀`. -/
theorem partner_half (Γ : PairGraph n M c) {a a' : Fin 2} {p p' : Fin 3}
    (h : Γ.partner (half a p) = some (half a' p')) :
    a ≠ a' ∧ (p = 0 ∧ p' = 2 ∨ p = 2 ∧ p' = 0) := by
  have h1 : letters p' = (letters p).swap := Γ.field_partner h
  have h2 := Γ.vertex_partner h
  refine ⟨fun e => h2 (by rw [e]; rfl), ?_⟩
  have h3 : ∀ p p' : Fin 3, letters p' = (letters p).swap → p = 0 ∧ p' = 2 ∨ p = 2 ∧ p' = 0 := by
    decide
  exact h3 p p' h1

/-- The edges from one vertex to another. -/
theorem exists_mem_edges_iff (Γ : PairGraph n M c) (a a' : Fin 2) :
    (∃ e ∈ Γ.edges, vertexOf e.1 = a ∧ vertexOf e.2 = a') ↔
      Γ.partner (half a 0) = some (half a' 2) := by
  constructor
  · rintro ⟨e, he, ha, ha'⟩
    obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 he
    split_ifs at hh with hl
    obtain ⟨h', hh', rfl⟩ := Option.map_eq_some_iff.1 hh
    obtain ⟨b, p, rfl⟩ := exists_eq_half h
    obtain ⟨b', p', rfl⟩ := exists_eq_half h'
    obtain rfl : b = a := ha
    obtain rfl : b' = a' := ha'
    rcases (partner_half Γ hh').2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh'
    · exact absurd hl Bool.false_ne_true
  · intro h
    refine ⟨(half a 0, half a' 2), List.mem_filterMap.2 ⟨half a 0, ?_, ?_⟩, rfl, rfl⟩
    · refine List.mem_flatMap.2 ⟨Sum.inl a,
        List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange a)), ?_⟩
      exact List.mem_map_of_mem (List.mem_finRange (0 : Fin 3))
    · refine (if_pos (by rfl)).trans ?_
      rw [show Γ.partner (half a 0) = _ from h]
      rfl

/-- It is the only graph with an edge from the first vertex to the second and no other one. -/
theorem eq_graph (Γ : PairGraph n M c) (h : ∀ a a', (∃ e ∈ Γ.edges, vertexOf e.1 = a ∧
    vertexOf e.2 = a') ↔ a = 0 ∧ a' = 1) : Γ = graph n M c := by
  simp only [exists_mem_edges_iff] at h
  have h01 := (h 0 1).2 ⟨rfl, rfl⟩
  have h10 : ∀ a a', Γ.partner (half a 0) = some (half a' 2) → a = 0 := fun a a' e =>
    ((h a a').1 e).1
  have hn : ∀ a p, (∀ a', p ≠ 1 → Γ.partner (half a p) ≠ some (half a' (2 - p))) →
      Γ.partner (half a p) = none := by
    intro a p hp
    by_contra hc
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hc
    obtain ⟨a', p', rfl⟩ := exists_eq_half g
    rcases (partner_half Γ hg).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp a' (by decide) hg
    · exact hp a' (by decide) hg
  have hP : ∀ a p, Γ.partner (half a p) = (graph n M c).partner (half a p) := by
    intro a p
    have hg : (graph n M c).partner (half a p) = if (half a p : Half n M c) = half 0 0 then
        some (half 1 2)
      else if (half a p : Half n M c) = half 1 2 then some (half 0 0) else none := rfl
    rw [hg]
    simp only [half_eq_iff]
    fin_cases a <;> fin_cases p
    · exact h01
    · exact hn 0 1 fun _ h => absurd rfl h
    · exact hn 0 2 fun a' _ e => (partner_half Γ e).1 (h10 a' 0 (Γ.partner_partner e)).symm
    · exact hn 1 0 fun a' _ e => absurd (h10 1 a' e) (by decide)
    · exact hn 1 1 fun _ h => absurd rfl h
    · exact Γ.partner_partner h01
  replace hP : Γ.partner = (graph n M c).partner := funext fun g => by
    obtain ⟨a, p, rfl⟩ := exists_eq_half g
    exact hP a p
  rcases Γ with ⟨⟨τ, h0, P, h1, h2⟩, h3⟩
  cases hP
  rfl

/-- The leaves of the graph. -/
theorem partner_graph (a : Fin 2) (p : Fin 3) :
    (graph n M c).partner (half a p) = none ↔ ¬(a = 0 ∧ p = 0) ∧ ¬(a = 1 ∧ p = 2) := by
  have hg : (graph n M c).partner (half a p) = if (half a p : Half n M c) = half 0 0 then
    some (half 1 2) else if (half a p : Half n M c) = half 1 2 then some (half 0 0) else none := rfl
  rw [hg]
  simp only [half_eq_iff]
  split_ifs with h1 h2
  · exact iff_of_false id fun h => h.1 h1
  · exact iff_of_false id fun h => h.2 h2
  · exact iff_of_true rfl ⟨h1, h2⟩

/-- The graph has one edge. -/
theorem edges_graph : (graph n M c).edges = [(half 0 0, half 1 2)] := by
  have hn : ∀ a p, ¬(a = 0 ∧ p = 0) ∧ ¬(a = 1 ∧ p = 2) → (graph n M c).partner (half a p) = none :=
    fun a p => (partner_graph a p).2
  have h0 : (graph n M c).partner (half 0 0) = some (half 1 2) := by simp [graph]
  have hh : (graph n M c).halfEdges =
    [half 0 0, half 0 1, half 0 2, half 1 0, half 1 1, half 1 2] := rfl
  have hl : ∀ a p, (half a p : Half n M c).field = letters p := fun _ _ => rfl
  unfold FeynmanGraph.edges
  rw [hh]
  simp [List.filterMap_nil, hl, h0, hn 0 1 (by decide), hn 1 0 (by decide), hn 1 1 (by decide)]

/-- The vertices and fields of the leaves, with `B₀` first. -/
def place : Fin 4 → Fin 2 × Fin 3 := ![(0, 2), (0, 1), (1, 0), (1, 1)]

/-- These are the fields without the ends of the edge. -/
theorem place_bijective : Function.Injective place ∧
    ∀ a p, ¬(a = 0 ∧ p = 0) ∧ ¬(a = 1 ∧ p = 2) ↔ ∃ i, place i = (a, p) := by
  decide

variable (n M c) in
/-- The leaves of the graph in this order. -/
def leaf : Fin 4 ≃ {h // (graph n M c).partner h = none} :=
  Equiv.ofBijective (fun i => ⟨half (place i).1 (place i).2,
      (partner_graph _ _).2 ((place_bijective.2 _ _).2 ⟨i, rfl⟩)⟩) <| by
    refine ⟨fun i j h => ?_, fun ⟨h, hh⟩ => ?_⟩
    · have h' := half_eq_iff.1 (congrArg Subtype.val h)
      exact place_bijective.1 (Prod.ext h'.1 h'.2)
    · obtain ⟨a, p, rfl⟩ := exists_eq_half h
      obtain ⟨i, hi⟩ := (place_bijective.2 a p).1 ((partner_graph a p).1 hh)
      exact ⟨i, Subtype.ext (congrArg (fun z : Fin 2 × Fin 3 => half z.1 z.2) hi)⟩

/-- The leaves: `B₀` and `A¹` at the first vertex, `A⁰` and `A¹` at the second. -/
abbrev word : List (Fin 2 ⊕ Fin 2) :=
  [Sum.inr 0, Sum.inl 1, Sum.inl 0, Sum.inl 1]

/-- The graph is determined by its leaves. -/
theorem eq_graph_of_leaf {Γ : PairGraph n M c} (σ : Fin 4 ≃ {h // Γ.partner h = none})
    (hσ : ∀ i, (σ i).1 = (leaf n M c i).1) : Γ = graph n M c := by
  have hn : ∀ h : Half n M c, Γ.partner h = none ↔ (graph n M c).partner h = none := fun h => by
    constructor <;> intro e
    · obtain ⟨i, hi⟩ := σ.surjective ⟨h, e⟩
      rw [show h = _ from (congrArg Subtype.val hi).symm.trans (hσ i)]
      exact (leaf n M c i).2
    · obtain ⟨i, hi⟩ := (leaf n M c).surjective ⟨h, e⟩
      rw [show h = _ from (congrArg Subtype.val hi).symm.trans (hσ i).symm]
      exact (σ i).2
  refine eq_graph Γ fun a a' => (exists_mem_edges_iff Γ a a').trans ⟨fun h => ?_, ?_⟩
  · have ha : a = 0 := by
      by_contra ha
      exact Option.some_ne_none _ (h.symm.trans ((hn _).2 ((partner_graph a 0).2
        ⟨fun h => ha h.1, fun h => absurd h.2 (by decide)⟩)))
    exact ⟨ha, (by decide : ∀ a a' : Fin 2, a = 0 → a ≠ a' → a' = 1) a a' ha (partner_half Γ h).1⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 fun h =>
      ((partner_graph 0 0).1 ((hn (half 0 0)).1 h)).1 ⟨rfl, rfl⟩
    obtain ⟨a', p', rfl⟩ := exists_eq_half g
    obtain ⟨ha, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := partner_half Γ hg
    · rwa [show a' = 1 from (by decide : ∀ a' : Fin 2, 0 ≠ a' → a' = 1) a' ha] at hg
    · exact absurd h (by decide)

/-- **The sum over all graphs with these leaves** has one term. -/
theorem sum_graphs {q : Prop} (hq : q) (C : PairGraph n M c → Prop)
    (f : (Γ : PairGraph n M c) → (Fin 4 ≃ {h // Γ.partner h = none}) → ℝ)
    {_ : ∀ (Γ : PairGraph n M c) (σ : Fin word.length ≃ {h // Γ.partner h = none}), Decidable
      (q ∧ C Γ ∧ ∀ p, (σ p).1.field = word.get p ∧ vertexOf (σ p).1 = ![0, 0, 1, 1] p)}
    [Decidable (C (graph n M c))] :
    (∑ Γ : PairGraph n M c, ∑ σ : Fin word.length ≃ {h // Γ.partner h = none},
      if q ∧ C Γ ∧ ∀ p, (σ p).1.field = word.get p ∧ vertexOf (σ p).1 = ![0, 0, 1, 1] p then f Γ σ
      else 0) = if C (graph n M c) then f (graph n M c) (leaf n M c) else 0 := by
  have hw : ∀ p, (leaf n M c p).1.field = word.get p ∧
      vertexOf (leaf n M c p).1 = ![0, 0, 1, 1] p := by
    intro p
    fin_cases p <;> exact ⟨rfl, rfl⟩
  have key : ∀ (Γ : PairGraph n M c) (σ : Fin 4 ≃ {h // Γ.partner h = none}),
      (∀ p, (σ p).1.field = word.get p ∧ vertexOf (σ p).1 = ![0, 0, 1, 1] p) →
        ∀ p, (σ p).1 = (leaf n M c p).1 := fun Γ σ h p =>
    eq_of_field ((h p).1.trans (hw p).1.symm) ((h p).2.trans (hw p).2.symm)
  refine (Fintype.sum_eq_single (graph n M c) fun Γ hΓ => Finset.sum_eq_zero fun σ _ =>
    if_neg fun h => hΓ (eq_graph_of_leaf σ (key Γ σ h.2.2))).trans ?_
  exact (Fintype.sum_eq_single (leaf n M c) fun σ hσ => if_neg fun h => hσ (Equiv.ext fun p =>
    Subtype.ext (key _ σ h.2.2 p))).trans
      (if_congr ⟨fun h => h.2.1, fun h => ⟨hq, h, hw⟩⟩ rfl rfl)

/-- The numbers of edges of the graph. -/
theorem countP_edges_graph (E : Fin 2 → Fin 2 → ℕ) :
    (∀ a b, (graph n M c).edges.countP (fun e => vertexOf e.1 = a ∧ vertexOf e.2 = b) = E a b) ↔
      E = ![![0, 1], ![0, 0]] := by
  have hE : ∀ a b, (graph n M c).edges.countP (fun e => vertexOf e.1 = a ∧ vertexOf e.2 = b) =
      (![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → ℕ) a b := by
    intro a b
    rw [edges_graph, List.countP_singleton]
    exact (by decide : ∀ a b : Fin 2, (if decide ((0 : Fin 2) = a ∧ (1 : Fin 2) = b) then 1
      else 0) = (![![0, 1], ![0, 0]] : Fin 2 → Fin 2 → ℕ) a b) a b
  exact ⟨fun h => funext₂ fun a b => (h a b).symm.trans (hE a b), fun h a b => h ▸ hE a b⟩

/-- The index of an element, in terms of codes of the elements. -/
theorem idxOf_eq_map {α : Type} [DecidableEq α] {f : α → ℕ} (hf : Function.Injective f) (x : α) :
    ∀ l : List α, l.idxOf x = (l.map f).idxOf (f x)
  | [] => rfl
  | y :: l => by
    have hb : (y == x) = (f y == f x) := by
      by_cases h : y = x <;> simp [h, hf.eq_iff]
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ← idxOf_eq_map hf x l, hb]

/-- Codes of the coefficients and the half-edges. -/
def code : Fin 2 ⊕ Half n M c → ℕ
  | Sum.inl a => a
  | Sum.inr (Sum.inl ⟨a, p⟩) => 2 + 3 * a.1 + p.1
  | Sum.inr (Sum.inr _) => 0

/-- The codes are different. -/
theorem code_injective : Function.Injective (code (n := n) (M := M) (c := c)) := by
  have h1 : ∀ (a a' : Fin 2) (p p' : Fin 3), 2 + 3 * a.1 + p.1 = 2 + 3 * a'.1 + p'.1 →
      a = a' ∧ p = p' := by decide
  rintro (a | h) (a' | h') e
  · rw [Fin.ext (show (a : ℕ) = a' from e)]
  · obtain ⟨a', p', rfl⟩ := exists_eq_half h'
    have e' : (a : ℕ) = 2 + 3 * a'.1 + p'.1 := e
    omega
  · obtain ⟨b, p, rfl⟩ := exists_eq_half h
    have e' : 2 + 3 * b.1 + p.1 = (a' : ℕ) := e
    omega
  · obtain ⟨a, p, rfl⟩ := exists_eq_half h
    obtain ⟨a', p', rfl⟩ := exists_eq_half h'
    obtain ⟨rfl, rfl⟩ := h1 a a' p p' e
    rfl

/-- **The Koszul sign of the graph**: the two terms of the action are brought into the order
coefficients, edge, leaves. -/
theorem reorderingSign_graph :
    reorderingSign
      (Sum.elim (fun _ : Fin 2 => ((0 : ℕ) : ℤ)) fun h : Half n M c => fieldDegree n h.field)
      [Sum.inl 0, Sum.inr (half 0 0), Sum.inr (half 0 1), Sum.inr (half 0 2),
        Sum.inl 1, Sum.inr (half 1 0), Sum.inr (half 1 1), Sum.inr (half 1 2)]
      [Sum.inl 0, Sum.inl 1, Sum.inr (half 0 0), Sum.inr (half 1 2), Sum.inr (half 0 2),
        Sum.inr (half 0 1), Sum.inr (half 1 0), Sum.inr (half 1 1)] = (-1) ^ (n + 1) := by
  have h : ∀ m : ℕ, sortingSign [((0 : ℤ), 0), (1, 2), (1, 5), ((m : ℤ) - 1, 4), (0, 1), (1, 6),
      (1, 7), ((m : ℤ) - 1, 3)] = (-1) ^ (m + 1) := by
    intro m
    have hp : sortingParity [((0 : ℤ), 0), (1, 2), (1, 5), ((m : ℤ) - 1, 4), (0, 1), (1, 6), (1, 7),
        ((m : ℤ) - 1, 3)] = (m - 1) * m + 3 * (m - 1) := by
      simp [sortingParity]
      ring
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self ((m : ℤ) - 1)
    rw [sortingSign, hp, ← zpow_natCast, ← Int.negOnePow_def, Int.negOnePow_eq_iff]
    exact ⟨k + m - 2, by push_cast; linarith⟩
  have hs : ∀ l l' : List (Fin 2 ⊕ Half n M c), reorderingSign (Sum.elim
      (fun _ : Fin 2 => ((0 : ℕ) : ℤ)) fun h : Half n M c => fieldDegree n h.field) l l' =
      sortingSign (l.map fun x => (Sum.elim (fun _ : Fin 2 => ((0 : ℕ) : ℤ))
        (fun h : Half n M c => fieldDegree n h.field) x, (l'.map code).idxOf (code x))) :=
    fun _ l' => congrArg sortingSign (List.map_congr_left fun x _ =>
      congrArg (Prod.mk _) (@idxOf_eq_map _ (_) _ code_injective x l'))
  rw [hs]
  exact h n

end Graph

end FieldTheoryResults.BVBFV.BulkFaceExample
