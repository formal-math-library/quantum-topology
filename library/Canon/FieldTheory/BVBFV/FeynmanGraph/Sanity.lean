/-
Tests for Feynman graphs of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.FeynmanGraph
import Canon.FieldTheory.BVBFV.LieTheory
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.PEquiv
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Tests for `BVBFV.FeynmanGraph`

* With the fields `B A` at each vertex, the graphs without leaves are the permutations of the
  vertices.  Of the `(k + 1)!` graphs with `k + 1` vertices `k!` are connected, and those without
  short loops are the permutations without fixed points.
* A graph without short loops that has one bulk vertex and no boundary fields has no edges.
* Without bulk vertices the graphs on the composite fields `[𝔸^I]` and `[𝔹_J]` are the ways of
  matching letters of the two words, and the connected ones match at least one letter.
* BF theory has two graphs without leaves with one bulk vertex and the boundary fields `𝔸^i`, `𝔸^j`
  and `𝔹_k`;
* with one bulk vertex and no boundary fields there are no edges, so no short loops;
* with the fields `B A` at each vertex the graphs without leaves are the permutations of the
  vertices without fixed points, and the connected ones, which alone enter the exponent of the
  state, are the cyclic permutations;
* without bulk vertices the graphs on the composite fields `[𝔸^I]` and `[𝔹_J]` are the ways of
  matching letters of the two words, so no edge lies inside a boundary vertex.
-/

noncomputable section

open scoped Manifold ContDiff

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

/-- Graphs with the same monomials and the same edges are equal. -/
theorem eq_of_partner {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
    {Γ Γ' : FeynmanGraph V k J} (h : Γ.monomial = Γ'.monomial) (h' : HEq Γ.partner Γ'.partner) :
    Γ = Γ' := by
  obtain ⟨⟨t, _, p, _, _⟩, _⟩ := Γ
  obtain ⟨⟨t', _, p', _, _⟩, _⟩ := Γ'
  obtain rfl : t = t' := h
  obtain rfl : p = p' := eq_of_heq h'
  rfl

/-- The graph on the vertices in which two vertices are adjacent when an edge joins them. -/
def vertexGraph {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
    (Γ : FeynmanGraph V k J) : SimpleGraph (Fin k ⊕ Fin m) :=
  SimpleGraph.fromRel fun v w => ∃ h h', Γ.partner h = some h' ∧ h.vertex = v ∧ h'.vertex = w

section Quadratic

/-- The theory with the term `B A` and a closed one-form as coefficient, here zero. -/
abbrev quadratic (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] :
    BFLikeTheory n M (1 : Unit → ℤ) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 2
  field _ := ![Sum.inr (), Sum.inl ()]
  coeffDegree _ := 1
  coeff _ := 0
  degree_eq _ := by simp [shiftedDegree]; ring
  isSmooth _ := Manifold.isSmoothForm_zero
  closed _ := map_zero (Manifold.extDerivLinear (𝓡∂ (n + 1)) M 1)
  masterEquation w x q v := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    rw [wedgeValue_eq_zero_of_mem (q := 1) (by exact List.mem_cons_self), mul_zero, ite_self]

variable {k : ℕ}

/-- A half-edge at one of the vertices: the field `B` for `false`, `A` for `true`. -/
def half (v : Fin k) (isA : Bool) :
    HalfEdge (quadratic n M) (fun _ : Fin k => ()) (![] : Fin 0 → Bool × List Unit) :=
  Sum.inl ⟨v, bif isA then (1 : Fin 2) else (0 : Fin 2)⟩

theorem exists_half (h : HalfEdge (quadratic n M) (fun _ : Fin k => ())
    (![] : Fin 0 → Bool × List Unit)) : ∃ v b, h = half v b := by
  rcases h with ⟨v, p⟩ | ⟨b, _⟩
  · rcases (show ∀ q : Fin 2, q = 0 ∨ q = 1 by decide) p with rfl | rfl
    exacts [⟨v, false, rfl⟩, ⟨v, true, rfl⟩]
  · exact b.elim0

theorem half_injective {v v' : Fin k} {b b' : Bool}
    (h : (half v b : HalfEdge (quadratic n M) (fun _ : Fin k => ())
      (![] : Fin 0 → Bool × List Unit)) = half v' b') : v = v' ∧ b = b' := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj h)
  refine ⟨rfl, ?_⟩
  have h3 := eq_of_heq h2
  revert h3
  cases b <;> cases b' <;> simp

theorem field_half (v : Fin k) (b : Bool) :
    (half v b : HalfEdge (quadratic n M) (fun _ : Fin k => ())
      (![] : Fin 0 → Bool × List Unit)).field = bif b then Sum.inl () else Sum.inr () := by
  cases b <;> rfl

/-- The half to which a permutation joins a half-edge: `A` at a vertex to `B` at its image. -/
def permPartner (σ : Equiv.Perm (Fin k)) (h : HalfEdge (quadratic n M) (fun _ : Fin k => ())
    (![] : Fin 0 → Bool × List Unit)) :
    HalfEdge (quadratic n M) (fun _ : Fin k => ()) (![] : Fin 0 → Bool × List Unit) :=
  h.elim (fun a => if a.2 = (0 : Fin 2) then half (σ.symm a.1) true else half (σ a.1) false)
    fun b => b.1.elim0

theorem permPartner_half (σ : Equiv.Perm (Fin k)) (v : Fin k) (b : Bool) :
    permPartner σ (half v b : HalfEdge (quadratic n M) (fun _ : Fin k => ())
      (![] : Fin 0 → Bool × List Unit)) =
        bif b then half (σ v) false else half (σ.symm v) true := by
  cases b <;> rfl

end Quadratic

end BVBFV.FeynmanGraph

namespace Supplements.FeynmanDiagram

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

section Connected

variable {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}

/-- A graph is connected if it has a vertex and every set of vertices that has one and is closed
under the edges has all of them. -/
theorem isConnected_iff (Γ : FeynmanDiagram V k J) : Γ.IsConnected ↔ Nonempty (Fin k ⊕ Fin m) ∧
    ∀ T : Set (Fin k ⊕ Fin m), ∀ a ∈ T,
      (∀ {h h'}, Γ.partner h = some h' → h.vertex ∈ T → h'.vertex ∈ T) → ∀ b, b ∈ T := by
  constructor
  · refine fun h => ⟨h.nonempty, fun T a ha hT b => ?_⟩
    have key := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.preconnected a b)
    induction key with
    | refl => exact ha
    | tail _ h ih =>
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with ⟨h, h', e, rfl, rfl⟩ | ⟨h, h', e, rfl, rfl⟩
      · exact hT e ih
      · exact hT (Γ.partner_partner e) ih
  · rintro ⟨hne, h⟩
    refine (SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hne⟩
    refine h {b | SimpleGraph.Reachable _ a b} a .rfl (fun {h h'} e hr => ?_) b
    by_cases hv : h.vertex = h'.vertex
    · exact hv ▸ hr
    · exact hr.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hv, Or.inl ⟨h, h', e, rfl, rfl⟩⟩))

end Connected

/-- The vertex of a boundary field `𝔸^i` or `𝔹_i` has a single half-edge. -/
theorem existsUnique_halfEdge {V : BFLikeTheory n M s} {k m : ℕ} {τ : Fin k → V.Monomial}
    {J : Fin m → Bool × List ι} {b : Fin m} {i : ι} (h : (J b).2 = [i]) :
    ∃! h : HalfEdge V τ J, h.vertex = Sum.inr b := by
  have hl : (J b).2.length = 1 := congrArg List.length h
  refine ⟨Sum.inr ⟨b, ⟨0, hl ▸ one_pos⟩⟩, rfl, ?_⟩
  rintro (⟨v, _⟩ | ⟨c, p⟩) e
  · exact (Sum.inl_ne_inr e).elim
  · obtain rfl : c = b := Sum.inr.inj e
    have : Subsingleton (Fin (J c).2.length) := hl ▸ inferInstance
    exact congrArg (fun p => (Sum.inr ⟨c, p⟩ : HalfEdge V τ J)) (Subsingleton.elim _ _)

/-- A graph with a single vertex has no edges other than short loops. -/
theorem partner_eq_none {V : BFLikeTheory n M s} {k m : ℕ} {J : Fin m → Bool × List ι}
    (hv : ∀ a b : Fin k ⊕ Fin m, a = b) (Γ : FeynmanGraph V k J) : Γ.partner = fun _ => none :=
  funext fun _ => Option.eq_none_iff_forall_ne_some.2 fun _ e => Γ.vertex_partner e (hv _ _)

/-- **A boundary field alone is a graph**, unless its word is empty. -/
theorem card_oneField (V : BFLikeTheory n M s) (a : Bool) (I : List ι) :
    Nat.card (FeynmanGraph V 0 ![(a, I)]) = if I = [] then 0 else 1 := by
  split_ifs with hI
  · have : IsEmpty (FeynmanGraph V 0 ![(a, I)]) := ⟨fun Γ => Γ.word_ne_nil 0 hI⟩
    exact Nat.card_of_isEmpty
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun Γ Γ' => ?_⟩, ⟨⟨⟨Fin.elim0, Fin.cases hI fun c =>
      c.elim0, fun _ => none, fun e => (Option.some_ne_none _ e.symm).elim,
      fun e => (Option.some_ne_none _ e.symm).elim⟩,
      fun e => (Option.some_ne_none _ e.symm).elim⟩⟩⟩
    have hm : Γ.monomial = Γ'.monomial := Subsingleton.elim _ _
    refine eq_of_partner hm ?_
    rw [partner_eq_none (by decide) Γ, partner_eq_none (by decide) Γ', hm]

section Quadratic

variable {k : ℕ}

/-- The graph of a permutation of the vertices.  Its short loops are the fixed points. -/
def ofPermutation (σ : Equiv.Perm (Fin k)) :
    {Γ : FeynmanDiagram (quadratic n M) k (![] : Fin 0 → Bool × List Unit) //
      ∀ h, Γ.partner h ≠ none} :=
  ⟨{ monomial _ := ()
     word_ne_nil b := b.elim0
     partner h := some (permPartner σ h)
     partner_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       obtain ⟨v, b, rfl⟩ := exists_half h
       cases b <;> simp [permPartner_half]
     field_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       obtain ⟨v, b, rfl⟩ := exists_half h
       cases b <;> simp [permPartner_half, field_half] }, fun _ => Option.some_ne_none _⟩

/-- The graphs without leaves that have the fields `B A` at each vertex and no boundary fields are
the permutations of the vertices. -/
theorem bijective_ofPermutation :
    Function.Bijective (ofPermutation (n := n) (M := M) (k := k)) := by
  constructor
  · intro σ τ h
    refine Equiv.ext fun v => ?_
    have := congrFun (eq_of_heq (FeynmanDiagram.mk.inj (congrArg Subtype.val h)).2) (half v true)
    exact (half_injective (Option.some.inj this)).1
  · rintro ⟨⟨τ, _, j, h1, h2⟩, hj⟩
    have key : ∀ v b, ∃ w, j (half v b) = some (half w (!b)) := by
      intro v b
      obtain ⟨h, e⟩ := Option.ne_none_iff_exists'.1 (hj (half v b))
      obtain ⟨w, b', rfl⟩ := exists_half h
      have hf := h2 e
      rw [show HalfEdge.field (half w b') = _ from field_half w b',
        show HalfEdge.field (half v b) = _ from field_half v b] at hf
      refine ⟨w, e.trans ?_⟩
      cases b <;> cases b' <;> first | rfl | simp at hf
    choose f hf using key
    have hinv : ∀ v b, f (f v b) (!b) = v := fun v b => by
      have h := h1 (hf v b)
      rw [hf] at h
      exact (half_injective (Option.some.inj h)).1
    let σ : Equiv.Perm (Fin k) :=
      ⟨fun v => f v true, fun v => f v false, fun v => hinv v true, fun v => hinv v false⟩
    refine ⟨σ, Subtype.ext ?_⟩
    have hσ : (ofPermutation (n := n) (M := M) σ).1.partner = j := funext fun h => by
      obtain ⟨v, b, rfl⟩ := exists_half h
      refine Eq.trans ?_ (hf v b).symm
      cases b <;> rfl
    cases hσ
    rfl

open Nat in
/-- **With short loops there are as many of them as permutations.** -/
theorem card_diagrams :
    Nat.card {Γ : FeynmanDiagram (quadratic n M) k (![] : Fin 0 → Bool × List Unit) //
      ∀ h, Γ.partner h ≠ none} = k ! :=
  (Nat.card_congr (Equiv.ofBijective _ bijective_ofPermutation)).symm.trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin])

/-- The graph of a permutation is connected if any two vertices lie in the same cycle. -/
theorem isConnected_ofPermutation [NeZero k] (σ : Equiv.Perm (Fin k)) :
    (ofPermutation (n := n) (M := M) σ).1.IsConnected ↔ ∀ v w, σ.SameCycle v w := by
  rw [isConnected_iff]
  constructor
  · rintro ⟨_, h⟩ v w
    refine h {a | ∀ w, a = Sum.inl w → σ.SameCycle v w} (Sum.inl v)
      (fun w e => Sum.inl.inj e ▸ .rfl) ?_ (Sum.inl w) w rfl
    rintro h h' e hT w hw
    obtain rfl := Option.some.inj e
    obtain ⟨u, b, rfl⟩ := exists_half h
    have hu := hT u rfl
    cases b
    · obtain rfl : σ.symm u = w := Sum.inl.inj hw
      exact Equiv.Perm.sameCycle_symm_apply_right.2 hu
    · obtain rfl : σ u = w := Sum.inl.inj hw
      exact Equiv.Perm.sameCycle_apply_right.2 hu
  · refine fun h => ⟨⟨Sum.inl 0⟩, fun T a ha hT b => ?_⟩
    rcases a with v | v
    · rcases b with w | w
      · obtain ⟨i, rfl⟩ := (h v w).exists_nat_pow_eq
        clear h
        induction i with
        | zero => exact ha
        | succ i ih =>
          rw [pow_succ']
          exact hT (h := half _ true) rfl ih
      · exact w.elim0
    · exact v.elim0

/-- Any two points lie in the same cycle of a permutation if it is one cycle through all of them. -/
theorem sameCycle_iff_cycleType (σ : Equiv.Perm (Fin (k + 2))) :
    (∀ v w, σ.SameCycle v w) ↔ σ.cycleType = {k + 2} := by
  constructor
  · intro h
    have hne : ∀ v, σ v ≠ v := fun v hv =>
      absurd (((h v 0).eq_of_left hv).symm.trans ((h v 1).eq_of_left hv)) zero_ne_one
    have hσ : σ.IsCycle := ⟨0, hne 0, fun w _ => h 0 w⟩
    rw [hσ.cycleType, Finset.eq_univ_of_forall fun v => Equiv.Perm.mem_support.2 (hne v),
      Finset.card_univ, Fintype.card_fin]
  · intro h v w
    have hσ : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by rw [h]; rfl)
    have h1 := hσ.cycleType.symm.trans h
    have h2 : σ.support = Finset.univ :=
      Finset.eq_univ_of_card _ ((Multiset.singleton_inj.1 h1).trans (Fintype.card_fin _).symm)
    have h3 : ∀ v, σ v ≠ v := fun v => Equiv.Perm.mem_support.1 (h2 ▸ Finset.mem_univ v)
    exact hσ.sameCycle (h3 v) (h3 w)

open Nat in
/-- **Of the `(k + 1)!` graphs with `k + 1` vertices `k!` are connected.** -/
theorem card_connected :
    Nat.card {Γ : {Γ : FeynmanDiagram (quadratic n M) (k + 1) (![] : Fin 0 → Bool × List Unit) //
      ∀ h, Γ.partner h ≠ none} // Γ.1.IsConnected} = k ! := by
  rw [← Nat.card_congr ((Equiv.ofBijective _ bijective_ofPermutation).subtypeEquiv
    fun σ => (isConnected_ofPermutation (n := n) (M := M) σ).symm)]
  cases k with
  | zero =>
    have : Unique {σ : Equiv.Perm (Fin 1) // ∀ v w, σ.SameCycle v w} :=
      ⟨⟨⟨1, fun v w => Subsingleton.elim v w ▸ .rfl⟩⟩, fun σ => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Nat.card_unique
  | succ k =>
    have h := Equiv.Perm.card_of_cycleType_singleton (α := Fin (k + 2)) (n := k + 2) (by lia)
      (Fintype.card_fin _).ge
    rw [Nat.card_congr (Equiv.subtypeEquivRight sameCycle_iff_cycleType), Nat.card_eq_fintype_card,
      Fintype.card_subtype, h, Fintype.card_fin, Nat.choose_self, mul_one]
    rfl

end Quadratic

end Supplements.FeynmanDiagram

namespace BVBFV.FeynmanGraph

open Supplements Supplements.FeynmanDiagram

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ}

section OneVertex

/-- **There are no short loops**: a graph with one bulk vertex and no boundary fields has no edges,
so that it is given by its monomial. -/
theorem card_oneVertex (V : BFLikeTheory n M s) :
    Fintype.card (FeynmanGraph V 1 (![] : Fin 0 → Bool × List ι)) = Fintype.card V.Monomial := by
  refine Fintype.card_of_bijective (f := fun Γ => Γ.monomial 0) ⟨fun Γ Γ' h => ?_, fun t => ?_⟩
  · have hm : Γ.monomial = Γ'.monomial := funext fun v => by rw [Subsingleton.elim v 0]; exact h
    refine eq_of_partner hm ?_
    rw [partner_eq_none (by decide) Γ, partner_eq_none (by decide) Γ', hm]
  · exact ⟨⟨⟨fun _ => t, fun b => b.elim0, fun _ => none,
      fun e => (Option.some_ne_none _ e.symm).elim, fun e => (Option.some_ne_none _ e.symm).elim⟩,
      fun e => (Option.some_ne_none _ e.symm).elim⟩, rfl⟩

end OneVertex

section Quadratic

variable {k : ℕ}

/-- The graph of a permutation of the vertices without fixed points. -/
def ofDerangement (σ : derangements (Fin k)) :
    {Γ : FeynmanGraph (quadratic n M) k (![] : Fin 0 → Bool × List Unit) //
      ∀ h, Γ.partner h ≠ none} :=
  ⟨{ toFeynmanDiagram := (ofPermutation σ.1).1
     vertex_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       obtain ⟨v, b, rfl⟩ := exists_half h
       cases b
       · exact fun hv => σ.2 (σ.1.symm v) (by
           rw [Equiv.apply_symm_apply]; exact (Sum.inl.inj hv).symm)
       · exact fun hv => σ.2 v (Sum.inl.inj hv) }, (ofPermutation σ.1).2⟩

/-- The graphs without short loops among them are the permutations without fixed points. -/
theorem bijective_ofDerangement :
    Function.Bijective (ofDerangement (n := n) (M := M) (k := k)) := by
  constructor
  · exact fun σ τ h => Subtype.ext (bijective_ofPermutation.1 (Subtype.ext
      (congrArg (fun Γ => Γ.1.toFeynmanDiagram) h)))
  · rintro ⟨Γ, hΓ⟩
    obtain ⟨σ, hσ⟩ := bijective_ofPermutation.2 ⟨Γ.toFeynmanDiagram, hΓ⟩
    obtain ⟨Γ, h⟩ := Γ
    obtain rfl : (ofPermutation σ).1 = Γ := congrArg Subtype.val hσ
    exact ⟨⟨σ, fun v hv => h (h := half v true) rfl (congrArg Sum.inl hv)⟩, rfl⟩

/-- **The number of graphs without leaves that have the fields `B A` at each vertex** and no
boundary fields is the number of permutations without fixed points. -/
theorem card_quadratic :
    Nat.card {Γ : FeynmanGraph (quadratic n M) k (![] : Fin 0 → Bool × List Unit) //
      ∀ h, Γ.partner h ≠ none} = numDerangements k :=
  (Nat.card_congr (Equiv.ofBijective _ bijective_ofDerangement)).symm.trans
    ((Nat.card_eq_fintype_card).trans card_derangements_fin_eq_numDerangements)

theorem adj_ofDerangement (σ : derangements (Fin k)) (v w : Fin k) :
    (ofDerangement (n := n) (M := M) σ).1.vertexGraph.Adj (Sum.inl v) (Sum.inl w) ↔
      σ.1 v = w ∨ σ.1 w = v := by
  have key : ∀ v w : Fin k, (∃ h h', (ofDerangement (n := n) (M := M) σ).1.partner h = some h' ∧
      h.vertex = Sum.inl v ∧ h'.vertex = Sum.inl w) ↔ σ.1 v = w ∨ σ.1 w = v := by
    intro v w
    constructor
    · rintro ⟨h, h', e, hv, hw⟩
      obtain rfl := Option.some.inj e
      obtain ⟨u, b, rfl⟩ := exists_half h
      obtain rfl : u = v := Sum.inl.inj hv
      cases b
      · exact Or.inr (σ.1.symm_apply_eq.1 (Sum.inl.inj hw)).symm
      · exact Or.inl (Sum.inl.inj hw)
    · rintro (rfl | rfl)
      · exact ⟨half v true, half (σ.1 v) false, rfl, rfl, rfl⟩
      · exact ⟨half (σ.1 w) false, half w true,
          congrArg (fun u => some (half u true)) (σ.1.symm_apply_apply w), rfl, rfl⟩
  rw [vertexGraph, SimpleGraph.fromRel_adj, key, key, or_comm (a := σ.1 w = v), or_self,
    and_iff_right_iff_imp]
  rintro (h | h) e
  · exact σ.2 v (h.trans (Sum.inl.inj e).symm)
  · exact σ.2 w (h.trans (Sum.inl.inj e))

theorem connected_ofDerangement [NeZero k] (σ : derangements (Fin k)) :
    (ofDerangement (n := n) (M := M) σ).1.vertexGraph.Connected ↔ ∀ v w, σ.1.SameCycle v w := by
  constructor
  · intro h v w
    have key : ∀ x y, (ofDerangement (n := n) (M := M) σ).1.vertexGraph.Walk x y →
        ∀ v w, x = Sum.inl v → y = Sum.inl w → σ.1.SameCycle v w := by
      intro x y p
      induction p with
      | nil => rintro v w rfl e; exact Sum.inl.inj e ▸ Equiv.Perm.SameCycle.refl _ _
      | @cons _ y _ h _ ih =>
        rintro v w rfl e
        rcases y with u | u
        · rcases (adj_ofDerangement σ v u).1 h with rfl | rfl
          · exact Equiv.Perm.sameCycle_apply_left.1 (ih _ w rfl e)
          · exact Equiv.Perm.sameCycle_apply_left.2 (ih _ w rfl e)
        · exact u.elim0
    exact (h.preconnected (Sum.inl v) (Sum.inl w)).elim fun p => key _ _ p v w rfl rfl
  · intro h
    refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨Sum.inl 0⟩⟩
    rintro (v | v) (w | w)
    · obtain ⟨i, -, rfl⟩ := (h v w).exists_pow_eq'
      induction i with
      | zero => exact .refl _
      | succ i ih =>
        exact ih.trans (SimpleGraph.Adj.reachable ((adj_ofDerangement σ _ _).2
          (Or.inl (by rw [pow_succ', Equiv.Perm.mul_apply]))))
    · exact w.elim0
    · exact v.elim0
    · exact v.elim0

open scoped Nat in
/-- **The number of connected graphs without leaves that have the fields `B A` at each vertex** and
no boundary fields is the number of cyclic orders of the vertices. -/
theorem card_connected_quadratic (hk : 2 ≤ k) :
    Nat.card {Γ : FeynmanGraph (quadratic n M) k (![] : Fin 0 → Bool × List Unit) //
      (∀ h, Γ.partner h ≠ none) ∧ Γ.vertexGraph.Connected} = (k - 1)! := by
  have : NeZero k := ⟨by lia⟩
  have key : ∀ σ : Equiv.Perm (Fin k),
      (σ ∈ derangements (Fin k) ∧ ∀ v w, σ.SameCycle v w) ↔ σ.cycleType = {k} := by
    intro σ
    constructor
    · rintro ⟨h, h'⟩
      have hs : σ.support = Finset.univ := Finset.eq_univ_iff_forall.2 fun v =>
        Equiv.Perm.mem_support.2 (h v)
      have hc : σ.IsCycle := ⟨0, h 0, fun w _ => h' 0 w⟩
      rw [hc.cycleType, hs, Finset.card_univ, Fintype.card_fin]
    · intro h
      have hc : σ.IsCycle := Equiv.Perm.card_cycleType_eq_one.1 (by rw [h, Multiset.card_singleton])
      have hs : σ.support = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, ← σ.sum_cycleType, h, Multiset.sum_singleton,
          Fintype.card_fin]
      have hd : ∀ v, σ v ≠ v := fun v => Equiv.Perm.mem_support.1 (hs ▸ Finset.mem_univ v)
      exact ⟨hd, fun v w => hc.sameCycle (hd v) (hd w)⟩
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _), ← Nat.card_congr
    ((Equiv.ofBijective _ bijective_ofDerangement).subtypeEquiv
      fun σ => (connected_ofDerangement σ).symm), Nat.card_congr
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans (Equiv.subtypeEquivRight key)),
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    Equiv.Perm.card_of_cycleType_singleton hk (Fintype.card_fin k).ge, Fintype.card_fin,
    Nat.choose_self, mul_one]

end Quadratic

section BoundaryFields

variable {V : BFLikeTheory n M s} {I I' : List ι} {τ : Fin 0 → V.Monomial}

/-- The half-edge of a letter of `[𝔸^I]`. -/
def atA (p : Fin I.length) : HalfEdge V τ ![(true, I), (false, I')] :=
  Sum.inr ⟨(0 : Fin 2), p⟩

/-- The half-edge of a letter of `[𝔹_I']`. -/
def atB (p : Fin I'.length) : HalfEdge V τ ![(true, I), (false, I')] :=
  Sum.inr ⟨(1 : Fin 2), p⟩

theorem atA_or_atB (h : HalfEdge V τ ![(true, I), (false, I')]) :
    (∃ p, h = atA p) ∨ ∃ p, h = atB p := by
  rcases h with ⟨v, _⟩ | ⟨b, p⟩
  · exact v.elim0
  · rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
    exacts [Or.inl ⟨p, rfl⟩, Or.inr ⟨p, rfl⟩]

theorem field_atA (p : Fin I.length) :
    (atA p : HalfEdge V τ ![(true, I), (false, I')]).field = Sum.inr (I.get p) := rfl

theorem field_atB (p : Fin I'.length) :
    (atB p : HalfEdge V τ ![(true, I), (false, I')]).field = Sum.inl (I'.get p) := rfl

theorem atA_injective {p p' : Fin I.length}
    (h : (atA p : HalfEdge V τ ![(true, I), (false, I')]) = atA p') : p = p' :=
  eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2

theorem atB_injective {p p' : Fin I'.length}
    (h : (atB p : HalfEdge V τ ![(true, I), (false, I')]) = atB p') : p = p' :=
  eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).2

/-- The other half of an edge for a partial matching of the letters. -/
def matchPartner (f : Fin I.length ≃. Fin I'.length) (h : HalfEdge V τ ![(true, I), (false, I')]) :
    Option (HalfEdge V τ ![(true, I), (false, I')]) :=
  h.elim (fun a => a.1.elim0) fun b =>
    (Fin.cases (fun p => (f p).map atB) (Fin.cases (fun p => (f.symm p).map atA) fun c => c.elim0) :
      ∀ c : Fin 2, Fin ((![(true, I), (false, I')] : Fin 2 → Bool × List ι) c).2.length →
        Option (HalfEdge V τ ![(true, I), (false, I')])) b.1 b.2

theorem matchPartner_atA (f : Fin I.length ≃. Fin I'.length) (p : Fin I.length) :
    matchPartner f (atA p : HalfEdge V τ ![(true, I), (false, I')]) = (f p).map atB := rfl

theorem matchPartner_atB (f : Fin I.length ≃. Fin I'.length) (p : Fin I'.length) :
    matchPartner f (atB p : HalfEdge V τ ![(true, I), (false, I')]) = (f.symm p).map atA := rfl

variable (V) in
/-- The graph of a partial matching of the letters of the two words. -/
def ofMatching (hI : I ≠ []) (hI' : I' ≠ [])
    (f : {f : Fin I.length ≃. Fin I'.length // ∀ p p', f p = some p' → I'.get p' = I.get p}) :
    FeynmanGraph V 0 ![(true, I), (false, I')] where
  monomial := Fin.elim0
  word_ne_nil := Fin.cases hI (Fin.cases hI' fun c => c.elim0)
  partner := matchPartner f.1
  partner_partner := by
    intro h h' e
    rcases atA_or_atB h with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact Option.map_eq_some_iff.2 ⟨p, f.1.eq_some_iff.2 hp, rfl⟩
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact Option.map_eq_some_iff.2 ⟨p, f.1.eq_some_iff.1 hp, rfl⟩
  field_partner := by
    intro h h' e
    rcases atA_or_atB h with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [field_atA, field_atB, f.2 p p' hp]; rfl
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      rw [field_atA, field_atB, f.2 p' p (f.1.eq_some_iff.1 hp)]; rfl
  vertex_partner := by
    intro h h' e
    rcases atA_or_atB h with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact fun h => absurd (Sum.inr.inj h) (show (1 : Fin 2) ≠ 0 by decide)
    · obtain ⟨p', hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact fun h => absurd (Sum.inr.inj h) (show (0 : Fin 2) ≠ 1 by decide)

/-- **The graphs on two composite fields `[𝔸^I]` and `[𝔹_I']` without bulk vertices** are the ways
of matching some letters of the first word with equal letters of the second. -/
theorem bijective_ofMatching (hI : I ≠ []) (hI' : I' ≠ []) :
    Function.Bijective (ofMatching V hI hI') := by
  constructor
  · intro f g h
    refine Subtype.ext (PEquiv.ext fun p => ?_)
    have := congrFun (eq_of_heq (FeynmanDiagram.mk.inj (FeynmanGraph.mk.inj h)).2) (atA p)
    exact Option.map_injective (fun _ _ => atB_injective) this
  · rintro ⟨⟨τ, _, j, h1, h2⟩, h3⟩
    obtain rfl : τ = Fin.elim0 := Subsingleton.elim _ _
    have keyA : ∀ p, ∃ q, j (atA p) = Option.map atB q := fun p => by
      cases e : j (atA p) with
      | none => exact ⟨none, rfl⟩
      | some h =>
        rcases atA_or_atB h with ⟨p', rfl⟩ | ⟨p', rfl⟩
        · exact absurd (show (atA p').vertex = (atA p).vertex from rfl) (h3 e)
        · exact ⟨some p', rfl⟩
    have keyB : ∀ p, ∃ q, j (atB p) = Option.map atA q := fun p => by
      cases e : j (atB p) with
      | none => exact ⟨none, rfl⟩
      | some h =>
        rcases atA_or_atB h with ⟨p', rfl⟩ | ⟨p', rfl⟩
        · exact ⟨some p', rfl⟩
        · exact absurd (show (atB p').vertex = (atB p).vertex from rfl) (h3 e)
    choose f hf using keyA
    choose g hg using keyB
    have hfg : ∀ p p', g p' = some p ↔ f p = some p' := fun p p' => by
      constructor
      · intro e
        have := h1 ((hg p').trans (congrArg (Option.map atA) e))
        rw [hf] at this
        obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 this
        rw [hq, atB_injective e']
      · intro e
        have := h1 ((hf p).trans (congrArg (Option.map atB) e))
        rw [hg] at this
        obtain ⟨q, hq, e'⟩ := Option.map_eq_some_iff.1 this
        rw [hq, atA_injective e']
    refine ⟨⟨⟨f, g, hfg⟩, fun p p' e => ?_⟩, ?_⟩
    · exact Sum.inl.inj (h2 ((hf p).trans (congrArg (Option.map atB) e)))
    · refine eq_of_partner rfl (heq_of_eq (funext fun h => ?_))
      rcases atA_or_atB h with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact (hf p).symm
      · exact (hg p).symm

variable (V) in
/-- The number of these graphs. -/
theorem card_twoFields (hI : I ≠ []) (hI' : I' ≠ []) :
    Nat.card (FeynmanGraph V 0 ![(true, I), (false, I')]) =
      Nat.card {f : Fin I.length ≃. Fin I'.length //
        ∀ p p', f p = some p' → I'.get p' = I.get p} :=
  (Nat.card_congr (Equiv.ofBijective _ (bijective_ofMatching hI hI'))).symm

end BoundaryFields

section BF

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι] (e : Module.Basis ι ℝ 𝔤)
  (i : Fin 3 → ι)

/-- The boundary fields `𝔸^{i 0}`, `𝔸^{i 1}` and `𝔹_{i 2}`. -/
abbrev threeFields : Fin 3 → Bool × List ι :=
  ![(true, [i 0]), (true, [i 1]), (false, [i 2])]

variable {e i} {τ : Fin 1 → (BFLikeTheory.bf n M e).Monomial}

/-- The half-edge of the field at the position `p` of the bulk vertex. -/
def atBulk (p : Fin 3) : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i) :=
  Sum.inl ⟨0, p⟩

/-- The half-edge at the vertex of the boundary field `b`. -/
def atBoundary (b : Fin 3) : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i) :=
  Sum.inr ⟨b, Fin.cast (by
    revert b
    exact Fin.cons rfl (Fin.cons rfl (Fin.cons rfl (fun c => c.elim0)))) (0 : Fin 1)⟩

theorem atBulk_or_atBoundary (h : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i)) :
    (∃ p, h = atBulk p) ∨ ∃ b, h = atBoundary b := by
  rcases h with ⟨w, p⟩ | ⟨w, p⟩
  · obtain rfl : w = 0 := Subsingleton.elim _ _
    exact Or.inl ⟨p, rfl⟩
  · refine Or.inr ⟨w, ?_⟩
    revert w
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun c => c.elim0)) <;>
    · intro p
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl

theorem field_atBulk (p : Fin 3) :
    (atBulk p : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i)).field =
      ![Sum.inr (τ 0).1, Sum.inl (τ 0).2.1, Sum.inl (τ 0).2.2] p := rfl

theorem field_atBoundary (b : Fin 3) :
    (atBoundary b : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i)).field =
      if b = 2 then Sum.inl (i b) else Sum.inr (i b) := by
  revert b
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun c => c.elim0))

theorem atBulk_injective {p p' : Fin 3}
    (h : (atBulk p : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i)) = atBulk p') : p = p' :=
  eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj h)).2

theorem atBoundary_injective {b b' : Fin 3}
    (h : (atBoundary b : HalfEdge (BFLikeTheory.bf n M e) τ (threeFields i)) = atBoundary b') :
    b = b' :=
  (Sigma.mk.inj_iff.1 (Sum.inr.inj h)).1

variable (e i) in
/-- The graph that joins the field at the position `p` to the boundary field `π p`. -/
def ofPerm (π : {π : Equiv.Perm (Fin 3) // π 0 = 2}) :
    {Γ : FeynmanGraph (BFLikeTheory.bf n M e) 1 (threeFields i) // ∀ h, Γ.partner h ≠ none} :=
  have key : ∀ p, (atBoundary (π.1 p) : HalfEdge (BFLikeTheory.bf n M e)
      (fun _ : Fin 1 => (i 2, i (π.1 1), i (π.1 2))) (threeFields i)).field = (atBulk p : HalfEdge
        (BFLikeTheory.bf n M e) (fun _ : Fin 1 => (i 2, i (π.1 1), i (π.1 2)))
          (threeFields i)).field.swap := by
    have hne : ∀ p, p ≠ 0 → π.1 p ≠ 2 := fun p hp h => hp (π.1.injective (h.trans π.2.symm))
    intro p
    refine (field_atBoundary _).trans (.trans ?_ (congrArg Sum.swap (field_atBulk p)).symm)
    revert p
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun c => c.elim0))
    · rw [π.2]; rfl
    · exact if_neg (hne 1 (by decide))
    · exact if_neg (hne 2 (by decide))
  ⟨{ monomial _ := (i 2, i (π.1 1), i (π.1 2))
     word_ne_nil := Fin.cases (List.cons_ne_nil _ _) (Fin.cases (List.cons_ne_nil _ _)
       (Fin.cases (List.cons_ne_nil _ _) fun c => c.elim0))
     partner h := some (h.elim (fun a => atBoundary (π.1 a.2)) fun b => atBulk (π.1.symm b.1))
     partner_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       rcases atBulk_or_atBoundary h with ⟨p, rfl⟩ | ⟨b, rfl⟩
       · exact congrArg (fun z => some (atBulk z)) (π.1.symm_apply_apply p)
       · exact congrArg (fun z => some (atBoundary z)) (π.1.apply_symm_apply b)
     field_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       rcases atBulk_or_atBoundary h with ⟨p, rfl⟩ | ⟨b, rfl⟩
       · exact key p
       · have := key (π.1.symm b)
         rw [Equiv.apply_symm_apply] at this
         exact (congrArg Sum.swap this).symm ▸ (Sum.swap_swap _).symm
     vertex_partner := by
       intro h h' e
       obtain rfl := Option.some.inj e
       rcases atBulk_or_atBoundary h with ⟨p, rfl⟩ | ⟨b, rfl⟩
       · exact Sum.inr_ne_inl
       · exact Sum.inl_ne_inr }, fun _ => Option.some_ne_none _⟩

/-- The graphs of BF theory without leaves that have one bulk vertex and the boundary fields `𝔸^i`,
`𝔸^j` and `𝔹_k` are given by the permutations that send the field `B` of the vertex to `𝔹`. -/
theorem bijective_ofPerm : Function.Bijective (ofPerm (n := n) (M := M) e i) := by
  constructor
  · intro π π' h
    refine Subtype.ext (Equiv.ext fun p => ?_)
    have key : ∀ (Γ Γ' : FeynmanGraph (BFLikeTheory.bf n M e) 1 (threeFields i)) (b b' : Fin 3),
        Γ = Γ' → Γ.partner (atBulk p) = some (atBoundary b) →
          Γ'.partner (atBulk p) = some (atBoundary b') → b = b' := by
      rintro Γ _ b b' rfl h1 h2
      exact atBoundary_injective (Option.some.inj (h1.symm.trans h2))
    exact key _ _ _ _ (congrArg Subtype.val h) rfl rfl
  · rintro ⟨⟨⟨τ, _, j, h1, h2⟩, h3⟩, hj⟩
    obtain ⟨π, rfl, hπ⟩ : ∃ π : {π : Equiv.Perm (Fin 3) // π 0 = 2},
        τ = (fun _ => (i 2, i (π.1 1), i (π.1 2))) ∧
          ∀ p, j (atBulk p) = some (atBoundary (π.1 p)) := by
      have key : ∀ p, ∃ b, j (atBulk p) = some (atBoundary b) := fun p => by
        obtain ⟨h, hp⟩ := Option.ne_none_iff_exists'.1 (hj (atBulk p))
        rcases atBulk_or_atBoundary h with ⟨p', rfl⟩ | ⟨b, rfl⟩
        · exact absurd (show (atBulk p').vertex = (atBulk p).vertex from rfl) (h3 hp)
        · exact ⟨b, hp⟩
      choose f hf using key
      have hinj : Function.Injective f := fun p p' h => by
        have e1 := h1 (hf p)
        rw [h] at e1
        exact atBulk_injective (Option.some.inj (e1.symm.trans (h1 (hf p'))))
      have hfield : ∀ p, (if f p = 2 then Sum.inl (i (f p)) else Sum.inr (i (f p))) =
          (![Sum.inr (τ 0).1, Sum.inl (τ 0).2.1, Sum.inl (τ 0).2.2] p : ι ⊕ ι).swap := fun p =>
        (field_atBoundary _).symm.trans ((h2 (hf p)).trans (congrArg Sum.swap (field_atBulk p)))
      have h0 : f 0 = 2 := by
        by_contra h
        have := hfield 0
        rw [if_neg h] at this
        exact (Sum.inr_ne_inl this).elim
      have hne : ∀ p, p ≠ 0 → f p ≠ 2 := fun p hp h => hp (hinj (h.trans h0.symm))
      refine ⟨⟨Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩, h0⟩, ?_, hf⟩
      funext v
      obtain rfl : v = 0 := Subsingleton.elim _ _
      have e0 := hfield 0
      have e1 := hfield 1
      have e2 := hfield 2
      rw [h0, if_pos rfl] at e0
      rw [if_neg (hne 1 (by decide))] at e1
      rw [if_neg (hne 2 (by decide))] at e2
      exact Prod.ext (Sum.inl.inj e0).symm (Prod.ext (Sum.inr.inj e1).symm (Sum.inr.inj e2).symm)
    refine ⟨π, Subtype.ext (eq_of_partner rfl (heq_of_eq (funext fun h => ?_)))⟩
    rcases atBulk_or_atBoundary h with ⟨p, rfl⟩ | ⟨b, rfl⟩
    · exact (hπ p).symm
    · have := h1 (hπ (π.1.symm b))
      rw [Equiv.apply_symm_apply] at this
      exact this.symm

variable (M e i) in
/-- There are two of them, as there are two second derivatives of `½ B [A, A]` by `A`. -/
theorem card_bf : Nat.card {Γ : FeynmanGraph (BFLikeTheory.bf n M e) 1
    (![(true, [i 0]), (true, [i 1]), (false, [i 2])] : Fin 3 → Bool × List ι) //
      ∀ h, Γ.partner h ≠ none} = 2 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ bijective_ofPerm), Nat.card_eq_fintype_card]
  decide

end BF

end BVBFV.FeynmanGraph

namespace Supplements.FeynmanDiagram

open _root_.BVBFV _root_.BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {s : ι → ℤ} {V : BFLikeTheory n M s} {I I' : List ι}

/-- The connected ones match at least one letter. -/
theorem isConnected_ofMatching (hI : I ≠ []) (hI' : I' ≠ [])
    (f : {f : Fin I.length ≃. Fin I'.length // ∀ p p', f p = some p' → I'.get p' = I.get p}) :
    (ofMatching V hI hI' f).IsConnected ↔ f.1 ≠ ⊥ := by
  rw [isConnected_iff]
  constructor
  · rintro ⟨_, h⟩ hf
    refine absurd (h {Sum.inr 0} (Sum.inr 0) rfl (fun {h h'} e => ?_) (Sum.inr 1)) (by simp)
    rcases atA_or_atB h with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact absurd e (by simp [ofMatching, matchPartner_atA, hf])
    · exact absurd e (by simp [ofMatching, matchPartner_atB, hf])
  · intro hf
    obtain ⟨p, p', hp⟩ : ∃ p p', f.1 p = some p' := by
      by_contra! h
      exact hf (PEquiv.ext fun p => Option.eq_none_iff_forall_ne_some.2 (h p))
    have e : (ofMatching V hI hI' f).partner (atA p) = some (atB p') :=
      congrArg (Option.map atB) hp
    refine ⟨⟨Sum.inr 0⟩, fun T a ha hT b => ?_⟩
    have h0 : Sum.inr 0 ∈ T → Sum.inr 1 ∈ T := hT e
    have h1 : Sum.inr 1 ∈ T → Sum.inr 0 ∈ T := hT ((ofMatching V hI hI' f).partner_partner e)
    have h2 : ∀ c : Fin 0 ⊕ Fin 2, c = Sum.inr 0 ∨ c = Sum.inr 1 := by decide
    rcases h2 a with rfl | rfl <;> rcases h2 b with rfl | rfl
    exacts [ha, h0 ha, h1 ha, ha]

end Supplements.FeynmanDiagram

end
