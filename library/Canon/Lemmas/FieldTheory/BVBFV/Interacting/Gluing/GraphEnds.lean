/-
Graphs as pairings of insertions and residual coordinates.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphPairing

/-!
# Graphs as pairings of ends

The ends of a graph on given vertices and variables are the insertions and the positions of the
residual coordinates, `z^i` counting as `B_i` and `z⁺_i` as `A^i`.  A graph is a pairing of ends
in which two residual coordinates are not paired and an edge does not return to its bulk vertex.

## Main definitions

* `BVBFV.GraphEnd`: the ends.
* `BVBFV.endField`, `BVBFV.endOk`: their fields and what may be paired.
* `BVBFV.graphPairingEquiv`: graphs are pairings.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- The field that a residual index can be attached to, swapped. -/
def residualEndField {ι ρ : Type} : CompositeIndex ι ρ → ι ⊕ ι
  | Sum.inl (inA, i, _) => bif inA then Sum.inr i else Sum.inl i
  | Sum.inr (_, I, _) => Sum.inl (I.1.head I.2)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The positions of the residual coordinates. -/
abbrev ResidualPosition (l : List (G.variables ι).Point) : Type :=
  {a : Fin l.length // CompositeIndex.block? (l.get a).1 = none}

variable (V G τ l) in
/-- An end: an insertion or a residual coordinate. -/
abbrev GraphEnd : Type :=
  HalfEdge V G τ l ⊕ ResidualPosition l

/-- The field of an end. -/
def endField : GraphEnd V G τ l → ι ⊕ ι :=
  Sum.elim HalfEdge.field fun a => residualEndField (l.get a.1).1

/-- Two ends that may be paired if their fields allow. -/
def endOk : GraphEnd V G τ l → GraphEnd V G τ l → Prop
  | Sum.inl h, Sum.inl h' => ∀ g g', h = Sum.inl g → h' = Sum.inl g' → g.1 ≠ g'.1
  | Sum.inr _, Sum.inr _ => False
  | _, _ => True

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Opposite fields of one component. -/
theorem exists_component_iff_swap (a b : ι ⊕ ι) :
    ((∃ i, a = Sum.inl i ∧ b = Sum.inr i) ∨ ∃ i, a = Sum.inr i ∧ b = Sum.inl i) ↔ b = a.swap := by
  rcases a with i | i <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion may join another one if their ends may be paired. -/
theorem canJoin_iff_endOk (h h' : HalfEdge V G τ l) :
    h.CanJoin h' ↔ h'.field = h.field.swap ∧ endOk (Sum.inl h) (Sum.inl h' : GraphEnd V G τ l) := by
  rw [HalfEdge.CanJoin, exists_component_iff_swap]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion may carry a residual coordinate if their fields are opposite. -/
theorem canBeLeaf_iff_swap (h : HalfEdge V G τ l) (a : Fin l.length) :
    h.CanBeLeaf a ↔ CompositeIndex.block? (l.get a).1 = none ∧
      residualEndField (l.get a).1 = h.field.swap := by
  have key : ∀ (x : CompositeIndex ι G.Res) (f : ι ⊕ ι),
      (∃ (i : ι) (r : G.Res), (f = Sum.inl i ∧ x = Sum.inl (true, i, r)) ∨
        (f = Sum.inr i ∧ x = Sum.inl (false, i, r))) ↔
      CompositeIndex.block? x = none ∧ residualEndField x = f.swap := by
    rintro (⟨_ | _, j, r⟩ | c) (i | i) <;>
      simp [residualEndField, CompositeIndex.block?, eq_comm]
  exact key _ _

/-- The pairing of a graph. -/
def graphPairing (P : {P // IsGraph V G τ l P}) : GraphEnd V G τ l → GraphEnd V G τ l :=
  Sum.elim
    (fun h => match e : P.1 h with
      | Sum.inl h' => Sum.inl h'
      | Sum.inr a => Sum.inr ⟨a, ((canBeLeaf_iff_swap h a).1 (P.2.2.1 h a e)).1⟩)
    fun a => Sum.inl (P.2.2.2 a.1 a.2).choose

/-- The joins of a pairing. -/
def pairingGraph (p : GraphEnd V G τ l → GraphEnd V G τ l) (h : HalfEdge V G τ l) :
    HalfEdge V G τ l ⊕ Fin l.length :=
  Sum.map id Subtype.val (p (Sum.inl h))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The pairing of a graph at an insertion. -/
theorem pairingGraph_graphPairing (P : {P // IsGraph V G τ l P}) :
    pairingGraph (graphPairing P) = P.1 := by
  funext h
  simp only [pairingGraph, graphPairing, Sum.elim_inl]
  split <;> rename_i e <;> simp [e]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The pairing of a graph is a pairing. -/
theorem isEndPairing_graphPairing (P : {P // IsGraph V G τ l P}) :
    IsEndPairing endField endOk (graphPairing P) := by
  have hinl : ∀ h h', P.1 h = Sum.inl h' → graphPairing P (Sum.inl h) = Sum.inl h' := fun h h' e => by
    simp only [graphPairing, Sum.elim_inl]
    split <;> rename_i e' <;> simp_all
  have hinr : ∀ h (a : ResidualPosition l), P.1 h = Sum.inr a.1 →
      graphPairing P (Sum.inl h) = Sum.inr a := fun h a e => by
    simp only [graphPairing, Sum.elim_inl]
    split <;> rename_i e' <;> simp_all
  rintro (h | a)
  · rcases e : P.1 h with h' | a
    · obtain ⟨e', hj⟩ := P.2.1 h h' e
      rw [hinl h h' e, hinl h' h e']
      exact ⟨rfl, ((canJoin_iff_endOk h h').1 hj).1, ((canJoin_iff_endOk h h').1 hj).2⟩
    · obtain ⟨hn, hf⟩ := (canBeLeaf_iff_swap h a).1 (P.2.2.1 h a e)
      rw [hinr h ⟨a, hn⟩ e]
      refine ⟨?_, hf, trivial⟩
      exact congrArg Sum.inl ((P.2.2.2 a hn).choose_spec.2 h e).symm
  · have e := (P.2.2.2 a.1 a.2).choose_spec.1
    obtain ⟨-, hf⟩ := (canBeLeaf_iff_swap _ _).1 (P.2.2.1 _ _ e)
    refine ⟨hinr _ a e, ?_, trivial⟩
    show (P.2.2.2 a.1 a.2).choose.field = (residualEndField (l.get a.1).1).swap
    rw [hf, Sum.swap_swap]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The joins of a pairing are a graph. -/
theorem isGraph_pairingGraph {p : GraphEnd V G τ l → GraphEnd V G τ l}
    (hp : IsEndPairing endField endOk p) : IsGraph V G τ l (pairingGraph p) := by
  refine ⟨fun h h' e => ?_, fun h a e => ?_, fun a ha => ?_⟩
  · rcases e' : p (Sum.inl h) with g | b <;> simp [pairingGraph, e'] at e
    subst e
    obtain ⟨h1, h2, h3⟩ := hp (Sum.inl h)
    rw [e'] at h1 h2 h3
    exact ⟨by simp [pairingGraph, h1], (canJoin_iff_endOk h g).2 ⟨h2, h3⟩⟩
  · rcases e' : p (Sum.inl h) with g | b <;> simp [pairingGraph, e'] at e
    subst e
    obtain ⟨-, h2, -⟩ := hp (Sum.inl h)
    rw [e'] at h2
    exact (canBeLeaf_iff_swap h b.1).2 ⟨b.2, h2⟩
  · rcases e : p (Sum.inr ⟨a, ha⟩) with g | b
    · refine ⟨g, ?_, fun g' e' => ?_⟩
      · have h1 := (hp (Sum.inr ⟨a, ha⟩)).1
        rw [e] at h1
        simp [pairingGraph, h1]
      · rcases e'' : p (Sum.inl g') with h' | b' <;> simp [pairingGraph, e''] at e'
        obtain rfl : b' = ⟨a, ha⟩ := Subtype.ext e'
        have h1 := (hp (Sum.inl g')).1
        rw [e'', e] at h1
        exact (Sum.inl.inj h1).symm
    · have h3 := (hp (Sum.inr ⟨a, ha⟩)).2.2
      rw [e] at h3
      exact h3.elim

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A pairing is determined at the insertions. -/
theorem eq_graphPairing {p : GraphEnd V G τ l → GraphEnd V G τ l}
    (hp : IsEndPairing endField endOk p) :
    graphPairing ⟨pairingGraph p, isGraph_pairingGraph hp⟩ = p := by
  set q := graphPairing ⟨pairingGraph p, isGraph_pairingGraph hp⟩
  have hq : IsEndPairing endField endOk q := isEndPairing_graphPairing _
  have hl : ∀ h, q (Sum.inl h) = p (Sum.inl h) := fun h => by
    have := congrFun (pairingGraph_graphPairing ⟨pairingGraph p, isGraph_pairingGraph hp⟩) h
    simp only [pairingGraph] at this
    exact (Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩) this
  funext z
  rcases z with h | a
  · exact hl h
  · rcases e : p (Sum.inr a) with g | b
    · have h1 := (hp (Sum.inr a)).1
      rw [e, ← hl g] at h1
      rw [← h1]
      exact (hq (Sum.inl g)).1
    · have h3 := (hp (Sum.inr a)).2.2
      rw [e] at h3
      exact h3.elim

variable (V G τ l) in
/-- **Graphs are pairings of their ends.** -/
def graphPairingEquiv :
    {P // IsGraph V G τ l P} ≃ {p // IsEndPairing (endField (V := V) (τ := τ) (l := l)) endOk p} where
  toFun P := ⟨graphPairing P, isEndPairing_graphPairing P⟩
  invFun p := ⟨pairingGraph p.1, isGraph_pairingGraph p.2⟩
  left_inv P := Subtype.ext (pairingGraph_graphPairing P)
  right_inv p := Subtype.ext (eq_graphPairing p.2)

end BVBFV
