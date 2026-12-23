/-
Feynman graphs with one edge to the boundary.
-/
import Canon.FieldTheory.BVBFV.FeynmanGraph
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Feynman graphs with one edge to the boundary

The graphs with the fields `B A` at their only bulk vertex and an edge from it to one of two
boundary vertices.

## Main definitions

* `BVBFV.FeynmanGraph.pairTheory`: the theory with the term `B A`.
* `BVBFV.FeynmanGraph.oneEdge`: the graph with an edge to a given boundary vertex.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV.FeynmanGraph

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {c : Bool}

/-- The theory with the term `B A`, with coefficient zero. -/
abbrev pairTheory (n : ℕ) (M : Type) [TopologicalSpace M]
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

/-- A boundary field `𝔸` and a second one, `𝔸` for `true` and `𝔹` for `false`. -/
abbrev twoEnds (c : Bool) : Fin 2 → Bool × List Unit := ![(true, [()]), (c, [()])]

/-- The half-edge of the bulk vertex with the field `B` for `0` and `A` for `1`. -/
def bulkHalf (p : Fin 2) : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds c) :=
  Sum.inl ⟨0, p⟩

/-- The half-edge at the boundary vertex `b`. -/
def endHalf (b : Fin 2) : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds c) :=
  Sum.inr ⟨b, Fin.cast (by fin_cases b <;> rfl) (0 : Fin 1)⟩

/-- The field of the bulk vertex that an edge joins to the boundary vertex `b`. -/
def fitting (c : Bool) (b : Fin 2) : Fin 2 := if b = 1 ∧ c = false then 0 else 1

open Classical in
/-- The graph with the fields `B A` at its bulk vertex and one edge, to the boundary vertex `b`. -/
def oneEdge (c : Bool) (b : Fin 2) : FeynmanGraph (pairTheory n M) 1 (twoEnds c) where
  monomial _ := ()
  word_ne_nil b := by fin_cases b <;> exact List.cons_ne_nil _ _
  partner h := if h = bulkHalf (fitting c b) then some (endHalf b) else
    if h = endHalf b then some (bulkHalf (fitting c b)) else none
  partner_partner := by
    intro h h' e
    split_ifs at e with h1 h2 <;> cases e
    · rw [if_neg (by rintro ⟨⟩), if_pos rfl, h1]
    · rw [if_pos rfl, h2]
  field_partner := by
    intro h h' e
    split_ifs at e with h1 h2 <;> cases e <;> subst h <;> fin_cases b <;> cases c <;> rfl
  vertex_partner := by
    intro h h' e
    split_ifs at e with h1 h2 <;> cases e
    · rw [h1]; exact Sum.inr_ne_inl
    · rw [h2]; exact Sum.inl_ne_inr

theorem bulkHalf_injective : Function.Injective (bulkHalf (n := n) (M := M) (c := c)) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj h)).2

theorem endHalf_injective : Function.Injective (endHalf (n := n) (M := M) (c := c)) :=
  fun _ _ h => congrArg Sigma.fst (Sum.inr.inj h)

theorem partner_bulkHalf (b p : Fin 2) :
    (oneEdge (n := n) (M := M) c b).partner (bulkHalf p) =
      if p = fitting c b then some (endHalf b) else none := by
  have h : (bulkHalf p : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds c)) ≠ endHalf b :=
    Sum.inl_ne_inr
  simp [oneEdge, bulkHalf_injective.eq_iff, h]

theorem partner_endHalf (b a : Fin 2) :
    (oneEdge (n := n) (M := M) c b).partner (endHalf a) =
      if a = b then some (bulkHalf (fitting c b)) else none := by
  have h (p) : (endHalf a : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds c)) ≠
      bulkHalf p := Sum.inr_ne_inl
  simp [oneEdge, endHalf_injective.eq_iff, h]

/-- There are no other half-edges. -/
theorem bulkHalf_or_endHalf (h : HalfEdge (pairTheory n M) (fun _ : Fin 1 => ()) (twoEnds c)) :
    (∃ p, h = bulkHalf p) ∨ ∃ b, h = endHalf b := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · obtain rfl : v = 0 := Subsingleton.elim _ _
    exact .inl ⟨p, rfl⟩
  · refine .inr ⟨b, congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))⟩
    have : Subsingleton (Fin (twoEnds c b).2.length) := by
      fin_cases b <;> exact Fin.subsingleton_one
    exact Subsingleton.elim _ _

end BVBFV.FeynmanGraph
