import Canon.Jacobi.Connected
import Canon.Lemmas.Jacobi.ConnSum
import Canon.Lemmas.Jacobi.Linked
import Mathlib.Tactic.FinCases

/-!
# Vogel's elements `t` and `x_k`

The space `X³` of the connected diagrams with three numbered legs modulo AS and IHX contains a
distinguished family of elements: the class `t` of the triangle and the classes `x_k` of the
ladders, a cycle through a top vertex joined by `k` rungs to a path between two of the legs.

## Main definitions

* `Jacobi.Diagram.vogelTriangle`: the triangle with one leg at each corner.
* `Jacobi.Diagram.vogelLadder k`: the ladder with `k` rungs.
* `Jacobi.vogelT`: the element `t` of `X³`.
* `Jacobi.vogelX k`: the element `x_k` of `X³`.
* `Jacobi.vogelFamily`: the distinguished family, `t` together with the `x_k` for `k ≥ 3`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

/-- The pairing of the half-edges of the triangle: at the corner `w` the half-edges are, in
their cyclic order, the one on the leg `w`, the one on the side to the corner `w + 1` and the one
on the side to the corner `w - 1`. -/
def vogelTriangleFun : HalfEdge (Fin 3) (Fin 3) → HalfEdge (Fin 3) (Fin 3)
  | Sum.inl (w, 0) => Sum.inr w
  | Sum.inl (w, 1) => Sum.inl (w + 1, 2)
  | Sum.inl (w, 2) => Sum.inl (w - 1, 1)
  | Sum.inr l => Sum.inl (l, 0)

/-- The pairing of the triangle exchanges the two halves of every edge. -/
theorem vogelTriangleFun_involutive : Function.Involutive vogelTriangleFun := by
  intro x; revert x; decide

/-- The triangle: three trivalent vertices, the corners `0`, `1`, `2`, joined pairwise by the
three sides, the corner `w` carrying the leg `w`. In the plane, with the leg `2` pointing upward
from the top corner and the legs `0` and `1` pointing downward from the lower left and the lower
right corner, the cyclic order at every corner is the counterclockwise one: the leg, the side to
the next corner, the side to the previous corner. -/
def vogelTriangle : Diagram (Fin 3) (Fin 3) where
  pair := vogelTriangleFun_involutive.toPerm
  pair_pair := vogelTriangleFun_involutive
  pair_ne := by decide

/-- The trivalent vertices of the ladder with `k` rungs: the top vertex, the `k` vertices of the
cycle and the `k` vertices of the path, both numbered from left to right. -/
abbrev LadderVertex (k : ℕ) : Type := Option (Fin k ⊕ Fin k)

namespace LadderVertex

/-- The top vertex of the ladder. -/
@[match_pattern]
abbrev apex {k : ℕ} : LadderVertex k := none

/-- The upper vertex `i` of the ladder, on its cycle. -/
@[match_pattern]
abbrev upper {k : ℕ} (i : Fin k) : LadderVertex k := some (Sum.inl i)

/-- The lower vertex `i` of the ladder, on its path. -/
@[match_pattern]
abbrev lower {k : ℕ} (i : Fin k) : LadderVertex k := some (Sum.inr i)

end LadderVertex

/-- The pairing of the half-edges of the ladder with `k` rungs. The half-edges are, in their
cyclic order: at the top vertex, the one on the leg `2`, the one towards the first upper vertex
and the one towards the last upper vertex; at the upper vertex `i`, the rung, the edge to the
next upper vertex (to the top vertex from the last one) and the edge to the previous upper vertex
(to the top vertex from the first one); at the lower vertex `i`, the rung, the edge to the
previous lower vertex (to the leg `0` from the first one) and the edge to the next lower vertex
(to the leg `1` from the last one). Without rungs the two free half-edges of the top vertex are
joined to each other, and so are the legs `0` and `1`. -/
def vogelLadderFun (k : ℕ) : HalfEdge (LadderVertex k) (Fin 3) → HalfEdge (LadderVertex k) (Fin 3)
  | Sum.inl (.apex, 0) => Sum.inr 2
  | Sum.inl (.apex, 1) =>
    if h : 0 < k then Sum.inl (.upper ⟨0, h⟩, 2) else Sum.inl (.apex, 2)
  | Sum.inl (.apex, 2) =>
    if h : 0 < k then Sum.inl (.upper ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩, 1) else Sum.inl (.apex, 1)
  | Sum.inl (.upper i, 0) => Sum.inl (.lower i, 0)
  | Sum.inl (.upper i, 1) =>
    if h : (i : ℕ) + 1 < k then Sum.inl (.upper ⟨i + 1, h⟩, 2) else Sum.inl (.apex, 2)
  | Sum.inl (.upper i, 2) =>
    if 0 < (i : ℕ) then Sum.inl (.upper ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 1)
    else Sum.inl (.apex, 1)
  | Sum.inl (.lower i, 0) => Sum.inl (.upper i, 0)
  | Sum.inl (.lower i, 1) =>
    if 0 < (i : ℕ) then Sum.inl (.lower ⟨i - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩, 2)
    else Sum.inr 0
  | Sum.inl (.lower i, 2) =>
    if h : (i : ℕ) + 1 < k then Sum.inl (.lower ⟨i + 1, h⟩, 1) else Sum.inr 1
  | Sum.inr 0 => if h : 0 < k then Sum.inl (.lower ⟨0, h⟩, 1) else Sum.inr 1
  | Sum.inr 1 =>
    if h : 0 < k then Sum.inl (.lower ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩, 2) else Sum.inr 0
  | Sum.inr 2 => Sum.inl (.apex, 0)

/-- The pairing of the ladder exchanges the two halves of every edge. -/
theorem vogelLadderFun_involutive (k : ℕ) : Function.Involutive (vogelLadderFun k) := by
  rintro (⟨_ | i | i, s⟩ | l)
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases l <;> grind [vogelLadderFun]

/-- No half-edge of the ladder is paired with itself. -/
theorem vogelLadderFun_ne (k : ℕ) (x : HalfEdge (LadderVertex k) (Fin 3)) :
    vogelLadderFun k x ≠ x := by
  rcases x with ⟨_ | i | i, s⟩ | l
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases s <;> grind [vogelLadderFun]
  · fin_cases l <;> grind [vogelLadderFun]

/-- The ladder with `k` rungs: the top vertex carries the leg `2` and lies on a cycle through
the `k` upper vertices; the `k` lower vertices form a path from the leg `0` to the leg `1`; the
rung `i` joins the upper vertex `i` to the lower vertex `i`. In the plane, with the leg `2`
pointing upward from the top vertex, the cycle below it with the upper vertices on its lower side
from left to right, the path below the cycle from the leg `0` on the left to the leg `1` on the
right, and the rungs vertical, the cyclic order at every vertex is the counterclockwise one.
Without rungs the graph is a loop at the top vertex together with an edge joining the legs `0`
and `1`. -/
def vogelLadder (k : ℕ) : Diagram (LadderVertex k) (Fin 3) where
  pair := (vogelLadderFun_involutive k).toPerm
  pair_pair := vogelLadderFun_involutive k
  pair_ne := vogelLadderFun_ne k

/-- The triangle is connected. -/
theorem vogelTriangle_connected : vogelTriangle.Connected := by
  have h1 : ∀ w : Fin 3, vogelTriangle.Linked (Sum.inl w) (Sum.inl (w + 1)) := fun w =>
    Relation.ReflTransGen.single ⟨Sum.inl (w, 1), rfl,
      congrArg vertexOf (rfl : vogelTriangleFun (Sum.inl (w, 1)) = Sum.inl (w + 1, 2))⟩
  have hv : ∀ w : Fin 3, vogelTriangle.Linked (Sum.inl 0) (Sum.inl w) := by
    intro w
    fin_cases w
    · exact Linked.refl _ _
    · exact h1 0
    · exact (h1 0).trans (h1 1)
  have key : ∀ a : Fin 3 ⊕ Fin 3, vogelTriangle.Linked (Sum.inl 0) a := by
    rintro (w | l)
    · exact hv w
    · exact (hv _).trans (vogelTriangle.linked_pair (Sum.inr l)).symm
  exact ⟨⟨Sum.inl 0⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The top vertex of a ladder is joined to every upper vertex by a chain of edges. -/
theorem vogelLadder_linked_upper (k : ℕ) (i : Fin k) :
    (vogelLadder k).Linked (Sum.inl .apex) (Sum.inl (.upper i)) := by
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero =>
    have h := (vogelLadder k).linked_pair (Sum.inl (.apex, 1))
    have h' : vertexOf ((vogelLadder k).pair (Sum.inl (.apex, 1))) =
        Sum.inl (.upper ⟨0, hj⟩) := by
      change vertexOf (vogelLadderFun k (Sum.inl (.apex, 1))) = _
      simp [vogelLadderFun, hj, vertexOf]
    rw [h'] at h
    exact h
  | succ j ih =>
    have hj' : j < k := Nat.lt_of_succ_lt hj
    have h := (vogelLadder k).linked_pair (Sum.inl (.upper ⟨j, hj'⟩, 1))
    have h' : vertexOf ((vogelLadder k).pair (Sum.inl (.upper ⟨j, hj'⟩, 1))) =
        Sum.inl (.upper ⟨j + 1, hj⟩) := by
      change vertexOf (vogelLadderFun k (Sum.inl (.upper ⟨j, hj'⟩, 1))) = _
      simp [vogelLadderFun, hj, vertexOf]
    rw [h'] at h
    exact (ih hj').trans h

/-- A ladder with at least one rung is connected. -/
theorem vogelLadder_connected {k : ℕ} (hk : 0 < k) : (vogelLadder k).Connected := by
  have hv : ∀ v : LadderVertex k, (vogelLadder k).Linked (Sum.inl .apex) (Sum.inl v) := by
    rintro (_ | i | i)
    · exact Linked.refl _ _
    · exact vogelLadder_linked_upper k i
    · exact (vogelLadder_linked_upper k _).trans
        ((vogelLadder k).linked_pair (Sum.inl (.lower i, 0))).symm
  have hleg : ∀ l : Fin 3, ∃ v, vertexOf (vogelLadderFun k (Sum.inr l)) = Sum.inl v := by
    intro l
    fin_cases l <;> simp [vogelLadderFun, hk, vertexOf]
  have key : ∀ a : LadderVertex k ⊕ Fin 3, (vogelLadder k).Linked (Sum.inl .apex) a := by
    rintro (v | l)
    · exact hv v
    · obtain ⟨v, h⟩ := hleg l
      have h1 := (vogelLadder k).linked_pair (Sum.inr l)
      have h2 : vertexOf ((vogelLadder k).pair (Sum.inr l)) = Sum.inl v := h
      rw [h2] at h1
      exact (hv v).trans h1.symm
  exact ⟨⟨Sum.inl .apex⟩, fun a b => (key a).symm.trans (key b)⟩

/-- The class of the ladder without rungs vanishes: exchanging the two half-edges of the loop at
its top vertex does not change the graph and changes the sign of its class. -/
theorem cls_vogelLadder_zero : (vogelLadder 0).cls ℚ = 0 := by
  have h : (vogelLadder 0).conj (Equiv.swap (Sum.inl (.apex, 1)) (Sum.inl (.apex, 2))) =
      vogelLadder 0 := by
    have key : ∀ x : HalfEdge (LadderVertex 0) (Fin 3),
        ((vogelLadder 0).conj (Equiv.swap (Sum.inl (.apex, 1)) (Sum.inl (.apex, 2)))).pair x =
          (vogelLadder 0).pair x := by
      decide
    exact Diagram.ext key
  have h1 := cls_swap_slots (R := ℚ) (vogelLadder 0) LadderVertex.apex
    (show (1 : Fin 3) ≠ 2 by decide)
  rw [h] at h1
  have h2 : (2 : ℚ) • (vogelLadder 0).cls ℚ = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  have h3 : (vogelLadder 0).cls ℚ = (2⁻¹ : ℚ) • ((2 : ℚ) • (vogelLadder 0).cls ℚ) := by
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul]
  rw [h3, h2, smul_zero]

/-- The class of a ladder lies in the connected part of the space of diagrams with three
legs. -/
theorem cls_vogelLadder_mem (k : ℕ) : (vogelLadder k).cls ℚ ∈ connSubmodule ℚ (Fin 3) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [cls_vogelLadder_zero]
    exact Submodule.zero_mem _
  · exact cls_mem_connSubmodule (vogelLadder_connected hk)

end Diagram

/-- Vogel's element `t` of the space `X³` of connected diagrams with three numbered legs modulo
AS and IHX: the class of the triangle, whose three trivalent vertices are joined pairwise and
carry one leg each, with the counterclockwise cyclic orders of the plane picture in which the
third leg points upward and the first two point downward to the left and to the right.

See more: ohtsuki-problems-invariants p.149 ; cdm-vassiliev-book p.224
Convention: the legs `1, 2, 3` of the source are `0, 1, 2`; `X³` is the connected part of the space of all diagrams on three points modulo AS and IHX, without its grading. -/
def vogelT : connSubmodule ℚ (Fin 3) :=
  ⟨Diagram.vogelTriangle.cls ℚ, Diagram.cls_mem_connSubmodule Diagram.vogelTriangle_connected⟩

/-- Vogel's element `x_k` of the space `X³` of connected diagrams with three numbered legs modulo
AS and IHX: the class of the ladder with `k` rungs. Its top vertex carries the third leg and lies
on a cycle through `k` further vertices, `k` vertices form a path from the first leg to the
second, and the `i`-th vertex of the cycle is joined to the `i`-th vertex of the path; the cyclic
orders are the counterclockwise ones of the plane picture with the third leg pointing upward,
the cycle below the top vertex, the path below the cycle and the rungs vertical.

See more: ohtsuki-problems-invariants p.149 ; cdm-vassiliev-book p.224
Convention: the source takes `k ≥ 3`; the same graph is taken for `k = 1, 2` (the cycle then has a double edge or is a triangle) and `x_0 = 0`, the class of a graph with a loop. Legs `1, 2, 3` are `0, 1, 2`; `X³` is the connected part of all diagrams on three points modulo AS and IHX, ungraded. -/
def vogelX (k : ℕ) : connSubmodule ℚ (Fin 3) :=
  ⟨(Diagram.vogelLadder k).cls ℚ, Diagram.cls_vogelLadder_mem k⟩

/-- Vogel's distinguished family in `X³`: the element `t` together with the elements `x_k` for
`k ≥ 3`. Here `t` is the class of the triangle with a leg at each corner, and `x_k` that of the
graph in which a cycle through the carrier of the third leg and a path from the first leg to the
second are joined by `k` rungs.

See more: cdm-vassiliev-book p.224
See more: ohtsuki-problems-invariants p.149
Convention: the family is taken as a set of elements; legs `1, 2, 3` are `0, 1, 2`; `X³` is the connected part of all diagrams on three points modulo AS and IHX, ungraded. -/
def vogelFamily : Set (connSubmodule ℚ (Fin 3)) :=
  insert vogelT (vogelX '' Set.Ici 3)

end Jacobi
