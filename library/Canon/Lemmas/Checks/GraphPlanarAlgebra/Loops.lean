/-
The loops of a bipartite graph as sequences of edges.
-/
import Canon.Lemmas.Checks.GraphPlanarAlgebra.Edges
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Loops in a bipartite graph

Jones and Penneys write a loop of length `2n` at an even vertex as `[ε₁ ε₂* ⋯ ε₂ₙ₋₁ ε₂ₙ*]`, where
the `εᵢ` are edges from even to odd vertices and a star stands for the opposite direction.  The
targets of `ε₂ᵢ₋₁` and `ε₂ᵢ` are equal, and so are the sources of `ε₂ᵢ` and `ε₂ᵢ₊₁`, and those of
`ε₂ₙ` and `ε₁`.  The library has closed paths of darts.  Both are the same
(`Checks.GraphLoops.bijective_toLoop`), and the number of loops of length `2n` at a vertex is the
diagonal entry of the power `2n` of the adjacency matrix (`Checks.GraphLoops.natCard_loop`).
-/

open BipartiteMultigraph Checks.GraphEdges

namespace Checks.GraphLoops

universe u

variable {V : Type u} {G : BipartiteMultigraph V}

/-- The pairs `(ε₁, ε₂), (ε₃, ε₄), …` form a path of edges from `v` to `w`: the two edges of a pair
have one target, the first edge begins at `v`, the second edge of each pair begins where the first
edge of the next pair does, and the last one begins at `w`. -/
def IsEdgePath : V → List (Edge G × Edge G) → V → Prop
  | v, [], w => v = w
  | v, e :: l, w => e.1.1.src = v ∧ e.1.1.dst = e.2.1.dst ∧ IsEdgePath e.2.1.src l w

/-- The sequence `ε₁ ε₂* ε₃ ε₄* ⋯` of darts. -/
def toDarts (l : List (Edge G × Edge G)) : List G.Dart :=
  l.flatMap fun e => [e.1.1, e.2.1.rev]

/-- Every pair has two darts. -/
theorem length_toDarts (l : List (Edge G × Edge G)) : (toDarts l).length = 2 * l.length := by
  simp [toDarts, List.length_flatMap, mul_comm]

/-- A path of edges is a path of darts. -/
theorem isPath_toDarts {v w : V} {l : List (Edge G × Edge G)} :
    IsPath v (toDarts l) w ↔ IsEdgePath v l w := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih =>
    exact and_congr_right fun _ => and_congr eq_comm ih

/-- The darts determine the edges. -/
theorem toDarts_injective : Function.Injective (toDarts (G := G)) := by
  intro l l' h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons => cases h
  | cons e l ih =>
    cases l' with
    | nil => cases h
    | cons e' l' =>
      simp only [toDarts, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have h2' : e.2.1 = e'.2.1 := by rw [← Dart.rev_rev e.2.1, h2, Dart.rev_rev]
      rw [ih h3, show e = e' from Prod.ext (Subtype.ext h1) (Subtype.ext h2')]

/-- Every path of even length from an even vertex is one of edges. -/
theorem exists_toDarts_eq {n : ℕ} {v w : V} (hv : G.side v = false) {l : List G.Dart}
    (hl : l.length = 2 * n) (h : IsPath v l w) : ∃ q, q.length = n ∧ toDarts q = l := by
  induction n generalizing v l with
  | zero => exact ⟨[], rfl, (List.length_eq_zero_iff.1 hl).symm⟩
  | succ n ih =>
    match l, hl, h with
    | d :: e :: l, hl, ⟨hd, he, h⟩ =>
      have hd' : G.side d.src = false := hd ▸ hv
      have he' : G.side e.rev.src = false := by
        change G.side e.dst = false
        rw [side_dst, he, side_dst, hd']
        rfl
      obtain ⟨q, hq, hq'⟩ := ih he' (by simpa [mul_add] using hl) h
      exact ⟨(⟨d, hd'⟩, ⟨e.rev, he'⟩) :: q, by simp [hq], by
        simp [toDarts, ← hq', Dart.rev_rev]⟩

/-- The loop of a closed path of edges at an even vertex. -/
def toLoop (n : ℕ) (q : {q : V × List (Edge G × Edge G) //
    G.side q.1 = false ∧ q.2.length = n ∧ IsEdgePath q.1 q.2 q.1}) : G.Loop (false, n) :=
  ⟨(q.1.1, toDarts q.1.2), q.2.1, by rw [length_toDarts, q.2.2.1], isPath_toDarts.2 q.2.2.2⟩

/-- **The loops are the closed paths of edges of Jones and Penneys.** -/
theorem bijective_toLoop (n : ℕ) : Function.Bijective (toLoop (G := G) n) := by
  refine ⟨fun q q' h => ?_, fun l => ?_⟩
  · have h' : (q.1.1, toDarts q.1.2) = (q'.1.1, toDarts q'.1.2) := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Prod.ext_iff.1 h').1 (toDarts_injective (Prod.ext_iff.1 h').2))
  · obtain ⟨⟨v, l⟩, hv, hl, h⟩ := l
    obtain ⟨q, hq, rfl⟩ := exists_toDarts_eq hv hl h
    exact ⟨⟨(v, q), hv, hq, isPath_toDarts.1 h⟩, rfl⟩

/-- A path of length `n + 1` is an edge followed by a path of length `n`. -/
def consEquiv (v w : V) (n : ℕ) : {l : List G.Dart // l.length = n + 1 ∧ IsPath v l w} ≃
    Σ u, Fin (G.adj v u) × {l : List G.Dart // l.length = n ∧ IsPath u l w} where
  toFun l := match l with
    | ⟨d :: l, hl, hd, h⟩ => ⟨d.dst, d.index.cast (by rw [hd]), l, by simpa using hl, h⟩
  invFun p := ⟨⟨v, p.1, p.2.1⟩ :: p.2.2.1, by simp [p.2.2.2.1], rfl, p.2.2.2.2⟩
  left_inv := by
    rintro ⟨_ | ⟨⟨a, b, i⟩, l⟩, hl, h⟩
    · cases hl
    · obtain ⟨rfl, h⟩ := h
      rfl
  right_inv _ := rfl

variable [Fintype V] [DecidableEq V]

/-- The paths of length `n` from `v` to `w` are finite in number, and are counted by an entry of the
power of the adjacency matrix. -/
theorem natCard_isPath (v w : V) (n : ℕ) :
    Finite {l : List G.Dart // l.length = n ∧ IsPath v l w} ∧
      Nat.card {l : List G.Dart // l.length = n ∧ IsPath v l w} = (Matrix.of G.adj ^ n) v w := by
  induction n generalizing v with
  | zero =>
    have h : ∀ l : {l : List G.Dart // l.length = 0 ∧ IsPath v l w}, l.1 = [] ∧ v = w := by
      rintro ⟨_ | _, hl, h⟩
      · exact ⟨rfl, h⟩
      · cases hl
    have : Subsingleton {l : List G.Dart // l.length = 0 ∧ IsPath v l w} :=
      ⟨fun l l' => Subtype.ext ((h l).1.trans (h l').1.symm)⟩
    refine ⟨inferInstance, ?_⟩
    rw [pow_zero, Matrix.one_apply]
    split_ifs with hvw
    · exact Nat.card_eq_one_iff_unique.2 ⟨this, ⟨[], rfl, hvw⟩⟩
    · have : IsEmpty {l : List G.Dart // l.length = 0 ∧ IsPath v l w} := ⟨fun l => hvw (h l).2⟩
      exact Nat.card_of_isEmpty
  | succ n ih =>
    have := fun u => (ih u).1
    refine ⟨Finite.of_equiv _ (consEquiv v w n).symm, ?_⟩
    rw [Nat.card_congr (consEquiv v w n), Nat.card_sigma, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [Nat.card_prod, Nat.card_fin, (ih u).2]; rfl

/-- **The number of loops of length `2n` at a vertex** is the diagonal entry of the power `2n` of
the adjacency matrix. -/
theorem natCard_loop (v : V) (n : ℕ) :
    Nat.card {l : G.Loop (G.side v, n) // l.1.1 = v} = (Matrix.of G.adj ^ (2 * n)) v v := by
  rw [← (natCard_isPath v v (2 * n)).2]
  exact Nat.card_congr
    { toFun := fun l => ⟨l.1.1.2, l.1.2.2.1, by
        have h := l.1.2.2.2
        rwa [l.2] at h⟩
      invFun := fun l => ⟨⟨(v, l.1), rfl, l.2⟩, rfl⟩
      left_inv := fun l => Subtype.ext (Subtype.ext (Prod.ext l.2.symm rfl))
      right_inv := fun _ => rfl }

end Checks.GraphLoops
