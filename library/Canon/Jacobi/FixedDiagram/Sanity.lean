import Canon.Jacobi.FixedDiagram
import Canon.Jacobi.Connected.Sanity
import Canon.Lemmas.Jacobi.Vogel

/-!
# Tests of `Jacobi.fixedDiagrams`

The smallest fixed diagrams (the strut, the tripod, the theta graph), classes that are not fixed
diagrams (the empty graph, two struts, twice the strut), the fixed diagrams without trivalent
vertices, the antisymmetry relation and the role of the numbering of the legs, and the span of
the fixed diagrams with `n` legs, which is the connected part of the space of diagrams on `n`
numbered points.
-/

namespace Jacobi

namespace FixedDiagramSanity

open Diagram

variable (R : Type*) [CommRing R]

section Examples

/-- The class modulo AS and IHX of a connected graph with `n` numbered legs, on any finite set
of trivalent vertices, is a fixed diagram. -/
theorem cls_mem {V : Type*} [Fintype V] {n : ℕ} {D : Diagram V (Fin n)} (hD : D.Connected) :
    D.cls R ∈ fixedDiagrams R n :=
  ⟨_, _, hD.relabel _, rfl⟩

/-- The strut, one edge joining two legs, is a fixed diagram with two legs. -/
theorem strut_mem : DiagramSanity.strut.cls R ∈ fixedDiagrams R 2 :=
  cls_mem R OperationsSanity.connected_strut

/-- The tripod, one trivalent vertex joined to three legs that are numbered in the cyclic order
of the vertex, is a fixed diagram with three legs. -/
theorem tripod_mem : Diagram.tripod.cls R ∈ fixedDiagrams R 3 :=
  cls_mem R Diagram.tripod_connected

/-- The theta graph, two trivalent vertices joined by three edges, is a fixed diagram without
legs. -/
theorem theta_mem :
    (Diagram.theta.relabelLegs (Equiv.equivOfIsEmpty Empty (Fin 0))).cls R ∈ fixedDiagrams R 0 :=
  cls_mem R (OperationsSanity.connected_theta.relabelLegs _)

/-- A uni-trivalent graph with numbered legs gives a fixed diagram when the simple graph on its
vertices and legs, in which two of them are adjacent when an edge joins them, is connected. -/
theorem cls_mem_of_simpleGraph_connected {V : Type*} [Fintype V] {n : ℕ}
    (D : Diagram V (Fin n)) (h : (SimpleGraph.fromRel D.Adj).Connected) :
    D.cls R ∈ fixedDiagrams R n :=
  cls_mem R ((OperationsSanity.connected_iff_simpleGraph D).mpr h)

end Examples

section Span

/-- The fixed diagrams with `n` legs span the connected part of the space of diagrams on `n`
numbered points: this submodule is the space of fixed diagrams with `n` legs. -/
theorem span_eq_connSubmodule (n : ℕ) :
    Submodule.span R (fixedDiagrams R n) = connSubmodule R (Fin n) :=
  rfl

/-- A fixed diagram lies in the connected part of the space of diagrams. -/
theorem mem_connSubmodule {n : ℕ} {x : Space R (Fin n)} (hx : x ∈ fixedDiagrams R n) :
    x ∈ connSubmodule R (Fin n) :=
  Submodule.subset_span hx

end Span

section NonExamples

/-- The class of a graph without trivalent vertices is a fixed diagram exactly when the graph is
connected. -/
theorem of_zero_mem_iff [Nontrivial R] {n : ℕ} (D : Diagram (Fin 0) (Fin n)) :
    Space.of R 0 D ∈ fixedDiagrams R n ↔ D.Connected := by
  refine ⟨fun h => ?_, fun h => ⟨0, D, h, rfl⟩⟩
  by_contra hD
  refine ConnectedSanity.cls_ne_zero_of_isEmpty (R := R) D
    ((ConnectedSanity.cls_mem_iff_of_not_connected hD).mp ?_)
  rw [Diagram.cls_fin]
  exact mem_connSubmodule R h

/-- The empty graph is not a fixed diagram: a connected graph has a vertex. -/
theorem empty_notMem : ∀ D : Diagram (Fin 0) (Fin 0), Space.of ℚ 0 D ∉ fixedDiagrams ℚ 0 :=
  fun D h => OperationsSanity.not_connected_of_isEmpty D ((of_zero_mem_iff ℚ D).mp h)

/-- Two struts side by side are not a fixed diagram: no graph with four legs and no trivalent
vertex is one. -/
theorem two_struts_notMem :
    ∀ D : Diagram (Fin 0) (Fin 4), Space.of ℚ 0 D ∉ fixedDiagrams ℚ 4 :=
  fun D h => ConnectedSanity.not_connected_two_struts D ((of_zero_mem_iff ℚ D).mp h)

/-- The fixed diagrams are the diagrams, not their linear combinations: twice the strut, the
class of a graph with two legs and no trivalent vertex, is not a fixed diagram. -/
theorem two_smul_strut_notMem :
    ∀ D : Diagram (Fin 0) (Fin 2), (2 : ℚ) • Space.of ℚ 0 D ∉ fixedDiagrams ℚ 2 := by
  rintro D ⟨m, D', -, h⟩
  have h2 := congrArg (ConnectedSanity.vertexFreeSum ℚ (Fin 2)) h
  rw [map_smul, ConnectedSanity.vertexFreeSum, Space.lift_of, Space.lift_of, if_pos rfl] at h2
  split_ifs at h2 <;> norm_num at h2

end NonExamples

section Counting

/-- A connected graph without trivalent vertices is the strut: it has exactly two legs. -/
theorem eq_two_of_connected {V : Type*} [IsEmpty V] {n : ℕ} (D : Diagram V (Fin n))
    (hD : D.Connected) : n = 2 := by
  obtain ⟨⟨a⟩, h⟩ := hD
  rcases a with v | l₀
  · exact isEmptyElim v
  rcases hp : D.pair (Sum.inr l₀) with ⟨v, _⟩ | l₁
  · exact isEmptyElim v
  have hne : l₁ ≠ l₀ := fun e => D.pair_ne (Sum.inr l₀) (by rw [hp, e])
  have key : ∀ b, D.Linked (Sum.inr l₀) b → b = Sum.inr l₀ ∨ b = Sum.inr l₁ := by
    intro b hb
    induction hb with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨x, rfl, rfl⟩ := hbc
      rcases x with ⟨v, _⟩ | m
      · exact isEmptyElim v
      · rcases ih with ih | ih
        · have hm : m = l₀ := Sum.inr.inj ih
          subst hm
          rw [hp]
          exact Or.inr rfl
        · have hm : m = l₁ := Sum.inr.inj ih
          subst hm
          rw [← hp, D.pair_pair]
          exact Or.inl rfl
  have huniv : (Finset.univ : Finset (Fin n)) = {l₀, l₁} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases key _ (h (Sum.inr l₀) (Sum.inr m)) with hm | hm
    · exact Or.inl (Sum.inr.inj hm)
    · exact Or.inr (Sum.inr.inj hm)
  have hcard := congrArg Finset.card huniv
  rwa [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne.symm] at hcard

/-- A fixed diagram without trivalent vertices has exactly two legs: it is the strut. -/
theorem eq_two_of_of_zero_mem [Nontrivial R] {n : ℕ} (D : Diagram (Fin 0) (Fin n))
    (h : Space.of R 0 D ∈ fixedDiagrams R n) : n = 2 :=
  eq_two_of_connected D ((of_zero_mem_iff R D).mp h)

end Counting

section Relations

/-- The antisymmetry relation for fixed diagrams: the negative of a fixed diagram with a
trivalent vertex is the fixed diagram in which two half-edges at that vertex are exchanged. -/
theorem neg_cls_mem {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} {D : Diagram V (Fin n)}
    (hD : D.Connected) (v : V) : - D.cls R ∈ fixedDiagrams R n := by
  rw [← Diagram.cls_swap_slots D v (show (0 : Fin 3) ≠ 1 by decide)]
  exact cls_mem R (hD.conj_swap_slots v 0 1)

/-- Renumbering the legs of a fixed diagram by a permutation gives a fixed diagram. -/
theorem relabelLegs_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {x : Space R (Fin n)}
    (hx : x ∈ fixedDiagrams R n) : Space.relabelLegs R σ x ∈ fixedDiagrams R n := by
  obtain ⟨m, D, hD, rfl⟩ := hx
  exact ⟨m, _, hD.relabelLegs σ, Space.relabelLegs_of R σ m D⟩

/-- The numbering of the legs is part of a fixed diagram: exchanging the numbers of two legs of
the tripod gives the negative of the tripod, another fixed diagram. -/
theorem relabelLegs_swap_tripod :
    Space.relabelLegs ℚ (Equiv.swap 0 1) (Diagram.tripod.cls ℚ) = - Diagram.tripod.cls ℚ ∧
      Space.relabelLegs ℚ (Equiv.swap 0 1) (Diagram.tripod.cls ℚ) ≠ Diagram.tripod.cls ℚ := by
  have h : Space.relabelLegs ℚ (Equiv.swap 0 1) (Diagram.tripod.cls ℚ) =
      (Diagram.tripod.relabelLegs (Equiv.swap 0 1)).cls ℚ := by
    rw [Diagram.cls_fin, Diagram.cls_fin, Space.relabelLegs_of]
  rw [h]
  exact ⟨SpaceSanity.tripod_relabelLegs_swap, SpaceSanity.tripod_relabelLegs_swap_ne⟩

end Relations

end FixedDiagramSanity

end Jacobi
