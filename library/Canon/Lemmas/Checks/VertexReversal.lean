/-
Two graphs that differ by the orientation of exactly one trivalent vertex.
-/
import Canon.Jacobi.KnotSeries
import Canon.Lemmas.Jacobi.TangleSpace

/-!
# Reversing the orientation of one vertex

To orient a graph, say at each of its trivalent vertices in which cyclic order the half-edges leave
it.  Two oriented graphs differ by the orientation of exactly one vertex `v` if the half-edges of
one are those of the other, with the same ends and the same edges, and the cyclic orders agree at
all vertices but `v`, where they are opposite.  Up to the choice of the first half-edge at every
vertex this is `Jacobi.Diagram.reverseVertex`, and the classes of two such graphs are opposite: the
relation AS.

## Main results

* `Checks.VertexReversal.differOnlyAt_iff`: the graphs that differ from `D` by the orientation of
  `v` alone are `D.reverseVertex v` with its slots rotated.
* `Checks.VertexReversal.closedClass_eq_neg`: the relation AS for all such pairs of graphs.
-/

namespace Checks.VertexReversal

open Jacobi Jacobi.Diagram

variable {V L : Type*}

/-- The next half-edge in the cyclic order at its vertex; a leg is the only one at its vertex. -/
def next : Equiv.Perm (HalfEdge V L) :=
  Equiv.sumCongr ((Equiv.refl V).prodCongr (Equiv.addRight 1)) (Equiv.refl L)

/-- Two oriented graphs differ by the orientation of exactly one trivalent vertex `v`. -/
def DifferOnlyAt (D D' : Diagram V L) (v : V) : Prop :=
  ∃ σ : Equiv.Perm (HalfEdge V L), (∀ x, vertexOf (σ x) = vertexOf x) ∧
    (∀ x, D'.pair (σ x) = σ (D.pair x)) ∧
    (∀ x, vertexOf x ≠ Sum.inl v → σ (next x) = next (σ x)) ∧
    ∀ x, vertexOf x = Sum.inl v → σ (next x) = next.symm (σ x)

/-- The rotation of the slots of every vertex `w` by `r w`. -/
def turn (r : V → Fin 3) : Equiv.Perm (HalfEdge V L) :=
  Equiv.sumCongr (Equiv.prodShear (Equiv.refl V) fun w => Equiv.addRight (r w)) (Equiv.refl L)

/-- Slot `i` of a vertex is followed by slot `i + 1`. -/
@[simp] theorem next_inl (w : V) (i : Fin 3) :
    (next : Equiv.Perm (HalfEdge V L)) (Sum.inl (w, i)) = Sum.inl (w, i + 1) := rfl

/-- Slot `i` of a vertex is preceded by slot `i - 1`. -/
@[simp] theorem next_symm_inl (w : V) (i : Fin 3) :
    (next : Equiv.Perm (HalfEdge V L)).symm (Sum.inl (w, i)) = Sum.inl (w, i - 1) := by
  simp [next, sub_eq_add_neg]

/-- A leg is followed by itself. -/
@[simp] theorem next_inr (l : L) : (next : Equiv.Perm (HalfEdge V L)) (Sum.inr l) = Sum.inr l := rfl

/-- The rotation sends slot `i` of the vertex `w` to slot `i + r w`. -/
@[simp] theorem turn_inl (r : V → Fin 3) (w : V) (i : Fin 3) :
    (turn r : Equiv.Perm (HalfEdge V L)) (Sum.inl (w, i)) = Sum.inl (w, i + r w) := rfl

/-- The rotation fixes the legs. -/
@[simp] theorem turn_inr (r : V → Fin 3) (l : L) :
    (turn r : Equiv.Perm (HalfEdge V L)) (Sum.inr l) = Sum.inr l := rfl

/-- A permutation of the half-edges that keeps their vertices sends the first slot of each vertex to
some slot of the same vertex. -/
theorem exists_apply_zero {σ : Equiv.Perm (HalfEdge V L)} (hσ : ∀ x, vertexOf (σ x) = vertexOf x) :
    ∃ r : V → Fin 3, ∀ w, σ (Sum.inl (w, 0)) = Sum.inl (w, r w) := by
  have h : ∀ w, ∃ j, σ (Sum.inl (w, 0)) = Sum.inl (w, j) := by
    intro w
    have := hσ (Sum.inl (w, 0))
    rcases hx : σ (Sum.inl (w, 0)) with ⟨u, j⟩ | l
    · rw [hx] at this
      exact ⟨j, by rw [show u = w from Sum.inl_injective this]⟩
    · rw [hx] at this
      exact absurd this (by simp [vertexOf])
  choose r hr using h
  exact ⟨r, hr⟩

/-- The graphs that differ from `D` by the orientation of the vertex `v` alone are those obtained
from `D.reverseVertex v` by rotating the slots of the vertices. -/
theorem differOnlyAt_iff [DecidableEq V] [DecidableEq L] {D D' : Diagram V L} {v : V} :
    DifferOnlyAt D D' v ↔ ∃ r : V → Fin 3, D' = (D.reverseVertex v).map (turn r) := by
  constructor
  · rintro ⟨σ, hσ, hpair, hkeep, hturn⟩
    obtain ⟨r, hr⟩ := exists_apply_zero hσ
    refine ⟨r, ?_⟩
    have hl : ∀ l, σ (Sum.inr l) = Sum.inr l := fun l => by
      have := hσ (Sum.inr l)
      rcases hx : σ (Sum.inr l) with ⟨u, j⟩ | m
      · rw [hx] at this
        exact absurd this (by simp [vertexOf])
      · rw [hx] at this
        exact congrArg Sum.inr (Sum.inr_injective this)
    have key : σ = (Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))).trans (turn r) := by
      ext x
      rcases x with ⟨w, i⟩ | l
      · by_cases hw : w = v
        · subst hw
          have h1 := hturn (Sum.inl (w, 0)) rfl
          have h2 := hturn (Sum.inl (w, 1)) rfl
          simp only [next_inl, hr, next_symm_inl, zero_add] at h1 h2
          rw [h1, next_symm_inl] at h2
          fin_cases i
          · simp [hr, Equiv.swap_apply_of_ne_of_ne]
          · have h : ∀ a : Fin 3, a - 1 = 2 + a := by decide
            simp [h1, h]
          · have h : ∀ a : Fin 3, a - 1 - 1 = 1 + a := by decide
            have h2' : σ (Sum.inl (w, 2)) = Sum.inl (w, r w - 1 - 1) := h2
            simp [h2', h]
        · have hv : vertexOf (Sum.inl (w, (0 : Fin 3)) : HalfEdge V L) ≠ Sum.inl v := by
            simpa [vertexOf] using hw
          have h1 := hkeep (Sum.inl (w, 0)) hv
          have h2 := hkeep (Sum.inl (w, 1)) (by simpa [vertexOf] using hw)
          simp only [next_inl, hr, zero_add] at h1 h2
          rw [h1, next_inl] at h2
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw]),
            turn_inl]
          fin_cases i
          · simp [hr]
          · simp only [Fin.mk_one, h1, add_comm]
          · have h : ∀ a : Fin 3, a + 1 + 1 = 2 + a := by decide
            have h2' : σ (Sum.inl (w, 2)) = Sum.inl (w, r w + 1 + 1) := h2
            simp [h2', h]
      · rw [hl, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), turn_inr]
    have hD : D' = D.map σ := by
      ext x
      rw [map_pair, ← hpair, Equiv.apply_symm_apply]
    rw [hD, key, reverseVertex, conj, map_map]
  · rintro ⟨r, rfl⟩
    refine ⟨(Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2))).trans (turn r), ?_, ?_, ?_, ?_⟩
    · rintro (⟨w, i⟩ | l)
      · by_cases hw : w = v
        · subst hw
          fin_cases i <;> simp [vertexOf, Equiv.swap_apply_of_ne_of_ne]
        · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw])]
          rfl
      · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        rfl
    · intro x
      rw [reverseVertex, conj, map_map, map_pair_apply]
    · rintro (⟨w, i⟩ | l) hx
      · have hw : w ≠ v := fun h => hx (congrArg Sum.inl h)
        rw [next_inl, Equiv.trans_apply, Equiv.trans_apply,
          Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw]),
          Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw]), turn_inl, turn_inl, next_inl,
          add_right_comm]
      · rw [next_inr, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),
          turn_inr, next_inr]
    · rintro (⟨w, i⟩ | l) hx
      · obtain rfl : w = v := Sum.inl_injective hx
        have h1 : ∀ a : Fin 3, 2 + a = a - 1 := by decide
        have h2 : ∀ a : Fin 3, 1 + a = 2 + a - 1 := by decide
        fin_cases i
        · simp [Equiv.swap_apply_of_ne_of_ne, h1]
        · show turn r (Equiv.swap _ _ (Sum.inl (w, 2))) = _
          simp [h2]
        · simp [Equiv.swap_apply_of_ne_of_ne]
      · exact absurd hx (by simp [vertexOf])

/-- Exchanging two of the three half-edges at a vertex changes the sign of the class. -/
theorem closedClass_swap (k : Type*) [Field k] [CharZero k] {t s : ℕ} (D : Diagram (Fin t) (Fin s))
    (v : Fin t) {i j : Fin 3} (hij : i ≠ j) :
    (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).closedClass k = -D.closedClass k := by
  by_cases h : D.IsLegLinked
  · have h' : (D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).IsLegLinked := fun u =>
      (h u).imp fun _ hl => Linked.conj_swap_slots v i j hl
    rw [closedClass, closedClass, dif_pos h', dif_pos h]
    exact TangleSpace.of_swapSlots (D.toTangleDiagram h) v hij
  · have h' : ¬(D.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))).IsLegLinked := fun h' =>
      h fun u => (h' u).imp fun _ hl => by
        have := Linked.conj_swap_slots v i j hl
        rwa [← conj_mul, Equiv.swap_mul_self, conj_one] at this
    rw [closedClass, closedClass, dif_neg h', dif_neg h, neg_zero]

/-- Rotating the slots of the vertices keeps the class. -/
theorem closedClass_turn (k : Type*) [Field k] [CharZero k] {t s : ℕ} (r : Fin t → Fin 3)
    (D : Diagram (Fin t) (Fin s)) : (D.map (turn r)).closedClass k = D.closedClass k := by
  have one (v : Fin t) (c : Fin 3) (D : Diagram (Fin t) (Fin s)) :
      (D.map (turn (Pi.single v c))).closedClass k = D.closedClass k := by
    have swaps (i j l m : Fin 3) (hij : i ≠ j) (hlm : l ≠ m)
        (hc : ∀ a, a + c = Equiv.swap i j (Equiv.swap l m a)) :
        (D.map (turn (Pi.single v c))).closedClass k = D.closedClass k := by
      rw [← neg_neg (D.closedClass k), ← closedClass_swap k D v hlm,
        ← closedClass_swap k _ v hij, ← conj_mul]
      congr 2
      ext x
      rcases x with ⟨w, a⟩ | b
      · by_cases hw : w = v
        · subst hw
          have hinj : Function.Injective fun a : Fin 3 =>
              (Sum.inl (w, a) : HalfEdge (Fin t) (Fin s)) :=
            fun a b h => congrArg Prod.snd (Sum.inl_injective h)
          rw [turn_inl, Pi.single_eq_same, hc, Equiv.Perm.mul_apply, hinj.swap_apply,
            hinj.swap_apply]
        · have h (p q : Fin 3) : Equiv.swap (Sum.inl (v, p)) (Sum.inl (v, q)) (Sum.inl (w, a)) =
              (Sum.inl (w, a) : HalfEdge (Fin t) (Fin s)) :=
            Equiv.swap_apply_of_ne_of_ne (by simp [hw]) (by simp [hw])
          rw [turn_inl, Pi.single_eq_of_ne hw, add_zero, Equiv.Perm.mul_apply, h, h]
      · rfl
    fin_cases c
    · exact congrArg _ ((congrArg (D.map ·) (by ext x; rcases x with ⟨w, a⟩ | b <;> simp)).trans
        D.map_refl)
    · exact swaps 0 1 1 2 (by decide) (by decide) (by decide)
    · exact swaps 1 2 0 1 (by decide) (by decide) (by decide)
  have all (S : Finset (Fin t)) :
      (D.map (turn fun w => if w ∈ S then r w else 0)).closedClass k = D.closedClass k := by
    induction S using Finset.induction_on with
    | empty =>
      exact congrArg _ ((congrArg (D.map ·) (by ext x; rcases x with ⟨w, a⟩ | b <;> simp)).trans
        D.map_refl)
    | insert a S ha ih =>
      refine Eq.trans ?_ ((one a (r a) _).trans ih)
      rw [map_map]
      congr 2
      ext x
      rcases x with ⟨w, b⟩ | b
      · by_cases hw : w = a
        · subst hw
          simp [ha]
        · simp [hw]
      · simp
  simpa using all Finset.univ

/-- The relation AS: if two graphs differ by the orientation of exactly one vertex, then their
classes are opposite. -/
theorem closedClass_eq_neg (k : Type*) [Field k] [CharZero k] {t s : ℕ}
    {D D' : Diagram (Fin t) (Fin s)} {v : Fin t} (h : DifferOnlyAt D D' v) :
    D'.closedClass k = -D.closedClass k := by
  obtain ⟨r, rfl⟩ := differOnlyAt_iff.mp h
  rw [closedClass_turn, reverseVertex, closedClass_swap k D v (by decide)]

end Checks.VertexReversal
