import Canon.Jacobi.OpenDiagram.Strutless
import Canon.Jacobi.OpenDiagram.Sanity

/-!
# Tests of `Jacobi.OpenDiagram.IsStrutless`

Strutless diagrams are those in which every leg sits on an internal vertex, and those in which
the component of every leg has an internal vertex. The tripod, the lollipop and the empty diagram
are strutless; the strut, and every diagram without internal vertices that has a leg, is not. A
disjoint union is strutless exactly when both parts are.
-/

namespace Jacobi

namespace OpenDiagram

open Diagram

variable {V L W M : Type*}

/-- A diagram is strutless exactly when every leg is joined by its edge to an internal vertex. -/
theorem isStrutless_iff_legsOnVertices (D : OpenDiagram V L) :
    D.IsStrutless ↔ D.toDiagram.LegsOnVertices := by
  constructor
  · intro h l
    rcases hl : D.pair (Sum.inr l) with p | l'
    · exact ⟨p, rfl⟩
    · exact absurd hl (h l l')
  · intro h l l' hl
    obtain ⟨p, hp⟩ := h l
    rw [hp] at hl
    cases hl

/-- A diagram is strutless exactly when the connected component of every leg contains an
internal vertex: no component is a single edge between two legs. -/
theorem isStrutless_iff_linked_internal (D : OpenDiagram V L) :
    D.IsStrutless ↔ ∀ l : L, ∃ v : V, D.toDiagram.Linked (Sum.inr l) (Sum.inl v) := by
  constructor
  · intro h l
    rcases hl : D.pair (Sum.inr l) with ⟨v, i⟩ | l'
    · exact ⟨v, Relation.ReflTransGen.single ⟨Sum.inr l, rfl, by rw [hl]; rfl⟩⟩
    · exact absurd hl (h l l')
  · intro h l l' hl
    obtain ⟨v, hv⟩ := h l
    have hl' : D.pair (Sum.inr l') = Sum.inr l := by rw [← hl, D.pair_pair]
    have hleg : ∀ (x : HalfEdge V L) (m : L), vertexOf x = Sum.inr m → x = Sum.inr m := by
      rintro (⟨w, i⟩ | m') m hx
      · exact absurd hx (by simp [vertexOf])
      · exact congrArg Sum.inr (Sum.inr_injective hx)
    have key : ∀ b : V ⊕ L, D.toDiagram.Linked (Sum.inr l) b → b = Sum.inr l ∨ b = Sum.inr l' := by
      intro b hb
      induction hb with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        obtain ⟨x, hx, rfl⟩ := hbc
        rcases ih with rfl | rfl
        · rw [hleg x l hx, hl]
          exact Or.inr rfl
        · rw [hleg x l' hx, hl']
          exact Or.inl rfl
    rcases key _ hv with h' | h' <;> cases h'

/-- The empty diagram is strutless. -/
theorem isStrutless_empty : empty.IsStrutless :=
  fun l => l.elim

/-- The tripod is strutless. -/
theorem isStrutless_tripod : tripod.IsStrutless := by
  intro l l'
  revert l l'
  decide

/-- The lollipop is strutless. -/
theorem isStrutless_lollipop : lollipop.IsStrutless := by
  intro l l'
  revert l l'
  decide

/-- The strut is not strutless. -/
theorem not_isStrutless_strut : ¬ strut.IsStrutless :=
  fun h => h 0 1 (by decide)

/-- An open diagram that has a leg and no internal vertex is not strutless. -/
theorem not_isStrutless_of_isEmpty [IsEmpty V] (D : OpenDiagram V L) (l : L) :
    ¬ D.IsStrutless := by
  intro h
  rcases hl : D.pair (Sum.inr l) with ⟨v, i⟩ | l'
  · exact isEmptyElim v
  · exact h l l' hl

/-- No open diagram with two legs and no internal vertex is strutless. -/
theorem not_isStrutless_two_legs (D : OpenDiagram Empty (Fin 2)) : ¬ D.IsStrutless :=
  not_isStrutless_of_isEmpty D 0

/-- There is a strutless open diagram with one internal vertex and three legs. -/
theorem exists_isStrutless_one_three : ∃ D : OpenDiagram (Fin 1) (Fin 3), D.IsStrutless :=
  ⟨tripod, isStrutless_tripod⟩

/-- A disjoint union of open diagrams is strutless exactly when both parts are. -/
theorem isStrutless_sum_iff (D : OpenDiagram V L) (E : OpenDiagram W M) :
    (D.sum E).IsStrutless ↔ D.IsStrutless ∧ E.IsStrutless := by
  simp only [isStrutless_iff_legsOnVertices]
  have hD : ∀ l : L, (D.toDiagram.sum E.toDiagram).pair (Sum.inr (Sum.inl l)) =
      sumEquiv V W L M (Sum.inl (D.pair (Sum.inr l))) := fun l => sum_pair_inl _ _ (Sum.inr l)
  have hE : ∀ m : M, (D.toDiagram.sum E.toDiagram).pair (Sum.inr (Sum.inr m)) =
      sumEquiv V W L M (Sum.inr (E.pair (Sum.inr m))) := fun m => sum_pair_inr _ _ (Sum.inr m)
  constructor
  · intro h
    refine ⟨fun l => ?_, fun m => ?_⟩
    · obtain ⟨p, hp⟩ := h (Sum.inl l)
      rcases hl : D.pair (Sum.inr l) with q | l'
      · exact ⟨q, rfl⟩
      · have h1 := (hD l).symm.trans hp
        rw [hl] at h1
        cases h1
    · obtain ⟨p, hp⟩ := h (Sum.inr m)
      rcases hm : E.pair (Sum.inr m) with q | m'
      · exact ⟨q, rfl⟩
      · have h1 := (hE m).symm.trans hp
        rw [hm] at h1
        cases h1
  · rintro ⟨h1, h2⟩ (l | m)
    · obtain ⟨⟨v, i⟩, hp⟩ := h1 l
      exact ⟨(Sum.inl v, i), by rw [show (D.sum E).pair (Sum.inr (Sum.inl l)) = _ from hD l, hp]; rfl⟩
    · obtain ⟨⟨w, i⟩, hp⟩ := h2 m
      exact ⟨(Sum.inr w, i), by rw [show (D.sum E).pair (Sum.inr (Sum.inr m)) = _ from hE m, hp]; rfl⟩

/-- A tripod next to a strut is not strutless. -/
theorem not_isStrutless_tripod_sum_strut : ¬ (tripod.sum strut).IsStrutless :=
  fun h => not_isStrutless_strut ((isStrutless_sum_iff _ _).mp h).2

end OpenDiagram

end Jacobi
