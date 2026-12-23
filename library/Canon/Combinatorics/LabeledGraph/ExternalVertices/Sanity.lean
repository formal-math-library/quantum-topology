import Canon.Combinatorics.LabeledGraph.ExternalVertices
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Tests for external and internal vertices

The tripod, a centre joined to three leaves: the leaves have valency `1` and the centre valency
`3`; the leaves form a choice of external vertices whose only internal vertex is the centre; so
does a single leaf, with other internal vertices; the centre is external for no choice. A vertex
that is the tail of no edge direction is never external. The choices of external vertices are
the sets of vertices of valency `1`. The star with `n` leaves has `n` external vertices, and
the star with leaves of two kinds has its external vertices split into inputs and outputs.
-/

namespace ExternalVertexChoice.Sanity

universe u v

variable {V : Type u} {E : Type v} {tail : E → V}

/-- The tail map of the tripod: the vertices are a centre `none` and three leaves `some i`; the
edge direction `(i, false)` starts at the leaf `i`, and `(i, true)` starts at the centre. -/
def tripodTail (e : Fin 3 × Bool) : Option (Fin 3) :=
  if e.2 then none else some e.1

/-- The reversal of directions on the tripod. -/
def tripodRev (e : Fin 3 × Bool) : Fin 3 × Bool :=
  (e.1, !e.2)

/-- The tripod is a graph of the source's kind: reversing directions is an involution without
fixed points, and it exchanges the edge direction leaving a leaf with the one arriving there. -/
theorem tripodRev_involutive :
    (∀ e, tripodRev (tripodRev e) = e) ∧ (∀ e, tripodRev e ≠ e) ∧
      ∀ i, tripodTail (tripodRev (i, false)) = none := by
  decide

/-- Each leaf of the tripod has valency `1`. -/
theorem valency_tripodTail_some (i : Fin 3) : valency tripodTail (some i) = 1 := by
  have h : {e | tripodTail e = some i} = {(i, false)} := by
    ext ⟨j, b⟩
    cases b
    · exact ⟨fun hj => Prod.ext (Option.some.inj hj) rfl,
        fun hj => congrArg some (Prod.mk.inj hj).1⟩
    · exact ⟨fun hj => absurd hj (by simp [tripodTail]),
        fun hj => absurd (Prod.mk.inj hj).2 (by simp)⟩
  rw [valency, h, Set.encard_singleton]

/-- The centre of the tripod has valency `3`. -/
theorem valency_tripodTail_none : valency tripodTail none = 3 := by
  have h : {e | tripodTail e = none} = Set.range fun i : Fin 3 => (i, true) := by
    ext ⟨j, b⟩
    cases b <;> simp [tripodTail]
  have hinj : Function.Injective fun i : Fin 3 => (i, true) := fun i j hij => (Prod.mk.inj hij).1
  rw [valency, h, ← Set.image_univ, hinj.encard_image, Set.encard_univ]
  simp

/-- A vertex with infinitely many edge directions starting there has infinite valency. -/
theorem valency_const_nat : valency (fun _ : ℕ => ()) () = ⊤ := by
  have h : {e : ℕ | (fun _ : ℕ => ()) e = ()} = Set.univ := Set.eq_univ_of_forall fun _ => rfl
  rw [valency, h, Set.encard_univ]
  simp

/-- The leaves of the tripod form a choice of external vertices. -/
def tripodLeaves : ExternalVertexChoice tripodTail where
  ext := Set.range some
  valency_eq_one := by
    rintro _ ⟨i, rfl⟩
    exact valency_tripodTail_some i

/-- With the three leaves external, the centre is the only internal vertex of the tripod. -/
theorem internal_tripodLeaves : tripodLeaves.internal = {none} := by
  ext v
  cases v <;> simp [internal, tripodLeaves]

/-- One leaf alone is also a choice of external vertices of the tripod. -/
def tripodLeaf : ExternalVertexChoice tripodTail where
  ext := {some 0}
  valency_eq_one := by
    rintro _ rfl
    exact valency_tripodTail_some 0

/-- With one leaf external, the centre and the two other leaves are internal: the internal
vertices depend on the choice. -/
theorem internal_tripodLeaf : tripodLeaf.internal = {none, some 1, some 2} := by
  ext v
  cases v with
  | none => simp [internal, tripodLeaf]
  | some i => fin_cases i <;> simp [internal, tripodLeaf]

/-- The centre of the tripod, of valency `3`, is external for no choice. -/
theorem none_notMem_ext_tripod (c : ExternalVertexChoice tripodTail) : none ∉ c.ext := fun h => by
  have h1 := c.valency_eq_one none h
  rw [valency_tripodTail_none] at h1
  exact absurd h1 (by decide)

/-- An external vertex is the tail of exactly one edge direction. -/
theorem existsUnique_tail_eq (c : ExternalVertexChoice tail) {v : V} (hv : v ∈ c.ext) :
    ∃! e, tail e = v := by
  obtain ⟨e, he⟩ := Set.encard_eq_one.1 (c.valency_eq_one v hv)
  have hmem : ∀ e', tail e' = v ↔ e' = e := fun e' => by
    have h := Set.ext_iff.1 he e'
    exact h
  exact ⟨e, (hmem e).2 rfl, fun e' he' => (hmem e').1 he'⟩

/-- In a graph without edge directions no vertex is external: an isolated vertex has valency
`0`, not `1`. -/
theorem ext_eq_empty_of_isEmpty [IsEmpty E] (c : ExternalVertexChoice tail) : c.ext = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hv => (existsUnique_tail_eq c hv).exists.elim fun e _ =>
    isEmptyElim e

/-- The choices of external vertices are exactly the sets of vertices of valency `1`. -/
theorem exists_ext_eq_iff (S : Set V) :
    (∃ c : ExternalVertexChoice tail, c.ext = S) ↔ ∀ v ∈ S, valency tail v = 1 :=
  ⟨fun ⟨c, hc⟩ => hc ▸ c.valency_eq_one, fun h => ⟨⟨S, h⟩, rfl⟩⟩

/-- A vertex is internal exactly when it is not external. -/
theorem mem_internal_iff (c : ExternalVertexChoice tail) (v : V) : v ∈ c.internal ↔ v ∉ c.ext :=
  Iff.rfl

/-- The external and the internal vertices divide the vertex set into two parts. -/
theorem isCompl_ext_internal (c : ExternalVertexChoice tail) : IsCompl c.ext c.internal :=
  isCompl_compl

/-- A vertex whose valency is not `1` is internal for every choice. -/
theorem mem_internal_of_valency_ne_one (c : ExternalVertexChoice tail) {v : V}
    (hv : valency tail v ≠ 1) : v ∈ c.internal :=
  fun h => hv (c.valency_eq_one v h)

/-- A vertex of infinite valency is internal for every choice. -/
theorem mem_internal_of_valency_eq_top (c : ExternalVertexChoice tail) {v : V}
    (hv : valency tail v = ⊤) : v ∈ c.internal :=
  mem_internal_of_valency_ne_one c (by rw [hv]; exact ENat.top_ne_one)

/-! ### Stars: graphs with `n` external vertices, and with inputs and outputs -/

/-- The tail map of the star with leaves indexed by `ι`: the vertices are a centre `none` and
the leaves `some i`; the edge direction `(i, false)` starts at the leaf `i`, and `(i, true)`
starts at the centre. The tripod is the star with three leaves. -/
def starTail (ι : Type) (e : ι × Bool) : Option ι :=
  if e.2 then none else some e.1

/-- Each leaf of a star has valency `1`. -/
theorem valency_starTail_some (ι : Type) (i : ι) : valency (starTail ι) (some i) = 1 := by
  have h : {e | starTail ι e = some i} = {(i, false)} := by
    ext ⟨j, b⟩
    cases b
    · exact ⟨fun hj => Prod.ext (Option.some.inj hj) rfl,
        fun hj => congrArg some (Prod.mk.inj hj).1⟩
    · exact ⟨fun hj => absurd hj (by simp [starTail]),
        fun hj => absurd (Prod.mk.inj hj).2 (by simp)⟩
  rw [valency, h, Set.encard_singleton]

/-- The leaves of a star form a choice of external vertices. -/
def starLeaves (ι : Type) : ExternalVertexChoice (starTail ι) where
  ext := Set.range some
  valency_eq_one := by
    rintro _ ⟨i, rfl⟩
    exact valency_starTail_some ι i

/-- For every `n` there is a graph with a choice of exactly `n` external vertices: the star with
`n` leaves, all of them external. -/
theorem ncard_ext_starLeaves (n : ℕ) : (starLeaves (Fin n)).ext.ncard = n := by
  change (Set.range (some : Fin n → Option (Fin n))).ncard = n
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (Option.some_injective _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- With all leaves external, the centre is the only internal vertex of a star. -/
theorem internal_starLeaves (ι : Type) : (starLeaves ι).internal = {none} := by
  ext v
  cases v <;> simp [internal, starLeaves]

/-- A graph with `n + m` external vertices split into `n` inputs and `m` outputs: in the star
with leaves indexed by `Fin n ⊕ Fin m`, the external vertices are the `n` leaves of the first
kind together with the `m` leaves of the second kind, and no leaf is of both kinds. -/
theorem ext_starLeaves_sum (n m : ℕ) :
    (starLeaves (Fin n ⊕ Fin m)).ext =
        Set.range (fun i : Fin n => some (Sum.inl i)) ∪
          Set.range (fun j : Fin m => some (Sum.inr j)) ∧
      Disjoint (Set.range fun i : Fin n => (some (Sum.inl i) : Option (Fin n ⊕ Fin m)))
        (Set.range fun j : Fin m => (some (Sum.inr j) : Option (Fin n ⊕ Fin m))) ∧
      (Set.range fun i : Fin n => (some (Sum.inl i) : Option (Fin n ⊕ Fin m))).ncard = n ∧
      (Set.range fun j : Fin m => (some (Sum.inr j) : Option (Fin n ⊕ Fin m))).ncard = m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inr_ne_inl (Option.some.inj hj)
  · have hinj : Function.Injective fun i : Fin n => (some (Sum.inl i) : Option (Fin n ⊕ Fin m)) :=
      (Option.some_injective _).comp Sum.inl_injective
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hinj : Function.Injective fun j : Fin m => (some (Sum.inr j) : Option (Fin n ⊕ Fin m)) :=
      (Option.some_injective _).comp Sum.inr_injective
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]

end ExternalVertexChoice.Sanity
