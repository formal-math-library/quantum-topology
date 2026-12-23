/-
Insertion of a two-legged series into the edges of open Jacobi diagrams.
-/
import Canon.Jacobi.ChordSubstitution

/-!
# Insertion of two-legged series into edges

A series `β` of connected open diagrams with two legs is put into an edge of a diagram by cutting
the edge and joining the two legs of `β` to the two new ends.  Lescop's map `Ψ_β` of the completed
space `B` of open diagrams puts `d` copies of `β` into the edges of every connected component of
degree `d`; that it does not matter which edges these are is a theorem.  The symmetrization `χ`
carries it to the space `A(S¹)` of diagrams on the circle.

## Main definitions

* `Jacobi.TangleDiagram.cutEdges`: a diagram, cut at some of its half-edges.
* `Jacobi.IsEdgeInsertion β Ψ`: the map `Ψ` of `B` is `Ψ_β`.
* `Jacobi.IsLescopAutomorphism β ψ`: the map `ψ` of `A(S¹)` is `χ ∘ Ψ_β ∘ χ⁻¹`.
-/

noncomputable section

namespace Jacobi

open TangleSpace

namespace Diagram

variable {V L : Type*} {n : ℕ}

/-- The graph `D` together with `n` separate edges, the ends of which are the legs `(i, 0)` and
`(i, 1)`. -/
def addStruts (D : Diagram V L) (n : ℕ) : Diagram V (L ⊕ Fin n × Fin 2) :=
  haveI := D.finite_vertices
  haveI := D.finite_legs
  ofPerm (Equiv.sumAssoc (V × Fin 3) L (Fin n × Fin 2))
    (Equiv.sumCongr D.pair (Equiv.prodCongr (Equiv.refl (Fin n)) Fin.revPerm))
    (by rintro (x | ⟨i, b⟩) <;> simp)
    (by rintro (x | ⟨i, b⟩) <;> [simp [D.pair_ne]; (fin_cases b <;> simp)])

variable [DecidableEq V] [DecidableEq L]

/-- The graph `D` cut at the half-edges `c i`, for the `i` in a list: the edge of `c i` becomes two
edges, with the new ends `(i, 0)` and `(i, 1)`.  It arises from a separate edge when `c i` and the
end `(i, 0)` exchange their partners. -/
def cut (D : Diagram V L) (c : Fin n → HalfEdge V L) (l : List (Fin n)) :
    Diagram V (L ⊕ Fin n × Fin 2) :=
  l.foldr (fun i G => G.conj (Equiv.swap (Sum.map id Sum.inl (c i)) (Sum.inr (Sum.inr (i, 0)))))
    (D.addStruts n)

omit [DecidableEq V] [DecidableEq L] in
theorem map_inl_ne_inr (x : HalfEdge V L) (p : Fin n × Fin 2) :
    (Sum.map id Sum.inl x : HalfEdge V (L ⊕ Fin n × Fin 2)) ≠ Sum.inr (Sum.inr p) := by
  rcases x with x | l <;> simp

theorem swap_inr (x : HalfEdge V L) {i : Fin n} {p : Fin n × Fin 2} (h : p ≠ (i, 0)) :
    Equiv.swap (Sum.map id Sum.inl x : HalfEdge V (L ⊕ Fin n × Fin 2)) (Sum.inr (Sum.inr (i, 0)))
      (Sum.inr (Sum.inr p)) = Sum.inr (Sum.inr p) :=
  Equiv.swap_apply_of_ne_of_ne (map_inl_ne_inr x p).symm (by simpa using h)

theorem cut_pair_leg (D : Diagram V L) (c : Fin n → HalfEdge V L) {l : List (Fin n)} {i : Fin n}
    (hi : i ∉ l) :
    (D.cut c l).pair (Sum.inr (Sum.inr (i, 0))) = Sum.inr (Sum.inr (i, 1)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    change Equiv.swap _ _ ((D.cut c l).pair (Equiv.swap _ _ _)) = _
    rw [swap_inr _ (by simpa using hi.1), ih hi.2, swap_inr _ (by simp)]

theorem cut_pair_old (D : Diagram V L) (c : Fin n → HalfEdge V L) {l : List (Fin n)}
    (hl : l.Nodup) (x : HalfEdge V L) :
    (D.cut c l).pair (Sum.map id Sum.inl x) = Sum.map id Sum.inl (D.pair x) ∨
      ∃ p, (D.cut c l).pair (Sum.map id Sum.inl x) = Sum.inr (Sum.inr p) := by
  induction l with
  | nil => exact Or.inl (by rcases x with x | l <;> rfl)
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    change Equiv.swap _ _ ((D.cut c l).pair (Equiv.swap _ _ _)) = _ ∨
      ∃ p, Equiv.swap _ _ ((D.cut c l).pair (Equiv.swap _ _ _)) = _
    have key : ∀ y, y ≠ c i → Equiv.swap (Sum.map id Sum.inl (c i)) (Sum.inr (Sum.inr (i, 0)))
        (Sum.map id Sum.inl y) = (Sum.map id Sum.inl y : HalfEdge V (L ⊕ Fin n × Fin 2)) :=
      fun y hy => Equiv.swap_apply_of_ne_of_ne
        (fun e => hy (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩ e))
        (map_inl_ne_inr y _)
    by_cases hx : x = c i
    · rw [hx, Equiv.swap_apply_left, cut_pair_leg D c hl.1, swap_inr _ (by simp)]
      exact Or.inr ⟨_, rfl⟩
    rw [key x hx]
    rcases ih hl.2 with h | ⟨p, h⟩ <;> rw [h]
    · by_cases hy : D.pair x = c i
      · rw [hy, Equiv.swap_apply_left]
        exact Or.inr ⟨_, rfl⟩
      · exact Or.inl (key _ hy)
    · refine Or.inr ⟨p, swap_inr _ ?_⟩
      rintro rfl
      rw [pair_eq_iff, cut_pair_leg D c hl.1] at h
      exact map_inl_ne_inr _ _ h

/-- A vertex that is linked to a leg is still linked to a leg when the graph is cut. -/
theorem exists_linked_cut (D : Diagram V L) (c : Fin n → HalfEdge V L) {l : List (Fin n)}
    (hl : l.Nodup) {a : V ⊕ L} {b : L} (hab : D.Linked a (Sum.inr b)) :
    ∃ m, (D.cut c l).Linked (Sum.map id Sum.inl a) (Sum.inr m) := by
  have hv : ∀ x : HalfEdge V L, vertexOf (Sum.map id Sum.inl x : HalfEdge V (L ⊕ Fin n × Fin 2)) =
      Sum.map id Sum.inl (vertexOf x) := by
    rintro (⟨v, k⟩ | l) <;> rfl
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Sum.inl b, Linked.refl _ _⟩
  | head h _ ih =>
    obtain ⟨x, rfl, rfl⟩ := h
    have hx := (D.cut c l).linked_pair (Sum.map id Sum.inl x)
    rcases cut_pair_old D c hl x with e | ⟨p, e⟩ <;> rw [e, hv] at hx
    · obtain ⟨m, hm⟩ := ih
      rw [hv] at hx
      exact ⟨m, hx.trans hm⟩
    · exact ⟨_, hx⟩

omit [DecidableEq V] [DecidableEq L] in
/-- The family `c` of half-edges **has `d` members in every component of degree `d`** of the graph
`D`, that is in every component with `2 d` vertices, the trivalent and the univalent ones. -/
def IsSpreadByDegree (D : Diagram V L) (c : Fin n → HalfEdge V L) : Prop :=
  ∀ a, 2 * Nat.card {i // D.Linked a (vertexOf (c i))} = Nat.card {b // D.Linked a b}

end Diagram

/-- The diagram `D`, cut at the half-edges `c i`: the two new ends at the cut `i` are legs of the
colour `i`.  A half-edge may occur several times; its edge is then cut so often. -/
def TangleDiagram.cutEdges {S : Type} (D : TangleDiagram S) {n : ℕ}
    (c : Fin n → HalfEdge D.V D.L) : TangleDiagram (S ⊕ Colour n) where
  V := D.V
  L := D.L ⊕ Fin n × Fin 2
  graph := D.graph.cut c (List.finRange n)
  legs := Sum.elim (fun s => (D.legs s).map Sum.inl) fun i => [Sum.inr (i, 0), Sum.inr (i, 1)]
  legs_nodup := by
    rintro (s | i)
    · exact (D.legs_nodup s).map Sum.inl_injective
    · simp
  legs_disjoint := by
    rintro (s | i) (t | j) h a ha hb
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
      obtain ⟨m, hm, e⟩ := List.mem_map.mp hb
      exact D.legs_disjoint s t (fun e => h (congrArg _ e)) hl (Sum.inl_injective e ▸ hm)
    all_goals aesop
  legs_cover := by
    rintro (l | ⟨i, b⟩)
    · obtain ⟨s, hl⟩ := D.legs_cover l
      exact ⟨Sum.inl s, List.mem_map_of_mem hl⟩
    · exact ⟨Sum.inr i, by fin_cases b <;> simp⟩
  linked_leg v := by
    obtain ⟨l, hl⟩ := D.linked_leg v
    exact D.graph.exists_linked_cut c (List.nodup_finRange n) hl

variable (k : Type*) [Field k] [CharZero k]

/-- Gluing diagrams with coloured legs into the open diagram `D` cut at the half-edges `c i`: the
legs of the colour `i` are joined to the two new ends at the cut `i`. -/
def edgeGluing (D : TangleDiagram Unit) {n : ℕ} (c : Fin n → HalfEdge D.V D.L) :
    TangleSpace k (colourKinds n) →ₗ[k] OpenSpace k :=
  gluingPairing k (fun _ => SiteKind.asterisk) (fun _ => Or.inl rfl)
    (of k (fun _ => SiteKind.asterisk) (D.cutEdges c))

/-- The part of degree `N` of the open diagram `D` with `β` put into the edges of the half-edges
`c i`: the sum over the ways of choosing for each cut the degree of a term of `β`, with `N` in all,
the two ways of joining each term to the two ends of its cut being averaged. -/
def substitutedEdges (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (D : TangleDiagram Unit) {n : ℕ} (c : Fin n → HalfEdge D.V D.L) (N : ℕ) : OpenSpace k :=
  ((2 : k) ^ n)⁻¹ • edgeGluing k D c (∑ d ∈ Finset.Nat.antidiagonalTuple n N,
    (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) β)).prod)

/-- The linear map `Ψ` of the completed space `B` of open Jacobi diagrams is **Lescop's map** `Ψ_β`,
for a series `β` of connected open diagrams with two legs: it is continuous, and it puts `d` copies
of `β` into the edges of every connected component of degree `d` of a diagram.  To put a term of `β`
into an edge is to cut the edge and to join the two legs of the term to the two new ends.  So a
strut, which has degree one, becomes `β`, while a component with trivalent vertices has more edges
than copies.  The value is asked for every choice of the edges, also for those that give several
copies to one edge; that all choices lead to one value is a theorem.  The gluing vanishes on the
terms of `β` that have not two legs.  The map is from Lescop's paper About the uniqueness of the
Kontsevich integral (2002).  Under the symmetrization it is the substitution of `β` for the chords
of chord diagrams: `Jacobi.isEdgeInsertion_iff_isPerChordSubstitution`.

See more: standard textbooks
Convention: after Lescop (2002), as many copies as the degree, not one for each edge; legs in `B` are unordered, so both ways of joining a term to a cut are averaged; `β` is meant to be two-legged, and of any other series only the terms with two legs enter; continuity: terms of high degree count as small. -/
def IsEdgeInsertion
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) : Prop :=
  (∀ N, ∃ M, ∀ x ∈ GradedCompletion.degreeGE _ M, Ψ x ∈ GradedCompletion.degreeGE _ N) ∧
  ∀ (D : TangleDiagram Unit) {n : ℕ} (c : Fin n → HalfEdge D.V D.L), D.graph.IsSpreadByDegree c →
    ∀ N, GradedCompletion.component _ N (Ψ (GradedCompletion.ofHomogeneous _ D.degree
      ⟨of k _ D, of_mem_degreePart k _ D⟩)) = substitutedEdges k β D c N

/-- The linear map `ψ` of the completed space `A(S¹)` of Jacobi diagrams on the circle is **Lescop's
automorphism** `ψ(β) = χ ∘ Ψ_β ∘ χ⁻¹`, for a series `β` of connected open diagrams with two legs:
`Ψ_β` puts `β` into the edges of open diagrams, and `χ : B → A(S¹)` is the symmetrization.  It puts
`β` in the place of every chord of a chord diagram (`Jacobi.isLescopAutomorphism_iff`).

See more: standard textbooks
Convention: after Lescop (2002), `Ψ_β` puts in as many copies as the degree, not one for each edge; written as `ψ ∘ χ = χ ∘ Ψ_β`; it is bijective when the strut has a coefficient other than zero in `β`, and of a series without a term of degree one the map is defined but is no automorphism. -/
def IsLescopAutomorphism
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))
    (ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))) : Prop :=
  ∃ Ψ, IsEdgeInsertion k β Ψ ∧
    ∀ x, ψ (completedSymmetrization k x) = completedSymmetrization k (Ψ x)

end Jacobi
