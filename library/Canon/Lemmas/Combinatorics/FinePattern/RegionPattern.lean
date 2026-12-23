/-
The pattern that a region adds to an existing one.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Ideal
import Canon.Lemmas.Combinatorics.FinePattern.Region

/-!
# Adding a region to a pattern

A region `R` whose boundary runs through the faces `v y` of a pattern `G`, consecutive ones equal
or adjacent in `Γ ≥ G` (tangent at a cusp), is subdivided once more for the shift of labels and
twice for fineness, then some inner edges are deleted as ideal vertices. In the resulting pattern

* every square is old, crosses a cusp, or is a chosen ideal vertex;
* a trace meets the boundary only at positions of `R` where it met it before, and such a position
  touches one old face, that of its label;
* traces are convex.

## Main definitions and results

* `FinePattern.Region.pattern`, `FinePattern.Region.pattern_square`,
  `FinePattern.Region.pattern_squareFree`.
* `FinePattern.Region.touches_of_mem_trace`.
-/

universe u v w z

namespace FinePattern

namespace Region

attribute [local instance] Region.decEq Region.decEqColour Region.finite

variable {π : Type z} [Group π] {ι : Type} (R : Region.{u, w, z} π ι)

/-- The region at the depth at which it is attached. -/
abbrev fineRegion : Region.{u, w, z} π ι := R.subdivide.subdivide

/-- The new faces. -/
abbrev Face : Type u := FineVertex R.fineRegion.faces

/-- The boundary of the new faces. -/
abbrev faceBoundary : R.fineRegion.Pos × Bool → R.Face :=
  fineBoundary R.fineRegion.isBoundary

/-- The labels along it. -/
def faceLabel {T : Type v} (v : R.Pos → T) (x : R.fineRegion.Pos × Bool) : T :=
  shiftLabel R.next v x.1.1

variable {T : Type v} (G : SimpleGraph T) (v : R.Pos → T) (E : Set (Sym2 R.Face))

/-- The pattern with the region added. -/
def pattern : SimpleGraph (T ⊕ R.Face) :=
  attach G (R.fineRegion.graph.deleteEdges E) R.faceBoundary (doublePerm R.fineRegion.next)
    (R.faceLabel v)

variable {G v E} {Γ : SimpleGraph T}
  (hv : ∀ y, v y = v (R.next y) ∨ Γ.Adj (v y) (v (R.next y)))

include hv in
theorem isLabelling_faceLabel :
    IsLabelling Γ (doublePerm R.fineRegion.next) (R.faceLabel v) := by
  refine IsLabelling.double (σ := doublePerm (doublePerm R.next))
    (l := fun x : (R.Pos × Bool) × Bool => shiftLabel R.next v x.1) ?_ ?_
  · rintro ⟨x, _ | _⟩
    · exact .inl rfl
    · exact shiftLabel_eq_or_adj hv x
  · rintro ⟨x, _ | _⟩ <;> simp

/-- A boundary vertex is not an inner vertex. -/
theorem faceBoundary_ne_inner (x : R.fineRegion.Pos × Bool) (t : Finset R.fineRegion.Vert)
    (a : R.fineRegion.Vert) : (R.faceBoundary x).1 ≠ .inner t a := by
  obtain ⟨x, _ | _⟩ := x <;> simp [faceBoundary, fineBoundary]

include hv in
/-- The squares of the pattern with the region added. -/
theorem pattern_square (hG : G ≤ Γ) (hE : ∀ e ∈ E, IsInnerEdge e) {a c d e : T ⊕ R.Face}
    (h₁ : (R.pattern G v E).Adj a c) (h₂ : (R.pattern G v E).Adj c d)
    (h₃ : (R.pattern G v E).Adj d e) (h₄ : (R.pattern G v E).Adj e a) (had : a ≠ d) (hce : c ≠ e)
    (n₁ : ¬(R.pattern G v E).Adj a d) (n₂ : ¬(R.pattern G v E).Adj c e) :
    (∃ s t r q : T, a = .inl s ∧ c = .inl t ∧ d = .inl r ∧ e = .inl q) ∨
      (∃ s t : T, Γ.Adj s t ∧ ¬G.Adj s t ∧
        ((a = .inl s ∧ d = .inl t) ∨ (c = .inl s ∧ e = .inl t))) ∨
      ∃ p q r r' : R.Face, s(p, q) ∈ E ∧
        ((a = .inr p ∧ d = .inr q ∧ c = .inr r ∧ e = .inr r') ∨
          (c = .inr p ∧ e = .inr q ∧ a = .inr r ∧ d = .inr r')) :=
  attach_deleteEdges_square R.subdivide.isConvexBoundary_subdivide R.faceBoundary_ne_inner hG
    (R.isLabelling_faceLabel hv) hE h₁ h₂ h₃ h₄ had hce n₁ n₂

/-- With no cusp on its boundary and no ideal vertex chosen, a region adds no square. -/
theorem pattern_squareFree (hv' : ∀ y, v y = v (R.next y) ∨ G.Adj (v y) (v (R.next y)))
    (hG : G.SquareFree) : (R.pattern G v ∅).SquareFree := by
  intro a c d e h₁ h₂ h₃ h₄ had hce
  by_contra hn
  rw [not_or] at hn
  rcases R.pattern_square hv' le_rfl (by simp) h₁ h₂ h₃ h₄ had hce hn.1 hn.2 with
    ⟨s, t, r, q, rfl, rfl, rfl, rfl⟩ | ⟨s, t, hst, hn', -⟩ | ⟨p, q, r, r', hpq, -⟩
  · exact (hG h₁ h₂ h₃ h₄ (fun e' => had (congrArg Sum.inl e'))
      (fun e' => hce (congrArg Sum.inl e'))).elim hn.1 hn.2
  · exact hn' hst
  · exact hpq

include hv in
/-- Four pairwise adjacent faces of the pattern lie in the old one. -/
theorem pattern_cliqueFree_four (hG : G ≤ Γ) (hΓ : Γ.CliqueFree 4) :
    (R.pattern G v E).CliqueFree 4 :=
  (attach_cliqueFree_four R.subdivide.isConvexBoundary_subdivide.toIsInducedBoundary
    fineGraph_cliqueFree_four (R.isLabelling_faceLabel hv) hΓ).mono le_rfl |> fun h =>
      h.anti (attach_mono hG (SimpleGraph.deleteEdges_le E))

/-- A position of the boundary whose vertex is in a subdivided trace is an old position where the
trace was before, or a middle on a boundary edge of the trace. -/
theorem eq_of_fineBoundary_mem_trace {i : ι} {x : R.Pos × Bool}
    (hx : fineBoundary R.isBoundary x ∈ R.traceSet i) :
    ∃ p, (x = (p, false) ∧ ∃ e ∈ R.traceEdges i, R.bd p ∈ e) ∨
      (x = (p, true) ∧ ({R.bd p, R.bd (R.next p)} : Finset R.Vert) ∈ R.traceEdges i) := by
  obtain ⟨p, _ | _⟩ := x <;> rcases hx with ⟨a, h, e, he, ha⟩ | ⟨e, he, h⟩ <;>
    simp only [fineBoundary, Node.old.injEq, Node.mid.injEq, reduceCtorEq] at h
  · exact ⟨p, .inl ⟨rfl, e, he, h ▸ ha⟩⟩
  · exact ⟨p, .inr ⟨rfl, h ▸ he⟩⟩

/-- The new faces on traces and on the boundary are at old positions of the region, where the
trace meets the boundary, provided no edge of a trace lies on the boundary. -/
theorem position_of_mem_trace {i : ι}
    (hΔ : ∀ p, ({R.bd p, R.bd (R.next p)} : Finset R.Vert) ∉ R.traceEdges i)
    {x : R.fineRegion.Pos × Bool} (hx : R.faceBoundary x ∈ R.fineRegion.traceSet i) :
    ∃ y, x = (((y, false), false), false) ∧ ∃ e ∈ R.traceEdges i, R.bd y ∈ e := by
  have step : ∀ {R' : Region.{u, w, z} π ι} {p : R'.Pos × Bool},
      (∃ e ∈ edgesWithin R'.graph (R'.traceSet i), fineBoundary R'.isBoundary p ∈ e) →
      fineBoundary R'.isBoundary p ∈ R'.traceSet i := fun ⟨_, ⟨a, ha, c, hc, _, he⟩, hp⟩ => by
    subst he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h <;> rw [h] <;> assumption
  have consec : ∀ {R' : Region.{u, w, z} π ι} {p : R'.Pos × Bool},
      ({fineBoundary R'.isBoundary p, fineBoundary R'.isBoundary (doublePerm R'.next p)} :
        Finset (FineVertex R'.faces)) ∈ edgesWithin R'.graph (R'.traceSet i) →
      fineBoundary R'.isBoundary p ∈ R'.traceSet i ∧
        fineBoundary R'.isBoundary (doublePerm R'.next p) ∈ R'.traceSet i := fun hp =>
    ⟨step ⟨_, hp, by simp⟩, step ⟨_, hp, by simp⟩⟩
  have first : ∀ {p : R.Pos × Bool}, fineBoundary R.isBoundary p ∈ R.traceSet i →
      ∃ y, p = (y, false) ∧ ∃ e ∈ R.traceEdges i, R.bd y ∈ e := fun hp => by
    obtain ⟨y, h | ⟨-, h⟩⟩ := R.eq_of_fineBoundary_mem_trace hp
    · exact ⟨y, h⟩
    · exact absurd h (hΔ y)
  have second : ∀ {p : R.subdivide.Pos × Bool},
      fineBoundary R.subdivide.isBoundary p ∈ R.subdivide.traceSet i →
      ∃ y, p = ((y, false), false) ∧ ∃ e ∈ R.traceEdges i, R.bd y ∈ e := fun hp => by
    obtain ⟨p', ⟨rfl, h⟩ | ⟨-, h⟩⟩ := R.subdivide.eq_of_fineBoundary_mem_trace hp
    · obtain ⟨y, rfl, hy⟩ := first (step h)
      exact ⟨y, rfl, hy⟩
    · obtain ⟨h₁, h₂⟩ := consec h
      obtain ⟨y₁, e₁, -⟩ := first h₁
      obtain ⟨y₂, e₂, -⟩ := first h₂
      rw [e₁] at e₂
      exact Bool.noConfusion (congrArg Prod.snd e₂)
  obtain ⟨p', ⟨rfl, h⟩ | ⟨-, h⟩⟩ := R.fineRegion.eq_of_fineBoundary_mem_trace hx
  · obtain ⟨y, rfl, hy⟩ := second (step h)
    exact ⟨y, rfl, hy⟩
  · obtain ⟨h₁, h₂⟩ := consec h
    obtain ⟨y₁, e₁, -⟩ := second h₁
    obtain ⟨y₂, e₂, -⟩ := second h₂
    rw [e₁] at e₂
    exact Bool.noConfusion (congrArg Prod.snd e₂)

/-- A new face on a trace touches at most the one old face where the trace continues. -/
theorem touches_of_mem_trace {i : ι}
    (hΔ : ∀ p, ({R.bd p, R.bd (R.next p)} : Finset R.Vert) ∉ R.traceEdges i) {p : R.Face} {t : T}
    (hp : p ∈ R.fineRegion.traceSet i)
    (ht : Touches R.faceBoundary (doublePerm R.fineRegion.next) (R.faceLabel v) p t) :
    ∃ y, (∃ e ∈ R.traceEdges i, R.bd y ∈ e) ∧ p = R.faceBoundary (((y, false), false), false) ∧
      t = v y := by
  obtain ⟨x, rfl⟩ := ht.mem_range
  obtain ⟨y, rfl, hy⟩ := R.position_of_mem_trace hΔ hp
  exact ⟨y, hy, rfl,
    (touches_centre (fineBoundary_injective R.fineRegion.isBoundary) y).1 ht⟩

end Region

end FinePattern
