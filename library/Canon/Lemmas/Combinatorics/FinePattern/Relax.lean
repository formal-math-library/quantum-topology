/-
Squares of a refined pattern when some consecutive labels are only tangent.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Attach

/-!
# Squares at ideal vertices

Where a new surface crosses a cusp its boundary passes from one old face to a tangent one, which
is not adjacent to it. If the consecutive labels are adjacent in a larger graph `R ≥ G`, the only
new induced squares have two opposite old faces that are adjacent in `R` but not in `G`, touched
by the two other faces: they are the new ideal vertices.

## Main results

* `SimpleGraph.square_or_diagonal`: squares of a subgraph.
* `FinePattern.attach_square_relaxed`.
-/

universe u v w

/-- An induced square of a subgraph is one of the graph or has a diagonal in the graph. -/
theorem SimpleGraph.square_or_diagonal {V : Type u} {G G' : SimpleGraph V} (hle : G ≤ G')
    {a b c d : V} (h₁ : G.Adj a b) (h₂ : G.Adj b c) (h₃ : G.Adj c d) (h₄ : G.Adj d a) :
    (G'.Adj a b ∧ G'.Adj b c ∧ G'.Adj c d ∧ G'.Adj d a ∧ ¬G'.Adj a c ∧ ¬G'.Adj b d) ∨
      G'.Adj a c ∨ G'.Adj b d := by
  by_cases h : G'.Adj a c ∨ G'.Adj b d
  · exact .inr h
  · rw [not_or] at h
    exact .inl ⟨hle h₁, hle h₂, hle h₃, hle h₄, h.1, h.2⟩

namespace FinePattern

variable {T : Type v} {P : Type u} {X : Type w} {G R : SimpleGraph T} {H H' : SimpleGraph P}
  {b : X → P} {σ : Equiv.Perm X} {l : X → T}

/-- Attaching is monotone in both graphs. -/
theorem attach_mono (hG : G ≤ R) (hH : H ≤ H') :
    attach G H b σ l ≤ attach R H' b σ l := by
  rintro (s | p) (t | q) h
  · exact hG h
  · exact h
  · exact h
  · exact hH h

/-- An induced square of an attached pattern with consecutive labels adjacent in `R ≥ G` lies in
the old pattern or has two opposite old faces adjacent in `R` and not in `G`. -/
theorem attach_square_relaxed (hH : IsConvexBoundary H b σ) (hHs : H.SquareFree) (hGR : G ≤ R)
    (hl : IsLabelling R σ l) {a c d e : T ⊕ P} (h₁ : (attach G H b σ l).Adj a c)
    (h₂ : (attach G H b σ l).Adj c d) (h₃ : (attach G H b σ l).Adj d e)
    (h₄ : (attach G H b σ l).Adj e a) (had : a ≠ d) (hce : c ≠ e)
    (n₁ : ¬(attach G H b σ l).Adj a d) (n₂ : ¬(attach G H b σ l).Adj c e) :
    (∃ s t r q : T, a = .inl s ∧ c = .inl t ∧ d = .inl r ∧ e = .inl q) ∨
      ∃ s t : T, R.Adj s t ∧ ¬G.Adj s t ∧ ((a = .inl s ∧ d = .inl t) ∨ (c = .inl s ∧ e = .inl t)) := by
  rcases SimpleGraph.square_or_diagonal (attach_mono (H := H) hGR le_rfl) h₁ h₂ h₃ h₄ with
    h | h | h
  · exact .inl (attach_square hH hHs hl h.1 h.2.1 h.2.2.1 h.2.2.2.1 had hce h.2.2.2.2.1
      h.2.2.2.2.2)
  · right
    rcases a with s | p <;> rcases d with t | q
    · exact ⟨s, t, h, n₁, .inl ⟨rfl, rfl⟩⟩
    all_goals exact absurd h n₁
  · right
    rcases c with s | p <;> rcases e with t | q
    · exact ⟨s, t, h, n₂, .inr ⟨rfl, rfl⟩⟩
    all_goals exact absurd h n₂

/-- A new face touching two old faces that are not adjacent sits at a crossing of a cusp. -/
theorem touches_tangent (hH : IsInducedBoundary H b σ) {p : P} {s t : T} (hst : R.Adj s t)
    (hn : ¬G.Adj s t) (hs : Touches b σ l p s) (ht : Touches b σ l p t) :
    ∃ x, p = b (σ x) ∧ R.Adj (l x) (l (σ x)) ∧ ¬G.Adj (l x) (l (σ x)) := by
  obtain ⟨x, rfl, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := attach_corner hH hst.ne hs ht
  · exact ⟨x, rfl, hst, hn⟩
  · exact ⟨x, rfl, hst.symm, fun h => hn h.symm⟩

end FinePattern
