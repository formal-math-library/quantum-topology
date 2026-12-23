/-
Subdivisions of coherently oriented surfaces.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Orientation
import Canon.Lemmas.Combinatorics.FinePattern.Boundary

/-!
# Coherent orientations pass to subdivisions

If two positive triangles never share an edge in the same direction, the small triangles do not
either, and if every boundary edge is followed by a positive triangle, so is every half of one.

## Main results

* `FinePattern.finePositive_coherent`, `FinePattern.exists_finePositive_next`.
-/

universe u w

namespace FinePattern

variable {V : Type u} {X : Type w} [DecidableEq V] {K : Set (Finset V)} {P : V → V → V → Prop}

private theorem pair_eq' {a b a' b' : V} (h : ({a, b} : Finset V) = {a', b'}) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have h' : s(a, b) = s(a', b') := Sym2.ext fun x => by simpa using congrArg (x ∈ ·) h
  simpa using h'

private theorem triple_mem' {a b c a' b' c' : V} (h : ({a, b, c} : Finset V) = {a', b', c'}) :
    (a = a' ∨ a = b' ∨ a = c') ∧ (b = a' ∨ b = b' ∨ b = c') ∧ (c = a' ∨ c = b' ∨ c = c') :=
  ⟨by simpa using h.subset (by simp : a ∈ _), by simpa using h.subset (by simp : b ∈ _),
    by simpa using h.subset (by simp : c ∈ _)⟩

private theorem cyclic {a b c a' b' c' : V} (hP : IsOrientation K P) (h : P a b c)
    (h' : P a' b' c') (e : ({a, b, c} : Finset V) = {a', b', c'}) :
    (a' = a ∧ b' = b ∧ c' = c) ∨ (a' = b ∧ b' = c ∧ c' = a) ∨ (a' = c ∧ b' = a ∧ c' = b) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := hP.mem h'
  obtain ⟨k₁, k₂, k₃, -⟩ := hP.mem h
  obtain ⟨e₁, e₂, e₃⟩ := triple_mem' e.symm
  have := hP.not_swap h
  have := hP.not_swap (hP.rotate h)
  have := hP.not_swap (hP.rotate (hP.rotate h))
  grind

/-- **Coherence passes to the subdivision.** -/
theorem finePositive_coherent (hP : IsOrientation K P)
    (hco : ∀ a b c d, P a b c → P a b d → c = d) {x y z w : FineVertex K}
    (h : finePositive P x y z) (h' : finePositive P x y w) : z = w := by
  apply Subtype.ext
  rcases h with ⟨a, b, c, hp, h⟩ | ⟨a, b, c, hp, h⟩ | ⟨a, b, c, hp, h⟩ <;>
    obtain ⟨hab, hac, hbc, -⟩ := hP.mem hp <;>
    have r₁ := hP.rotate hp <;> have r₂ := hP.rotate r₁ <;>
    rcases h' with ⟨a', b', c', hp', h'⟩ | ⟨a', b', c', hp', h'⟩ | ⟨a', b', c', hp', h'⟩ <;>
    obtain ⟨hab', hac', hbc', -⟩ := hP.mem hp' <;>
    have r₁' := hP.rotate hp' <;> have r₂' := hP.rotate r₁' <;>
    rcases h with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    simp only [e₁, e₂, e₃, Node.old.injEq, Node.mid.injEq, Node.inner.injEq, reduceCtorEq,
      false_and, and_false, or_false, false_or] at h' ⊢ <;>
    grind [pair_eq', cyclic, hco _ _ _ _]

/-- **Every half of a boundary edge is followed by a positive small triangle.** -/
theorem exists_finePositive_next {b : X → V} {σ : Equiv.Perm X} (hb : IsBoundary K b σ)
    (hP : IsOrientation K P) (hnext : ∀ y, ∃ c, P (b y) (b (σ y)) c) (x : X × Bool) :
    ∃ c, finePositive P (fineBoundary hb x) (fineBoundary hb (doublePerm σ x)) c := by
  obtain ⟨y, s⟩ := x
  obtain ⟨c, hc⟩ := hnext y
  obtain ⟨hab, hac, hbc, hK⟩ := hP.mem hc
  have h3 : ({b y, b (σ y), c} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, hab, hac, hbc, rfl⟩
  cases s
  · exact ⟨⟨.inner {b y, b (σ y), c} (b y), hK, h3, by simp⟩, .inl ⟨_, _, _, hc, .inl ⟨rfl, rfl, rfl⟩⟩⟩
  · refine ⟨⟨.inner {b y, b (σ y), c} (b (σ y)), hK, h3, by simp⟩,
      .inr (.inl ⟨_, _, _, hP.rotate hc, .inr (.inl ⟨rfl, ?_, ?_⟩)⟩)⟩
    · show Node.inner ({b y, b (σ y), c} : Finset V) (b (σ y)) = _
      congr 1
      ext i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · exact congrArg Node.mid (Finset.pair_comm _ _)

end FinePattern
