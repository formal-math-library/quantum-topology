/-
Invariant colourings of fine subdivisions.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Symmetry

/-!
# Colourings of fine subdivisions

A colouring of a complex that is injective on each simplex and constant on the orbits of a group
gives one of the fine subdivision, in a set of colours that is finite if the first one is.

## Main results

* `FinePattern.fineColour`, `FinePattern.fineColour_ne`, `FinePattern.fineColour_invariant`.
-/

universe u v z

namespace FinePattern

variable {V : Type u} {C : Type v} [DecidableEq C] {K : Set (Finset V)} (κ : V → C)

/-- The colour of a fine vertex. -/
def fineColour (x : FineVertex K) : Node C :=
  x.1.map κ

/-- Adjacent fine vertices have different colours. -/
theorem fineColour_ne (hκ : ∀ s ∈ K, Set.InjOn κ (s : Set V)) {x y : FineVertex K}
    (h : (fineGraph K).Adj x y) : fineColour κ x ≠ fineColour κ y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  replace h : x.Adjacent y := h
  cases x <;> cases y <;>
    simp only [Node.Adjacent, fineColour, Node.map, ne_eq, Node.inner.injEq,
      reduceCtorEq, not_false_eq_true, Node.IsValid] at h hx hy ⊢
  obtain ⟨rfl, hne⟩ := h
  exact fun e => hne (hκ _ hx.1 hx.2.2 hy.2.2 e.2)

/-- An invariant colouring gives an invariant one. -/
theorem fineColour_invariant [DecidableEq V] {π : Type z} [Group π] (φ : π →* Equiv.Perm V)
    (hφ : ∀ g : π, ∀ s ∈ K, s.image (φ g) ∈ K) (hinv : ∀ g a, κ (φ g a) = κ a) (g : π)
    (x : FineVertex K) : fineColour κ (fineHom φ hφ g x) = fineColour κ x := by
  show (x.1.map (φ g)).map κ = x.1.map κ
  cases x.1 <;> simp [Node.map, Finset.image_image, Function.comp_def, hinv]

instance [Finite C] : Finite (Node C) := by
  cases nonempty_fintype C
  classical
  refine Finite.of_injective (β := C ⊕ Finset C ⊕ (Finset C × C))
    (fun x => match x with
      | .old a => .inl a
      | .mid e => .inr (.inl e)
      | .inner t a => .inr (.inr (t, a))) ?_
  intro x y h
  cases x <;> cases y <;> simp_all

end FinePattern
