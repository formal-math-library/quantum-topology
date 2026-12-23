/-
A chain of entrances that ends at the boundary, or closes up, is the orbit of its first entrance.
-/
import Canon.Diagram.Sliced

/-!
# Orbits of entrances of a sliced diagram

The orbit of an entrance of a sliced diagram is computed by a recursion with fuel.  A list of
entrances, each the next of the one before, whose last exit lies on the boundary or leads back
to the first entrance, is that orbit, provided the fuel suffices.
-/

namespace Diagram

namespace Sliced

/-- The recursion that computes an orbit, started at the head of a chain of entrances that stops
where the recursion stops, returns the chain, provided the fuel is at least its length. -/
theorem orbitAux_eq_of_isChain (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ) :
    ∀ (rest : List (ℕ × Bool × ℕ)) (g : ℕ × Bool × ℕ) (fuel : ℕ),
      List.IsChain (fun g g' => next w g = g') (g :: rest) →
      (∀ x ∈ (g :: rest).dropLast, isOuter w (exit w x) = false ∧ next w x ≠ g₀) →
      (∀ x ∈ (g :: rest).getLast?, isOuter w (exit w x) = true ∨ next w x = g₀) →
      (g :: rest).length ≤ fuel → orbitAux w g₀ fuel g = g :: rest := by
  intro rest
  induction rest with
  | nil =>
    intro g fuel _ _ hlast hfuel
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hg := hlast g (by simp)
    have hcond : (isOuter w (exit w g) || decide (next w g = g₀)) = true := by
      rcases hg with h | h
      · simp [h]
      · simp [h]
    rw [orbitAux, if_pos hcond]
  | cons g' rest ih =>
    intro g fuel hchain hmid hlast hfuel
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    obtain ⟨hgg', hchain'⟩ := List.isChain_cons_cons.1 hchain
    have hg := hmid g (by simp)
    have hcond : ¬ (isOuter w (exit w g) || decide (next w g = g₀)) = true := by
      simp [hg.1, hg.2]
    rw [orbitAux, if_neg hcond, hgg']
    congr 1
    refine ih g' n hchain' (fun x hx => hmid x ?_) (fun x hx => hlast x ?_) ?_
    · rw [List.dropLast_cons_cons]
      exact List.mem_cons_of_mem _ hx
    · rw [List.getLast?_cons_cons]
      exact hx
    · simp only [List.length_cons] at hfuel ⊢
      omega

/-- A list of entrances, each the next of the one before, whose last exit is on the boundary or
comes back to the first entrance, is the orbit of its first entrance. -/
theorem orbit_eq_of_isChain (w : List (List Elementary)) (g₀ : ℕ × Bool × ℕ)
    (gs : List (ℕ × Bool × ℕ)) (hhead : gs.head? = some g₀)
    (hchain : List.IsChain (fun g g' => next w g = g') gs)
    (hmid : ∀ g ∈ gs.dropLast, isOuter w (exit w g) = false ∧ next w g ≠ g₀)
    (hlast : ∀ g ∈ gs.getLast?, isOuter w (exit w g) = true ∨ next w g = g₀)
    (hfuel : gs.length ≤ numEnds w) : orbit w g₀ = gs := by
  cases gs with
  | nil => simp at hhead
  | cons g rest =>
    obtain rfl : g = g₀ := by simpa using hhead
    exact orbitAux_eq_of_isChain w g rest g (numEnds w) hchain hmid hlast hfuel

end Sliced

end Diagram
