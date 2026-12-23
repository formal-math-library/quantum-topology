/-
The earlier neighbour of a vertex in the chain of a tree is unique.
-/
import Canon.GukovManolescu.PlumbedKnot
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The order of the components of a plumbing link

The components of the plumbing link of a tree are added one at a time, each as a meridian of an
earlier component joined to it by an edge.  In such an order of the vertices of a tree every vertex
but the first has exactly one earlier neighbour, so the order leaves no choice of the component
round which the meridian runs.

Gukov and Manolescu, *A two-variable series for knot complements*, Section 3.1.

## Main results

* `Checks.Plumbing.existsUnique_earlier_neighbour`: the uniqueness.
* `Checks.Plumbing.exists_order_of_isChainedLink`: the order of a plumbing link.
-/

open scoped Manifold

namespace Checks.Plumbing

/-- If every vertex of a tree but the first has a neighbour that is earlier in an order `σ`, then
it has exactly one. -/
theorem existsUnique_earlier_neighbour {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (σ : Equiv.Perm (Fin n)) (h : ∀ i : Fin n, i.val ≠ 0 → ∃ j < i, G.Adj (σ j) (σ i))
    {i : Fin n} (hi : i.val ≠ 0) : ∃! j, j < i ∧ G.Adj (σ j) (σ i) := by
  classical
  obtain ⟨j, hj⟩ := h i hi
  refine ⟨j, hj, fun j' hj' => by_contra fun hne => ?_⟩
  have h' : ∀ k : Fin n, ∃ l, (k.val ≠ 0 → l < k ∧ G.Adj (σ l) (σ k)) ∧ (k = i → l = j) := by
    intro k
    by_cases hk : k = i
    · exact ⟨j, fun _ => hk ▸ hj, fun _ => rfl⟩
    by_cases hk0 : k.val = 0
    · exact ⟨k, fun h => absurd hk0 h, fun h => absurd h hk⟩
    · obtain ⟨l, hl⟩ := h k hk0
      exact ⟨l, fun _ => hl, fun h => absurd h hk⟩
  choose c hc hci using h'
  -- every vertex gives an edge: the first one the further edge at `i`, the others their own
  let f : Fin n → Sym2 (Fin n) := fun k =>
    if k.val = 0 then s(σ j', σ i) else s(σ (c k), σ k)
  have key : ∀ {a b a' b' : Fin n}, a < b → a' < b' → s(σ a, σ b) = s(σ a', σ b') →
      a = a' ∧ b = b' := by
    intro a b a' b' hab hab' he
    rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨σ.injective h₁, σ.injective h₂⟩
    · obtain rfl := σ.injective h₁
      obtain rfl := σ.injective h₂
      exact absurd hab hab'.asymm
  have hinj : Function.Injective f := by
    intro k l hkl
    simp only [f] at hkl
    split_ifs at hkl with hk hl hl
    · exact Fin.ext (hk.trans hl.symm)
    · obtain ⟨h₁, h₂⟩ := key hj'.1 (hc l hl).1 hkl
      exact absurd (h₁.trans (hci l h₂.symm)) hne
    · obtain ⟨h₁, h₂⟩ := key (hc k hk).1 hj'.1 hkl
      exact absurd (h₁.symm.trans (hci k h₂)) hne
    · exact (key (hc k hk).1 (hc l hl).1 hkl).2
  have hmem : ∀ k, f k ∈ G.edgeFinset := by
    intro k
    rw [SimpleGraph.mem_edgeFinset]
    simp only [f]
    split_ifs with hk
    · exact hj'.2
    · exact (hc k hk).2
  have h1 := Finset.card_le_card_of_injOn f (s := Finset.univ) (fun k _ => hmem k)
    hinj.injOn
  have h2 := hG.card_edgeFinset
  rw [Finset.card_univ] at h1
  omega

/-- The vertices of the tree of a chained link have an order in which every vertex but the first
has exactly one earlier neighbour. -/
theorem exists_order_of_isChainedLink {n : ℕ} {G : SimpleGraph (Fin n)}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Plumbing.IsChainedLink G L) : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i.val ≠ 0 →
      ∃! j, j < i ∧ G.Adj (σ j) (σ i) := by
  obtain ⟨hG, L', σ, -, hσ⟩ := h
  refine ⟨σ, fun i hi => existsUnique_earlier_neighbour hG σ (fun k hk => ?_) hi⟩
  obtain ⟨T, j, hj, -⟩ := (hσ k).2 hk
  exact ⟨Fin.castLE k.isLt.le j, j.isLt, hj⟩

end Checks.Plumbing
