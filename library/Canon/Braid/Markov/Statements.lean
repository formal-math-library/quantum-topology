import Canon.Braid.Closure
import Canon.Braid.Stabilisation

/-!
# Markov's theorem: statement

The closures of two braids are equivalent oriented links exactly when the braids are related by
Markov moves.
-/

open scoped Manifold

namespace Braid

/-- Markov's theorem: let `β` be a braid on `n ≥ 1` strands and `β'` a braid on `m ≥ 1` strands,
let the link `L` in `ℝ³` be a closure of `β` and let the link `L'` be a closure of `β'`. Then `L`
and `L'` are equivalent as oriented links (they have the same number of components and are
isotopic after a renumbering of the components) if and only if `β'` is obtained from `β` by
finitely many Markov moves: conjugations, stabilisations and destabilisations.

Catalogue: qt-thm-markov-theorem-braid-closures-and-links

Convention: the closures are compared as oriented links, all strands of a closed braid running the same way around the axis; the statement is about every closure of each braid, so it does not depend on the choices made in forming a closure.
First proved or stated (we believe): Markov (1936), Über die freie Äquivalenz der geschlossenen Zöpfe; Weinberg (1939), Sur l'équivalence libre des tresses fermées [two-move form announced]; Birman (1974), Braids, Links, and Mapping Class Groups [full proof]. -/
theorem equivalent_closures_iff_markovEquiv {n m k k' : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (β : BraidGroup n) (β' : BraidGroup m)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k')
    (hL : IsClosure β L) (hL' : IsClosure β' L') :
    (∃ h : k = k', (h ▸ L).Equivalent L') ↔ MarkovEquiv ⟨n, β⟩ ⟨m, β'⟩ := sorry

end Braid
