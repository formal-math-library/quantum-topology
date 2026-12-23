/-
The Habegger–Lin Markov-type theorem: statement.
-/
import Canon.Knot.DiscStringLink.Markov
import Canon.Knot.LinkHomotopy

/-!
# The Markov-type theorem for link homotopy

* `DiscStringLink.habeggerLin_markov`: closures are link-homotopic exactly when conjugations and
  partial conjugations relate the string links.
-/

open unitInterval

namespace DiscStringLink

/-- **Habegger–Lin Markov-type theorem for link homotopy.**  Let `p` be `n + 1` points of the open
disc and `α i` an escape arc of each.  Then `H(n + 1)` is a group, for each `i` every class
factors uniquely as `k * s_i (δ_i x)` with `k` in the kernel of `δ_i`, and the closures of two
string links are link-homotopic, as ordered oriented links in the 3-sphere, if and only if finitely
many moves, conjugations and partial conjugations, lead from the class of one to that of the
other.

Catalogue: qt-thm-w-habeggerlin-markov-type-theorem-for-link-homotop
Convention: straight strings are adjoined to representatives that avoid an arc from the point to the circle, without which the maps are not well defined; a product puts its first factor below, the moves being the same for either order.
First proved or stated (we believe): Habegger, Lin (1990), The classification of links up to link-homotopy. -/
theorem habeggerLin_markov {n : ℕ} (p : Fin (n + 1) ↪ openDisc) (α : Fin (n + 1) → C(I, ℂ))
    (hα : ∀ i, IsEscapeArc p i (α i)) :
    (∀ x : HomotopyClass p, IsUnit x) ∧
    (∀ (i : Fin (n + 1)) (x : HomotopyClass p), ∃! k : HomotopyClass p,
      HomotopyClass.sublinkHom i.succAboveEmb k = 1 ∧ ∃ u, x = k * u ∧
        HomotopyClass.IsStraightInsertion i (α i)
          (HomotopyClass.sublinkHom i.succAboveEmb x) u) ∧
    ∀ γ γ' : DiscStringLink p, Knot.LinkHomotopic γ.closure γ'.closure ↔
      Relation.ReflTransGen (HomotopyClass.IsMove α) (.mk γ) (.mk γ') :=
  sorry

end DiscStringLink
