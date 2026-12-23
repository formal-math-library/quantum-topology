import Canon.Braid.Alexander.Statements
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided

/-!
# Alexander's theorem: proof

Every oriented link in `ℝ³` is a closure of a braid.
-/

open scoped Manifold

namespace Braid

/-- Alexander's theorem: every link in `ℝ³`, with any number `m` of components, is a closure of
some braid `β` on some number `n` of strands.

Route: Alexander's argument. The link is replaced by an inscribed polygonal link in general
position, and the edges that run the wrong way around the vertical axis are removed by triangle
moves across the axis (`PolyLink.exists_braided`); a smooth link near the resulting polygon is
isotopic to the given link and winds around the axis (`Knot.Link.exists_isotopic_braided`). A
link that winds around the axis is reparametrised by its polar angle, its strands form a loop of
configurations of points of a half-plane, and the loop is deformed until it reads a braid word,
of which the link is then a closed braid (`Braid.IsBraided.exists_isClosure`). Departure: the
sources refer to Alexander's paper, whose lemma makes the link wind around an axis; the word is
read off the loop of configurations and not off a diagram of that link, which makes the last step an
explicit isotopy. -/
theorem exists_isClosure_proved {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    ∃ (n : ℕ) (β : BraidGroup n), IsClosure β L := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L₁) hbr
  exact ⟨n, β, hβ.of_isotopic h01.symm⟩

end Braid
