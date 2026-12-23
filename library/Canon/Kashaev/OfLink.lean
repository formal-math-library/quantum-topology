/-
Kashaev's invariant of a link in the 3-sphere.
-/
import Canon.Braid.Closure
import Canon.Kashaev.Invariant
import Canon.Knot.Sphere

/-!
# Kashaev's invariant of a link

Kashaev's invariant of a link in the 3-sphere is computed from a braid that presents the link:
it is the number `Kashaev.invariant` of a braid word whose closed braid, a link of `ℝ³`, is the
link up to isotopy in the 3-sphere, and it does not depend on the word.

## Main definition

* `Kashaev.ofLink L N`: Kashaev's invariant `⟨L⟩_N` of an oriented link `L` in the 3-sphere, a
  complex number.
-/

open scoped Manifold

namespace Kashaev

open Classical in
/-- **Kashaev's invariant** `⟨L⟩_N` of an oriented link `L` in the 3-sphere, a complex number for
every integer `N ≥ 2`: the link invariant that Murakami and Murakami get from the enhanced
Yang–Baxter operator `(R_K, μ_K, -s, 1)` of Kashaev's R-matrix, where `s = exp (πi / N)`.  The
link is presented by a braid: a braid word `w` on `m` strands presents `L` when its braid has a
closure `L₀`, a link of `ℝ³`, whose image in the 3-sphere `ℝ³ ∪ {∞}` is isotopic to `L`.  Then
`⟨L⟩_N` is the number `Kashaev.invariant N m w` of the word: it is the complex number `c` such
that every word that presents `L` gives `c`.  Every link is presented by a braid word
(Alexander's theorem), and all braid words that present it give the same number, so there is
exactly one such `c`.

See more: murakami-murakami-colored-jones-volume p.14
Convention: `L` is a smooth oriented link in `S³ ⊂ ℝ⁴`; the value is `0` where there is no unique such `c`, which does not happen; outside the source's range, the value is `1` for `N = 1` and `0` for `N = 0`, and the link with no component has `1` for `N ≥ 1`, as `Kashaev.invariant`. -/
noncomputable def ofLink {k : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (N : ℕ) : ℂ :=
  if h : ∃! c : ℂ, ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool))
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀ → L₀.toSphere.IsotopicB L →
        invariant N m w = c
  then h.choose else 0

end Kashaev
