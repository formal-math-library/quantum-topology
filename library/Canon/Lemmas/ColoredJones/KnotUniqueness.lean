import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.PLMarkov.Assembly

/-!
# The coloured Jones function of a knot is the function of any braid word closing to it

By Markov's theorem two braids with isotopic closures are Markov equivalent, and the unnormalised
coloured Jones polynomials are invariant under the Markov moves. Hence the coloured Jones
function of a knot can be computed from any braid word whose closure is the knot.

## Main results

* `ColoredJones.isJonesFunction_wordFunction`: the function of a braid word is a coloured Jones
  function of every knot isotopic to a closure of the braid of the word.
* `ColoredJones.IsJonesFunction.eq_wordFunction`: the coloured Jones function of a knot
  isotopic to the closure of the braid of a word is the function of that word.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

variable {R : Type*} [CommRing R]

/-- The function of a braid word `w` is a coloured Jones function of every knot of the 3-sphere
that is isotopic to the image of a closure of the braid of `w`. -/
theorem isJonesFunction_wordFunction
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀) :
    IsJonesFunction K (wordFunction R m w) := by
  obtain ⟨w₂, L₂, heq, hL₂, hiso⟩ := hw
  refine ⟨L₂, m, w₂, hK.trans (Knot.Link.IsotopicB.toSphere (Knot.Link.IsotopicB.symm hiso)),
    hL₂, ?_⟩
  funext n
  rw [wordFunction, wordFunction, unnormalized_congr n.natAbs m heq]

/-- The coloured Jones function of a knot of the 3-sphere that is isotopic to the image of a
closure of the braid of the word `w` is the function of `w`. -/
theorem IsJonesFunction.eq_wordFunction
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {J : ℤ → R[T;T⁻¹]}
    (hJ : IsJonesFunction K J)
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsotopicB K₀.toSphere)
    {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀) :
    J = wordFunction R m w := by
  obtain ⟨K₁, m₁, w₁, hK₁, hw₁, rfl⟩ := hJ
  have hm₁ : 1 ≤ m₁ := by
    obtain ⟨f, -⟩ := hw₁
    exact (f 0).pos
  have hm : 1 ≤ m := by
    obtain ⟨w₂, L₂, -, ⟨f, -⟩, -⟩ := hw
    exact (f 0).pos
  have h := Braid.markovEquiv_of_equivalent_closures hm₁ hm
    (Braid.ClosedBraid.isClosure_of_isClosedBraid hw₁) hw
    (Knot.Link.isotopic_of_isotopic_toSphere_both hK₁ hK).equivalent
  funext n
  rw [wordFunction, wordFunction, unnormalized_eq_of_markovEquiv n.natAbs w₁ w h]

end ColoredJones
