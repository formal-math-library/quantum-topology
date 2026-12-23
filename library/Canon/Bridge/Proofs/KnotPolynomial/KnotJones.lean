/-
The coloured Jones polynomials of a knot in the two parts of the library.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ClosureJones
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.QHolonomic.IntegralRecurrence
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# The coloured Jones polynomials of a knot from a diagram

A knot of the 3-sphere that comes from a knot `K₀` of space has, in this library, the coloured
Jones polynomials of any braid word closing to `K₀` (`ColoredJones.ofLink`,
`ColoredJones.IsJonesFunction`); the other part of the library computes them from any diagram of `K₀`.

## Main results

* `ColoredJones.reducedColoredJones_eq_ofLink`: the reduced polynomial of a diagram is
  `ColoredJones.ofLink`.
* `ColoredJones.IsJonesFunction.apply_eq_coloredJones`: a coloured Jones function is given by the
  diagram.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace ColoredJones

variable {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {D : Canon.LinkDiagram}

variable {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The reduced coloured Jones polynomial of a diagram of a knot is the coloured Jones
polynomial of the knot of the 3-sphere. -/
theorem reducedColoredJones_eq_ofLink (hL : K₀.toSphere.IsotopicB L)
    (hD : D.Represents K₀.toPeriodOne) {n : ℕ} (hn : n ≠ 0) :
    D.reducedColoredJones n = Canon.intLaurentToRatFunc (ofLink L n) := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  rw [ofLink_eq_invert_normalized (k := 0) hw hL n, ← toA_apply,
    ← reducedColoredJones_closureDiagram w hw.closureDiagram_represents.numComponents_eq hn,
    Canon.LinkDiagram.reducedColoredJones, Canon.LinkDiagram.reducedColoredJones,
    coloredJones_eq_invert_unnormalized_of_isClosure hw hD n,
    coloredJones_closureDiagram w hw.closureDiagram_represents.numComponents_eq n]

/-- The coloured Jones polynomial of a diagram of a knot is the quantum integer times the
coloured Jones polynomial of the knot of the 3-sphere. -/
theorem coloredJones_eq_bracketQInt_mul_ofLink (hL : K₀.toSphere.IsotopicB L)
    (hD : D.Represents K₀.toPeriodOne) (n : ℕ) :
    D.coloredJones n = Canon.bracketQInt n * ofLink L n := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have hm : m ≠ 0 := (pos_of_isKnotDiagram w hw.closureDiagram_represents.numComponents_eq).ne'
  rw [coloredJones_eq_invert_unnormalized_of_isClosure hw hD,
    ofLink_eq_invert_normalized (k := 0) hw hL n, unnormalized_of_ne_zero n hm, map_mul,
    invert_qInt, Canon.bracketQInt, QuantumGroup.otherQInt_eq]
  congr 2
  exact Units.ext rfl

variable {R : Type*} [CommRing R]
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A coloured Jones function with coefficients in a ring is given by the coloured Jones
polynomials of every diagram of the knot, read in that ring. -/
theorem IsJonesFunction.apply_eq_coloredJones {J : ℤ → R[T;T⁻¹]} (hJ : IsJonesFunction K J)
    (hK : K.IsotopicB K₀.toSphere) (hD : D.Represents K₀.toPeriodOne) (t : R[T;T⁻¹]ˣ)
    (ht : (t : R[T;T⁻¹]) = T 1) (z : ℤ) :
    J z = eval₂ (Int.castRingHom R[T;T⁻¹]) t (D.coloredJones z) := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  rw [hJ.eq_wordFunction hK hw, coloredJones_eq_wordFunction_of_isClosure hw hD]
  exact QHolonomic.wordFunction_eq_eval₂_intCast t ht m w z

/-- The coloured Jones polynomials of a diagram, read in a ring, form a coloured Jones function
of the knot. -/
theorem isJonesFunction_coloredJones (hK : K.IsotopicB K₀.toSphere)
    (hD : D.Represents K₀.toPeriodOne) (t : R[T;T⁻¹]ˣ) (ht : (t : R[T;T⁻¹]) = T 1) :
    IsJonesFunction K fun z => eval₂ (Int.castRingHom R[T;T⁻¹]) t (D.coloredJones z) := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  have e : (fun z => eval₂ (Int.castRingHom R[T;T⁻¹]) t (D.coloredJones z)) =
      wordFunction R m w := by
    rw [coloredJones_eq_wordFunction_of_isClosure hw hD]
    exact funext fun z => (QHolonomic.wordFunction_eq_eval₂_intCast t ht m w z).symm
  rw [e]
  exact isJonesFunction_wordFunction hK hw

/-- With integral coefficients the coloured Jones function of a knot is the function of the
coloured Jones polynomials of any of its diagrams. -/
theorem IsJonesFunction.eq_coloredJones {J : ℤ → ℤ[T;T⁻¹]} (hJ : IsJonesFunction K J)
    (hK : K.IsotopicB K₀.toSphere) (hD : D.Represents K₀.toPeriodOne) : J = D.coloredJones := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  rw [hJ.eq_wordFunction hK hw, coloredJones_eq_wordFunction_of_isClosure hw hD]

end ColoredJones

end
