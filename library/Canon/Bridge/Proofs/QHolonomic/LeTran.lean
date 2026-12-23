/-
The data of the Lê–Tran theorem in the two parts of the library.
-/
import Canon.Bridge.Proofs.QHolonomic.Common
import Canon.Other.Proofs.KnotPolynomial.AJProperty

/-!
# The data of the Lê–Tran theorem

For a knot of the sphere isotopic to the link of a knot of space a recurrence polynomial has
degree greater than one in `L` exactly when the diagrams of the knot have such recurrence
polynomials.

## Main results

* `ColoredJones.IsJonesFunction.exists_recurrence_one_lt`
* `ColoredJones.IsJonesFunction.one_lt_natDegree`
-/

noncomputable section

open scoped Manifold LaurentPolynomial
open Metric Polynomial LaurentPolynomial

namespace ColoredJones

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {J : ℤ → ℂ[T;T⁻¹]} {t : ℂ[T;T⁻¹]ˣ}
  {α : ℂ[T;T⁻¹][X][X]}

/-- Every diagram of the knot has a recurrence polynomial in the other part of the library, of degree greater
than one when the given recurrence polynomial has. -/
theorem IsJonesFunction.exists_recurrence_one_lt (hJ : IsJonesFunction K J)
    (ht : (t : ℂ[T;T⁻¹]) = T 1) (hα : QHolonomic.IsRecurrencePolynomial t J α)
    (hK : K.IsotopicB K₀.toSphere) (hdeg : 1 < α.natDegree) (D : Canon.LinkDiagram)
    (hD : D.Represents K₀.toPeriodOne) :
    ∃ β : ℤ[T;T⁻¹][X][X], Canon.IsRecurrencePolynomial Canon.laurentComplexification
      Canon.variableSquare (fun n => Canon.laurentComplexification (D.coloredJones n)) β ∧
      1 < β.natDegree := by
  obtain ⟨P', hP', hann⟩ : ∃ P' : Canon.QuantumTorus ℂ[T;T⁻¹] Canon.variableSquare,
      P' ≠ 0 ∧ Canon.QuantumTorus.act Canon.variableSquare P'
        (fun n => Canon.laurentComplexification (D.coloredJones n)) = 0 := by
    obtain ⟨⟨P, hP, hPJ⟩, -⟩ := hJ.exists_recurrence t ht
    rw [show Canon.variableSquare = t ^ 2 from
      Units.ext (by simp [Canon.variableSquare, ht, T_pow])]
    obtain ⟨P', rfl⟩ := QHolonomic.fromCanonTorus_surjective t P
    refine ⟨P', fun h => hP (by rw [h, map_zero]), ?_⟩
    rw [← hJ.eq_laurentComplexification_coloredJones hK hD,
      ← QHolonomic.torusAction_fromCanonTorus]
    exact hPJ
  obtain ⟨β, hβ⟩ := Canon.exists_isRecurrencePolynomial hP' hann
  exact ⟨β, hβ, hdeg.trans_eq (hJ.exists_reduceAtNegOne_eq ht hα hK hD hβ).1⟩

/-- A recurrence polynomial has degree greater than one when the diagrams of the knot have such
recurrence polynomials in the other part of the library. -/
theorem IsJonesFunction.one_lt_natDegree (hJ : IsJonesFunction K J)
    (ht : (t : ℂ[T;T⁻¹]) = T 1) (hα : QHolonomic.IsRecurrencePolynomial t J α)
    (hK : K.IsotopicB K₀.toSphere)
    (h : ∀ D : Canon.LinkDiagram, D.Represents K₀.toPeriodOne → ∃ β : ℤ[T;T⁻¹][X][X],
      Canon.IsRecurrencePolynomial Canon.laurentComplexification Canon.variableSquare
        (fun n => Canon.laurentComplexification (D.coloredJones n)) β ∧ 1 < β.natDegree) :
    1 < α.natDegree := by
  obtain ⟨m, w, hw⟩ := exists_isClosure_mk K₀
  obtain ⟨β, hβ, hdeg⟩ := h _ hw.closureDiagram_represents
  rwa [(hJ.exists_reduceAtNegOne_eq ht hα hK hw.closureDiagram_represents hβ).1]

end ColoredJones

end
