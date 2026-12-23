/-
The Euler characteristic of the Kauffman-state homology of a knot.
-/
import Canon.Lemmas.BorderedKnot.Euler.Hat
import Canon.Lemmas.BorderedKnot.Euler.Terminal
import Canon.Lemmas.BorderedKnot.StateSum.Knot
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# The Euler characteristic of the hat homology of a knot

The signed count of the basis of the complex of a marked sliced diagram is the normalised
Alexander polynomial of the knot, so for a differential of square zero it is the Euler
characteristic of the hat homology.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.sum_signedMonomial_eq_alexander`: the count.
* `BorderedKnot.MarkedSlicedDiagram.gradedEulerChar_hatHomology_of_isComplex`: the homology.
-/

open scoped Manifold LaurentPolynomial

namespace BorderedKnot.MarkedSlicedDiagram

open Finset Diagram BorderedKnot.StateSum AddMonoidAlgebra

set_option maxSynthPendingDepth 3

/-- The halving of the exponents of a Laurent polynomial in `T = t ^ (1 / 2)`. -/
noncomputable def halvingHom : ℤ[T;T⁻¹] →+* AddMonoidAlgebra ℤ ℚ :=
  mapDomainRingHom ℤ ((AddMonoidHom.mulRight (1 / 2 : ℚ)).comp (Int.castAddHom ℚ))

/-- The state sum at the square root of the variable is that in `T`, with halved exponents. -/
theorem value_halfUnit (D : MarkedSlicedDiagram) :
    value halfUnit D.word D.dir ∅ D.upperChoice =
      halvingHom (value Knot.CrowellMurasugi.tUnit D.word D.dir ∅ D.upperChoice) := by
  have hT : halvingHom ((Knot.CrowellMurasugi.tUnit : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) =
      ((halfUnit⁻¹⁻¹ : (AddMonoidAlgebra ℤ ℚ)ˣ) : AddMonoidAlgebra ℤ ℚ) := by
    change mapDomain _ (single (1 : ℤ) (1 : ℤ)) = _
    rw [mapDomain_single, inv_inv]
    simp [halfUnit]
  rw [StateSum.map_value halvingHom _ hT]
  refine ((StateSum.map_value (RingHom.id (AddMonoidAlgebra ℤ ℚ)) (halfUnit⁻¹) (u' := halfUnit)
    (c := fun i => !D.upperChoice i) rfl).trans ?_).symm
  simp

/-- **The signed count of the basis is the normalised Alexander polynomial.** -/
theorem sum_signedMonomial_eq_alexander
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {D : MarkedSlicedDiagram} (hD : D.IsDiagramOf K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    (∑ g : D.complex.Gen, single (D.complex.alexander g) ((D.complex.maslov g).negOnePow : ℤ)) =
      AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ := by
  obtain ⟨o, ho, hK⟩ := hD
  refine (D.sum_signedMonomial_eq_value).trans ?_
  have hv := D.isRowDiagram.value_eq_symmetrizedAlexander_of_knot hK.numComponents_eq o
    fun d => ho d.1 d.2
  rw [value_halfUnit]
  refine (congrArg halvingHom (hv.trans
    (LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere hK hΔ))).trans ?_
  change mapDomain _ (mapDomain (fun j : ℤ => 2 * j) Δ) = _
  clear hΔ
  induction Δ using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [mapDomain_add, hf, hg]
  | single z r =>
    rw [mapDomain_single, mapDomain_single, mapDomain_single]
    congr 1
    change (((2 * z : ℤ) : ℚ) * (1 / 2)) = _
    push_cast
    ring

/-- **The Euler characteristic of the hat homology**, for a differential of square zero. -/
theorem gradedEulerChar_hatHomology_of_isComplex
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : MarkedSlicedDiagram) (hD : D.IsDiagramOf K) (hC : D.complex.extendScalars.IsComplex) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        Module.gradedEulerChar (ZMod 2)
            (fun (d : ℤ) (s : ℚ) => D.complex.extendScalars.hatHomology d s) =
          AddMonoidAlgebra.mapDomain (fun z : ℤ => (z : ℚ)) Δ :=
  ⟨Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K, fun _ hΔ =>
    hC.gradedEulerChar_hatHomology.trans (sum_signedMonomial_eq_alexander hD hΔ)⟩

end BorderedKnot.MarkedSlicedDiagram
