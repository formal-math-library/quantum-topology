/-
The relations of the figure-eight complement after a change of coefficients.
-/
import Canon.Bridge.Proofs.FigureEightSkein.Relations
import Canon.Lemmas.Skein.KnotPairing.CoeffChange
import Canon.Lemmas.Skein.ModuleCoeffChange
import Canon.Lemmas.Skein.SurgeryFilling.RelationTransfer

/-!
# Relations in the skein module of the figure-eight complement under a change of coefficients

A homomorphism of rings out of `ℂ[A, A⁻¹]` carries the relation of the empty skein, the three
generators and their relations with it.

## Main results

* `Skein.exists_figureEight_relations_coeffChange`
-/

open scoped Manifold LaurentPolynomial
open Metric Polynomial

noncomputable section

namespace Skein

open DAHA.RankOne QuantumTorus

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {A : Rˣ} {A' : R'ˣ}
  (hA : f (A : R) = (A' : R'))

/-- The change of coefficients between skein modules of a knot complement. -/
def knotCoeffChange (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    KnotSkeinModule K R A →ₛₗ[f] KnotSkeinModule K R' A' :=
  SkeinModule.coeffChange ((Manifold.sphereOrientation 3).restrictOpens K.complement) f hA

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (h : IsCollarOfEnd Surface.torusOrientation
    ((Manifold.sphereOrientation 3).restrictOpens K.complement) (tubeCollar T))

/-- The change of coefficients commutes with the threaded curves. -/
theorem knotCoeffChange_threaded (v : ℤ × ℤ) (u : KnotSkeinModule K R A) :
    knotCoeffChange f hA K (peripheralAction h R A (threaded A detForm v) u) =
      peripheralAction h R' A' (threaded A' detForm v) (knotCoeffChange f hA K u) :=
  coeffChange_peripheralAction_threaded f hA h v u

/-- The change of coefficients keeps the empty skein. -/
theorem knotCoeffChange_empty :
    knotCoeffChange f hA K (KnotSkeinModule.empty K R A) = KnotSkeinModule.empty K R' A' :=
  SkeinModule.coeffChange_mk _ f hA ∅

/-- The image of the change of coefficients spans. -/
theorem span_range_knotCoeffChange :
    Submodule.span R' (Set.range (knotCoeffChange f hA K)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  induction v using SkeinModule.induction_on with
  | hmk L => exact Submodule.subset_span ⟨SkeinModule.mk _ R A L, SkeinModule.coeffChange_mk _ f hA L⟩
  | hadd u w hu hw => exact add_mem hu hw
  | hsmul a u hu => exact Submodule.smul_mem _ a hu

/-- **The relations over every ring under `ℂ[A, A⁻¹]`.** -/
theorem exists_figureEight_relations_coeffChange
    (hK : K.IsotopicB Knot.figureEight.toSphere) (hT : T.IsZeroFramed) :
    ∃ c : Matrix (Fin 3) (Fin 3) (Polynomial ℂ[T;T⁻¹]), c.det.natDegree ≤ 5 ∧
      ∀ (R' : Type) [CommRing R'] (f : ℂ[T;T⁻¹] →+* R') (A' : R'ˣ)
        (_ : f (((LaurentPolynomial.isUnit_T (R := ℂ) 1).unit : (ℂ[T;T⁻¹])ˣ) : ℂ[T;T⁻¹]) = (A' : R')),
        ∃ S : Fin 3 → KnotSkeinModule K R' A',
          peripheralAction h R' A' (FigureEight.relationElement A')
              (KnotSkeinModule.empty K R' A') = 0 ∧
          (∀ v, ∃ d : Fin 3 → Polynomial R',
            v = ∑ j, aeval (peripheralAction h R' A' (threaded A' detForm (1, 0))) (d j) (S j)) ∧
          ∀ i, peripheralAction h R' A'
              (![1, threaded A' detForm (0, 1), threaded A' detForm (1, 1)] i)
              (KnotSkeinModule.empty K R' A') =
            ∑ j, aeval (peripheralAction h R' A' (threaded A' detForm (1, 0)))
              ((c.map (Polynomial.map f)) i j) (S j) := by
  have hρ : IsKnotPeripheralAction K (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit (peripheralAction h ℂ[T;T⁻¹] (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit) := ⟨T, hT, h, rfl⟩
  obtain ⟨S, c, hspan, hc, -, hdeg⟩ := exists_meridian_relations hK (IsUnit.unit_spec _) hρ
  refine ⟨c, hdeg, fun R' _ f A' hA => ⟨fun j => knotCoeffChange f hA K (S j), ?_⟩⟩
  exact transfer_figureEight_relations (ρ := peripheralAction h ℂ[T;T⁻¹] (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit)
    (ρ' := peripheralAction h R' A') (knotCoeffChange f hA K) hA
    (span_range_knotCoeffChange f hA) (knotCoeffChange_threaded f hA h)
    (knotCoeffChange_empty f hA)
    (peripheralAction_relationElement_empty hK (IsUnit.unit_spec _) hρ) S hspan c hc

end Skein

end
