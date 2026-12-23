/-
The sign in gauges along a family on the triangle changes by the transported sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.NodeTransport
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.SignNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FieldFredholm

/-!
# The transport law at a complex family

Along a continuous family on the triangle with a complex family of structures whose operators form
a Fredholm family the sign in gauges changes by the transported sign of the operators.

## Main results

* `FarFloer.Signs.triangleGaugeSign_transport`: the transport law.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle IsContinuousTriangleFamily
  triangleSections triangleTargets triangleForms triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {r : ℝ → StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The law at a complex family.**  The sign in gauges changes by the transported sign. -/
theorem triangleGaugeSign_transport (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    (hK : IsComplexFamily K) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) x y v)
    (hfam : IsTriangleFredholmFamily (fun τ => triangleOperator (r τ) K) (Icc 0 1)) {k₀ k₁ : ℤ}
    {G₀ G₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f g : StripBorder d} {σ : ℤ}
    (hG₀ : IsTriangleGauge F (r 0) x y v k₀ G₀) (hG₁ : IsTriangleGauge F (r 1) x y v k₁ G₁)
    (hf : f.IsFraming (triangleOperator (r 0) K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleOperator (r 1) K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hσ : TransportSign (fun τ => triangleOperator (r τ) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) f g σ) :
    triangleGaugeSign sgn F (r 1) x y v k₁ G₁ g =
      σ * triangleGaugeSign sgn F (r 0) x y v k₀ G₀ f := by
  have hfred : ∀ τ ∈ Icc (0 : ℝ) 1, (triangleFieldMap d
      (ContactIndependence.frameStructure (r τ) K) (r τ).potential).IsFredholm := fun τ hτ => by
    obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ _ => 0) (Jbc := fun _ _ => 0)
      (Jac := fun _ _ => 0) hF (hr τ hτ) hK
    have hfield : IsTriangleField (ContactIndependence.frameStructure (r τ) K) (r τ).potential :=
      (hG.isGaugedFields (hr τ hτ) hK).isTriangleField.congr
        (fun p hp => by rw [hG.gaugedLead_eq (hr τ hτ) hp, hK.frameStructure_eq hp])
        fun _ _ => rfl
    exact IsTriangleFredholmFamily.isFredholm_triangleFieldMap
      (A := fun τ => ContactIndependence.frameStructure (r τ) K) (B := fun τ => (r τ).potential)
      hfam hτ hfield
  exact triangleGaugeSign_transport_of_eventually hF hsgn hK hr
    (fun τ hτ {_ _} hG {_} hb =>
      eventually_triangleGaugeSign_eq hF hr hc hK hsgn hfred hτ hG hb)
    hG₀ hG₁ hf hg hσ

end FarFloer.Signs
