/-
Signs of framings along segments of sections and between two frames along one triangle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.ContactIndependence.LinearizationFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.Segment
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndSign
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# Signs along segments and between charts

Where one border frames the operators of the representatives along a segment of sections, and
these operators are realised by a continuous path of Fredholm operators, the sign of the border
is constant.  Between two representatives along one triangle the sign of an evaluation is that of
the evaluation read in the other frame.

## Main results

* `FarFloer.Signs.sign_triangleRep_segment`: constancy along segments.
* `FarFloer.Signs.sign_evalBorder_reframe`: the change of chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- **A border framing along a continuous path of realised operators keeps its sign.** -/
theorem sign_eq_of_framing_path {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {r : ℝ → StripRep d X} (hK : K ∈ 𝒦) (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) (x : X) y v)
    {L : ℝ → Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      MeasureTheory.Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1,
      (triangleRealisation hp hp').Realises (triangleOperator (r τ) K) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, (L τ).IsFredholm) (hLc : ContinuousOn L (Icc 0 1))
    {b : StripBorder d}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, b.IsFraming (triangleOperator (r τ) K) (triangleSections d)
      (triangleTargets d) (triangleForms d)) :
    o.sign ψ K (r 1) b = o.sign ψ K (r 0) b := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hσ := Orientation.transportSign_of_framing (triangleRealisation hp hp') hR hL hLc hb
  have h := o.sign_transport ψ (fun _ => K) r b b 1 (fun τ hτ => ⟨hK, hr τ hτ⟩) continuousOn_const
    hc (hb 0 (left_mem_Icc.2 zero_le_one)) (hb 1 (right_mem_Icc.2 zero_le_one)) hσ
  rwa [one_mul] at h

section Segment

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  {f₀ f₁ : ℝ × ℝ → Fin d → ℂ}

/-- **The sign of a border is constant along a segment of sections** where it frames. -/
theorem sign_triangleRep_segment {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : K ∈ 𝒦) (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hbase : IsContinuousTriangleFamily (fun _ => triangleRep Φ K fun _ => 0) (fun _ => K)
      (x : X) y v)
    (hf₀ : f₀ ∈ triangleSections d) (hf₁ : f₁ ∈ triangleSections d) (hr₀ : 0 ≤ r) (hr : r < ρ)
    (h₀ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₀ q‖ ≤ r)
    (h₁ : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f₁ q‖ ≤ r)
    (hover : ∀ f ∈ triangleSections d, (∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ ≤ r) →
      IsOverTriangle (triangleRep Φ K f) K ψ)
    {L : ℝ → Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      MeasureTheory.Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))}
    (hR : ∀ τ ∈ Icc (0 : ℝ) 1, (triangleRealisation hp hp').Realises
      (triangleOperator (triangleRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q) K) (L τ))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, (L τ).IsFredholm) (hLc : ContinuousOn L (Icc 0 1))
    {b : StripBorder d}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, b.IsFraming
      (triangleOperator (triangleRep Φ K fun q => (1 - τ) • f₀ q + τ • f₁ q) K)
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o.sign ψ K (triangleRep Φ K f₁) b = o.sign ψ K (triangleRep Φ K f₀) b := by
  have h := sign_eq_of_framing_path o hp hp' hK
    (fun τ hτ => hover _ (segment_mem_triangleSections hf₀ hf₁ h₀ h₁ hτ).1
      (segment_mem_triangleSections hf₀ hf₁ h₀ h₁ hτ).2)
    (isContinuousTriangleFamily_segment hc hab hbase hf₀ hf₁ hr₀ hr h₀ h₁) hR hL hLc hb
  simpa using h

end Segment

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- An evaluation read in another frame is an evaluation at the same point. -/
theorem evalBorder_transport (r r' : StripRep d X) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    (Continuation.evalBorder p₀ ℓ).transport (r.reframe r' 0) (r'.reframe r 0) =
      Continuation.evalBorder p₀ (ℓ.comp ((r.coframe p₀).comp (r'.frame p₀))) := by
  have e₁ : (fun j : Fin 0 => r.reframe r' 0 (j.elim0 : ℝ × ℝ → Fin d → ℂ)) = Fin.elim0 :=
    funext fun j => j.elim0
  have e₂ : ∀ ξ : ℝ × ℝ → Fin d → ℂ, ℓ (r'.reframe r 0 ξ p₀) =
      ℓ.comp ((r.coframe p₀).comp (r'.frame p₀)) (ξ p₀) := fun ξ => by simp [StripRep.reframe]
  simp only [Continuation.evalBorder, Border.transport, e₁, e₂]
  rfl

/-- **The sign between two frames along one triangle.**  The evaluation read in the other frame
has the sign of the evaluation. -/
theorem sign_evalBorder_reframe {r r' : StripRep d X} (hK : K ∈ 𝒦) (hr : IsOverTriangle r K ψ)
    (hr' : IsOverTriangle r' K ψ)
    (hm : ∀ q ∈ ContactIndependence.triangleStrip, r'.map q = r.map q)
    (hl : IsTriangleLinearization r K) (hl' : IsTriangleLinearization r' K) {p₀ : ℝ × ℝ}
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : (Continuation.evalBorder p₀ ℓ).IsFraming (triangleOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d))
    (hb' : (Continuation.evalBorder p₀ (ℓ.comp ((r.coframe p₀).comp (r'.frame p₀)))).IsFraming
      (triangleOperator r' K) (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o.sign ψ K r' (Continuation.evalBorder p₀ (ℓ.comp ((r.coframe p₀).comp (r'.frame p₀)))) =
      o.sign ψ K r (Continuation.evalBorder p₀ ℓ) := by
  rw [← evalBorder_transport] at hb' ⊢
  exact o.sign_reframe ψ K r r' _ hK hr hr' hm
    (fun ξ hξ q hq => ContactIndependence.triangleOperator_reframe hr hr' hm hl hl' hξ hq) hb hb'

end FarFloer.Signs

end
