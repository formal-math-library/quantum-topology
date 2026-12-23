/-
Orientations of the determinant lines over triangles for all tamed families.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.FamilyCoefficients
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ReframeFamily
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledZero
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FamilyTransport
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families

/-!
# Orientations of triangles for tamed families

The transported signs orient the determinant lines over all classes of triangles for all tamed
families: the scaled operators of continuous families are Fredholm, continuously, and at a complex
family the signs in gauges are transported.

## Main results

* `FarFloer.Signs.exists_triangleDeterminantOrientation`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FarFloer.ContactIndependence (TriangleDeterminantOrientation IsOverTriangle
  IsContinuousTriangleFamily triangleOperator triangleSections triangleTargets triangleForms
  triangleStrip)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {F : FramedTriple (d := d) Tα Tβ Tγ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The transported signs orient the triangles** of all tamed families. -/
theorem exists_triangleDeterminantOrientation (hF : F.ExtendsLocally)
    (hsgn : IsTriangleModelSigns sgn) :
    ∃ o : TriangleDeterminantOrientation Tα Tβ Tγ {K | IsTamedTriangleFamily Tα Tβ Tγ K},
      ∀ ⦃x : ↥(Tα ∩ Tβ)⦄ ⦃y : ↥(Tβ ∩ Tγ)⦄ ⦃v : ↥(Tα ∩ Tγ)⦄
        (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) K r b,
        o.sign ψ K r b = triangleOrientationSign sgn F (x : X) y v K r b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hline : ∀ {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
      {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}, IsTamedTriangleFamily Tα Tβ Tγ K →
      IsOverTriangle r K ψ → IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
    fun {x y v ψ r K} hK hr =>
      (isTriangleFredholmFamily_scaled (r := fun _ => r) (K := fun _ => K) (fun _ _ => ⟨hK, hr⟩)
        (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn
          fun a ha => ha.2)
        (hK.isContinuousTriangleFamily_const hr) hF).comp (γ := fun t => ((0 : ℝ), t))
        (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨m0, ht⟩
  -- transport at the family `i` for every continuous family of tamed pairs
  have hbase : ∀ {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {r : ℝ → StripRep d X}
      {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X},
      (∀ τ ∈ Icc (0 : ℝ) 1, IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧
        IsOverTriangle (r τ) (K τ) ψ) →
      (∀ x₀ : X, ContinuousOn (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
        (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))) →
      IsContinuousTriangleFamily r K x y v →
      ∀ k₀ k₁ G₀ G₁ (f g : StripBorder d) σ,
        IsTriangleGauge F (scaledTriangleRep (r 0) (K 0) 0) x y v k₀ G₀ →
        IsTriangleGauge F (scaledTriangleRep (r 1) (K 1) 0) x y v k₁ G₁ →
        f.IsFraming (triangleScalingOperator (r 0) (K 0) 0) (triangleSections d)
          (triangleTargets d) (triangleForms d) →
        g.IsFraming (triangleScalingOperator (r 1) (K 1) 0) (triangleSections d)
          (triangleTargets d) (triangleForms d) →
        TransportSign (fun τ => triangleScalingOperator (r τ) (K τ) 0) (triangleSections d)
            (triangleTargets d) (triangleForms d) f g σ →
          triangleGaugeSign sgn F (scaledTriangleRep (r 1) (K 1) 0) x y v k₁ G₁ g =
            σ * triangleGaugeSign sgn F (scaledTriangleRep (r 0) (K 0) 0) x y v k₀ G₀ f := by
    intro x y v ψ r K hr hKc hc k₀ k₁ G₀ G₁ f g σ hG₀ hG₁ hf hg hσ
    have hI : ∀ τ, scaledFamily 0 (K τ) = scaledFamily 0 (K 0) := fun τ => scaledFamily_zero_eq _ _
    have hop : ∀ τ, triangleScalingOperator (r τ) (K τ) 0 =
        triangleOperator (scaledTriangleRep (r τ) (K τ) 0) (scaledFamily 0 (K 0)) := fun τ => by
      rw [← hI τ]
    simp only [hop] at hf hg hσ
    have hov : ∀ τ ∈ Icc (0 : ℝ) 1,
        IsOverTriangle (scaledTriangleRep (r τ) (K τ) 0) (scaledFamily 0 (K 0)) ψ := fun τ hτ =>
      hI τ ▸ (hr τ hτ).1.isOverTriangle_scaled (hr τ hτ).2 m0
    have hbot := (isTriangleFredholmFamily_scaled hr hKc hc hF).comp (γ := fun τ => (τ, (0 : ℝ)))
      (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, m0⟩
    simp only [hop] at hbot
    exact triangleGaugeSign_transport hF hsgn (isComplexFamily_scaledFamily_zero _) hov
      (isContinuousTriangleFamily_scaled_zero hr hKc hc) hbot hG₀ hG₁ hf hg hσ
  refine ⟨{
    sign := fun x y v _ K r b => triangleOrientationSign sgn F (x : X) y v K r b
    eq_one_or := fun x y v ψ K r b ⟨hK, hr, hb⟩ =>
      triangleOrientationSign_eq_one_or (hK.isOverTriangle_scaled hr m0) (hline hK hr) hsgn hF
        (hK.triangleOperator_scaled_one hr) hb
    eq_mul := fun x y v ψ K r b K' r' b' σ h => ?_ }, fun _ _ _ _ _ _ _ => rfl⟩
  induction h with
  | compare K r b b' σ hb hb' hσ =>
    obtain ⟨hK, hr, hb⟩ := hb
    rw [← hσ]
    exact (triangleOrientationSign_mul_relSign (hK.isOverTriangle_scaled hr m0) (hline hK hr) hsgn
      hF (hK.triangleOperator_scaled_one hr) hb hb'.2.2).trans (mul_comm _ _)
  | deform K r b b' σ hr hKc hc hb hb' hσ =>
    have hKc' := continuousOn_coefficients_family hKc fun τ hτ => (hr τ hτ).1
    exact triangleOrientationSign_transport hF hsgn
      (fun τ hτ => (hr τ hτ).1.isOverTriangle_scaled (hr τ hτ).2 m0)
      (fun τ hτ => (hr τ hτ).1.triangleOperator_scaled_one (hr τ hτ).2)
      (isTriangleFredholmFamily_scaled hr hKc' hc hF) (hbase hr hKc' hc) hb.2.2 hb'.2.2 hσ
  | reframe K r r' b hb hb' hm hop =>
    obtain ⟨hK, hr, hb⟩ := hb
    have hr' := hb'.2.1
    have hov := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
      And.intro (IsTamedTriangleFamily.scalingPath hK hτ)
        (isOverTriangle_movedTriangleRep_path hK hr hr' hm hop hτ)
    have hc := isContinuousTriangleFamily_movedTriangleRep hK hr hr' hm hop
    exact (triangleOrientationSign_reframe_of_family hK hr hr' hm hop hF hsgn (hline hK hr')
      (isTriangleFredholmFamily_scaled hov hK.continuousOn_coefficients_scalingPath hc hF)
      (hbase hov hK.continuousOn_coefficients_scalingPath hc) hb).trans (one_mul _).symm
  | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ h h' =>
    rw [h', h, Units.val_mul, mul_left_comm, mul_assoc]

end FarFloer.Signs

end
