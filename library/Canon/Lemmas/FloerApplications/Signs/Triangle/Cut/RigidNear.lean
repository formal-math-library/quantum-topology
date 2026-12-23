/-
The sign of the empty border near a rigid section of a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.EvalFraming

/-!
# Near a rigid section

Near a good section at which the derivative of the equation is a bijection it stays one, so the
empty border frames at the good sections there and has one sign.

## Main results

* `FarFloer.Signs.isFraming_noBorder_triangle`: rigid sections are framed by the empty border.
* `FarFloer.Signs.exists_sign_rigid_near`: the sign near one.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections triangleTargets triangleForms
  IsOverTriangle TriangleDeterminantOrientation)
open FloerAnalysis.Orientation (noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hS hp hp' hc

/-- **Bijectivity frames** by the empty border. -/
theorem isFraming_noBorder_triangle {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hf : Punctured.rep ξ ∈ triangleSections d) (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K)
        (triangleSections d) (triangleTargets d) (triangleForms d) ∧
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hb' : Function.Bijective (Orientation.bordered (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)
      (Fin.elim0 : Fin 0 → _) (fun i : Fin 0 => i.elim0) 0) :=
    Continuation.bijective_bordered_of_equations (n := 0) Fin.elim0 (fun i => i.elim0) 0
      ⟨fun a b e => hb.1 (congrArg Prod.fst e), fun z => (hb.2 z.1).imp fun w hw =>
        Prod.ext hw (funext fun i => i.elim0)⟩
  have hF := Orientation.isFredholm_of_bordered hb'
  refine ⟨((triangleRealisation hp hp').isFraming_iff
    (realises_triangleEquation hS hp hp' hc hf hξ hF) hF (noBorder d) (fun j => j.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)).2 ?_, hF⟩
  have he : ∀ (e : Fin 0 → Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ))) (l : Fin 0 → _)
      (M : Matrix (Fin 0) (Fin 0) ℝ), Function.Bijective
        (Orientation.bordered (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) e l M) := fun e l M => by
    rwa [show e = Fin.elim0 from Subsingleton.elim _ _,
      show l = fun i : Fin 0 => i.elim0 from Subsingleton.elim _ _,
      show M = 0 from Subsingleton.elim _ _]
  exact he _ _ _

/-- **One sign near a rigid section.**  At the good sections of at most the same size near it the
empty border frames and has the same sign. -/
theorem exists_sign_rigid_near {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (hK : K ∈ 𝒦)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    {ξ₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hf : Punctured.rep ξ ∈ triangleSections d) {r : ℝ} (hr : r < ρ)
    (hξ : ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    ∃ δ > 0, ∀ η : Punctured.PuncturedSections d isSpaced_zero p,
      Punctured.rep η ∈ triangleSections d → (∀ q, ‖Punctured.rep η q‖ ≤ r) → ‖η - ξ‖ ≤ δ →
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (Punctured.rep η)) K)
          (triangleSections d) (triangleTargets d) (triangleForms d) ∧
        o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
            (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (Punctured.rep η)) (noBorder d) =
          o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
            (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (Punctured.rep ξ)) (noBorder d) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  let L := fderiv ℝ (triangleEquation (p := p) Φ K)
  have hcd := fun η (h : ∀ q, ‖Punctured.rep η q‖ ≤ r) =>
    (contDiffAt_triangleEquation hS hp hp' hc (ξ := η) ⟨r, hr, h⟩).1.continuousAt_fderiv (by simp)
  let e := ContinuousLinearEquiv.ofBijective (L ξ) (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)
  have hopen : ∀ᶠ A : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) in 𝓝 (L ξ), Function.Bijective A := by
    have h := ContinuousLinearEquiv.nhds e
    rw [show (e : _ →L[ℝ] _) = L ξ from ContinuousLinearMap.ext fun _ => rfl] at h
    filter_upwards [h] with A hA
    obtain ⟨g, rfl⟩ := hA
    exact g.bijective
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hcd ξ hξ).eventually hopen)
  refine ⟨δ / 2, half_pos hδ, fun η hη hηr hηδ => ?_⟩
  have hmem : η ∈ ball ξ δ := mem_ball_iff_norm.2 (by linarith)
  have hseg : ∀ τ : ℝ, Punctured.rep ((1 - τ) • ξ + τ • η) =
      fun q => (1 - τ) • Punctured.rep ξ q + τ • Punctured.rep η q := fun τ => by
    funext q; simp
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q, ‖Punctured.rep ((1 - τ) • ξ + τ • η) q‖ ≤ r :=
    fun τ hτ q => by
      rw [hseg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
      nlinarith [hξ q, hηr q, hτ.1, hτ.2]
  have hgood : ∀ τ ∈ Icc (0 : ℝ) 1, Punctured.rep ((1 - τ) • ξ + τ • η) ∈ triangleSections d :=
    fun τ hτ => by
      rw [hseg]
      exact (segment_mem_triangleSections hf hη (fun q _ => hξ q) (fun q _ => hηr q) hτ).1
  have hfr : ∀ τ ∈ Icc (0 : ℝ) 1, _ ∧ (L ((1 - τ) • ξ + τ • η)).IsFredholm := fun τ hτ =>
    isFraming_noBorder_triangle hS hp hp' hc (hgood τ hτ) ⟨r, hr, hbound τ hτ⟩
      (hball _ (convex_ball ξ δ (mem_ball_self hδ) hmem (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel 1 τ)))
  refine ⟨(isFraming_noBorder_triangle hS hp hp' hc hη ⟨r, hr, hηr⟩ (hball η hmem)).1, ?_⟩
  refine sign_triangleRep_segment o hp hp' hK hc hab
    (isContinuousTriangleFamily_zero_section hS hc hu hu₀) hf hη
    ((norm_nonneg _).trans (hξ 0)) hr (fun q _ => hξ q) (fun q _ => hηr q)
    (fun f hf' hfr' => isOverTriangle_of_section hS hp hp' hc hu hu₀ hf' hr hfr')
    (L := fun τ => L ((1 - τ) • ξ + τ • η)) (fun τ hτ => ?_) (fun τ hτ => (hfr τ hτ).2)
    (fun τ hτ => ?_) fun τ hτ => ?_
  · rw [← hseg]
    exact realises_triangleEquation hS hp hp' hc (hgood τ hτ) ⟨r, hr, hbound τ hτ⟩ (hfr τ hτ).2
  · exact ((hcd _ (hbound τ hτ)).comp (f := fun τ : ℝ => (1 - τ) • ξ + τ • η)
      (by fun_prop : Continuous fun τ : ℝ => (1 - τ) • ξ + τ • η).continuousAt).continuousWithinAt
  · rw [← hseg]
    exact (hfr τ hτ).1

end FarFloer.Signs

end
