/-
The time as a coordinate at the rigid triangles of a path of structures.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.PositivePairs

/-!
# The time at rigid triangles

Where a triangle of a path of structures is rigid at its time, the time times the sign of the
triangle is near the pair a coordinate that orients the space of pairs.

## Main results

* `FarFloer.Signs.exists_positivePairCoordinate_time`: the coordinate.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections triangleTargets
  triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {A : Type*} [TopologicalSpace A]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {τ : A → ℝ} {ev : A → C(closedBall (0 : ℂ) 1, X)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {ξ : Punctured.PuncturedSections d isSpaced_zero p}

/-- **The time at a rigid triangle**, times its sign, is a coordinate of sign one. -/
theorem exists_positivePairCoordinate_time (hH : IsTrianglePath Tα Tβ Tγ (x : X) y v 𝒦 H)
    (hA : IsTrianglePathSpace p H ψ τ ev) (hp : 2 < p) (hp' : p ≠ ⊤) (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u))
    (hu : ev u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (H (τ u)) ψ)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ (H (τ u))) ξ)) :
    ∃ U, u ∈ U ∧ (U, fun a => (o.triangleSign (H (τ u)) ψ (ev u) : ℝ) * τ a) ∈
      positivePairCoordinates o.toTriangleDeterminantOrientation p H ψ τ ev := by
  obtain ⟨hW, hψ⟩ := hA.class_eq u
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  obtain ⟨_, _, _, hS⟩ := hH.setting (τ u)
  have ho : ContactIndependence.IsOverTriangle (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
      (H (τ u)) ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hW hξ hgood.1 hr (fun q _ => hle q)
  have hp₀ : ((0 : ℝ), (1 : ℝ)) ∈ ContactIndependence.triangleStrip :=
    ⟨⟨by simp, mem_univ _⟩, by simp⟩
  have hb' : IsCompletion Φ H (τ u, ξ) (0, 1) 0 1 := by
    rw [isCompletion_iff hH hp hp' hc hsm, bijective_bordered_one_iff]
    refine ⟨fun a b h => ?_, fun z => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h3 : a.1 = b.1 := by simpa using h2
      rw [h3] at h1
      exact Prod.ext h3 (hb.1 (add_right_cancel h1))
    · obtain ⟨w, hw⟩ := hb.2 (z.1 - z.2 • fderiv ℝ (pathEquation (p := p) Φ H) (τ u, ξ) (1, 0))
      exact ⟨(z.2, w), Prod.ext (by simp [hw]) (by simp)⟩
  have hfr := (isFraming_timeBorder hH hp hp' hc hgood.1 hsm hp₀ hb').2.2
  have hem := isFraming_of_bijOn (bijOn_triangleRep_of_bijective hS hp hp' hc hgood.1 hsm hb)
  have hs : o.sign ψ (H (τ u)) (triangleRep Φ (H (τ u)) (Punctured.rep ξ))
      (timeBorder Φ H (Punctured.rep ξ) (τ u) (0, 1) 0 1) = o.triangleSign (H (τ u)) ψ (ev u) := by
    rw [triangleSign_eq_sign o hp hp' hc hξ hS (hH.mem _) hu hgood hb]
    refine (o.sign_mul_relSign ψ _ _ _ _ (hH.mem _) ho hem hfr).trans ?_
    exact (congrArg _ (relSign_empty_columnBorder (U0 := triangleSectionSubmodule d)
      (T0 := triangleTargetSubmodule d) (isLinearMap_triangleOperator _ _) hem hfr)).trans
        (mul_one _)
  have h := exists_positivePairCoordinate_of_completion hH hA hp hp'
    (o := o.toTriangleDeterminantOrientation) u hc hξ hp₀ hb'
  rw [show o.toTriangleDeterminantOrientation.sign ψ _ _ _ = _ from hs] at h
  simpa [pathCoordinate, triangleCoordinate] using h

end FarFloer.Signs
