/-
A rigid triangle of a setting has a sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.RigidSign

/-!
# The sign of a rigid triangle of a setting

Where the linearised equation at a good zero in a chart family is a bijection, the representative
of the zero carries the good unknowns bijectively to the good right-hand sides.  So the triangle
of the zero has a sign.

## Main results

* `FarFloer.Signs.exists_hasTriangleSign_of_bijective`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p}

/-- **A rigid triangle has a sign.**  The triangle of a good zero at which the linearised
equation is a bijection has a sign, `1` or `-1`, and is counted with it. -/
theorem exists_hasTriangleSign_of_bijective
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hK : K ∈ 𝒦)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u)
    (hgood : Punctured.rep ξ ∈ triangleSections d ∧ triangleEquation (p := p) Φ K ξ = 0)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ o.HasTriangleSign K ψ u ε ∧ o.triangleSign K ψ u = ε := by
  obtain ⟨hW, hψ, -⟩ := id hu
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  refine exists_hasTriangleSign o hK hu
    (hψ ▸ isOverTriangle_of_section hS hp hp' hc hW hξ hgood.1 hr fun q _ => hle q) (fun q hq => ?_)
    (isTriangleLinearization_of_zero hc hS hp hp' hgood.1 hsm hgood.2)
    (bijOn_triangleRep_of_bijective hS hp hp' hc hgood.1 hsm hb)
  have h := hξ.2 q hq
  rw [Orientation.stripPoint_eq_stripMap]
  exact h.symm

end FarFloer.Signs

end
