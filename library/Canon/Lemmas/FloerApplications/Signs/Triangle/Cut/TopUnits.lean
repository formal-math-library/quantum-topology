/-
The two factors of the sign at the top vertex in a coherent system.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CutSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.RigidNear

/-!
# Units at the top vertex

At a good zero with bijective linearisation the sign of the empty border in a coherent system of
triangles is the sign of the triangle.

## Main results

* `FarFloer.Signs.sign_noBorder_eq_triangleSign`: the sign of a rigid triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Punctured
open FarFloer.ContactIndependence (TriangleOrientation triangleSections)
open FloerAnalysis.Orientation (noBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)

/-- **The sign of a rigid triangle.**  At a good zero with bijective linearisation the sign of the
empty border is the sign of the triangle, and it is a unit. -/
theorem sign_noBorder_eq_triangleSign {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C₀ : Finset ℝ}
    {hC₀ : IsSpaced C₀} (h₀ : C₀ = {0}) {ξ : PuncturedSections d hC₀ p}
    (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hK : K ∈ 𝒦)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (rep ξ) u) (hgood : rep ξ ∈ triangleSections d)
    (hzero : puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ) = 0)
    (hb : Function.Bijective (fderiv ℝ (fun η : PuncturedSections d hC₀ p =>
      puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, η)) ξ)) :
    o.sign ψ K (triangleRep Φ K (rep ξ)) (noBorder d) = o.triangleSign K ψ u := by
  subst h₀
  obtain ⟨hW, hψ, -⟩ := id hu
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  refine (ContactIndependence.TriangleOrientation.triangleSign_eq o ⟨hK, hu, _, noBorder d,
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hW hξ hgood hr fun q _ => hle q,
    fun q hq => ?_, isTriangleLinearization_of_zero hc hS hp hp' hgood hsm hzero, rfl, rfl,
    (isFraming_noBorder_triangle hS hp hp' hc hgood hsm hb).1, rfl⟩).symm
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hξ.2 q hq).symm

end FarFloer.Signs

end
