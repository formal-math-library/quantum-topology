/-
The count of a triangle that has a sign.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleSignUnique
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassFinite

/-!
# Signed triangles count units

For a coherent system of orientations of triangles a triangle that has a sign counts `1` or `-1`,
so the signed count through the top of a small translate has units on the translates as soon as
every rigid triangle there has a sign.

## Main results

* `FarFloer.Signs.triangleSign_eq_one_or`: a triangle with a sign counts `1` or `-1`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels SingularInstanton
open FarFloer.ContactIndependence
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FarFloer.Signs

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ Tγ : Set X}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}

/-- A triangle that has a sign counts `1` or `-1`. -/
theorem triangleSign_eq_one_or (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
    {u : C(Metric.closedBall (0 : ℂ) 1, X)} (h : ∃ ε, o.HasTriangleSign K ψ u ε) :
    o.triangleSign K ψ u = 1 ∨ o.triangleSign K ψ u = -1 := by
  obtain ⟨ε, hε⟩ := h
  rw [TriangleOrientation.triangleSign_eq o hε]
  obtain ⟨hK, -, r, b, hr, -, -, -, -, hb, rfl⟩ := hε
  exact o.sign_eq_one_or ψ K r b hK hr hb

end

end FarFloer.Signs
