/-
A rigid triangle has at most one sign and counts with it.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.DeterminantSigns
import Canon.Lemmas.FloerApplications.ContactIndependence.LinearizationFrameChange
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange

/-!
# The sign of a rigid triangle

Two linearisations along one triangle correspond under the change of frame, so an orientation
gives them one sign: the sign of a rigid triangle does not depend on the frame in which it is read.

## Main results

* `FarFloer.ContactIndependence.TriangleOrientation.hasTriangleSign_unique`: a triangle has at most
  one sign.
* `FarFloer.ContactIndependence.TriangleOrientation.triangleSign_eq`: it counts with that sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

namespace TriangleOrientation

variable {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- A triangle has at most one sign: the choices of frame and border do not matter. -/
theorem hasTriangleSign_unique (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {ε ε' : ℤ}
    (h : o.HasTriangleSign K ψ u ε) (h' : o.HasTriangleSign K ψ u ε') : ε = ε' := by
  obtain ⟨hK, -, r, b, hr, hmap, hlin, hm0, hn0, hb, rfl⟩ := h
  obtain ⟨-, -, r', b', hr', hmap', hlin', hm0', hn0', hb', rfl⟩ := h'
  have hm : ∀ q ∈ triangleStrip, r'.map q = r.map q := fun q hq => by
    rw [hmap' q hq, hmap q hq]
  obtain rfl := Orientation.eq_noBorder hm0 hn0
  obtain rfl := Orientation.eq_noBorder hm0' hn0'
  have e : (Orientation.noBorder d).transport (r.reframe r' 0) (r'.reframe r 0) =
      Orientation.noBorder d := Orientation.eq_noBorder rfl rfl
  have hs := o.sign_reframe ψ K r r' _ hK hr hr' hm
    (fun ξ hξ p hp => triangleOperator_reframe hr hr' hm hlin hlin' hξ hp) hb (e.symm ▸ hb')
  rwa [e, eq_comm] at hs

/-- A triangle with a sign is counted with it. -/
theorem triangleSign_eq (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {ε : ℤ}
    (h : o.HasTriangleSign K ψ u ε) : o.triangleSign K ψ u = ε := by
  obtain ⟨hK, -, r, b, hr, -, -, -, -, hb, hε⟩ := id h
  rcases o.sign_eq_one_or ψ K r b hK hr hb with e | e <;> rw [hε] at e <;> subst e
  · simp [triangleSign, h]
  · have h1 : ¬ o.HasTriangleSign K ψ u 1 := fun h' => by
      have := hasTriangleSign_unique o h h'
      norm_num at this
    simp [triangleSign, h, h1]

/-- A triangle of a family outside `𝒦` or of no rigid operator counts zero. -/
theorem triangleSign_eq_zero (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (h : ∀ ε, ¬ o.HasTriangleSign K ψ u ε) : o.triangleSign K ψ u = 0 := by
  simp [triangleSign, h 1, h (-1)]

end TriangleOrientation

end FarFloer.ContactIndependence

end
