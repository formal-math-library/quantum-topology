/-
Definitions and first lemmas: frames along a triangle.
-/
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerApplications.ContactIndependence.TriangleFrameChange
import Canon.Lemmas.FloerAnalysis.Orientation.OrbitShift
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts

/-!
# Frames along a triangle: definitions and first lemmas
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

variable {Tα Tβ Tγ : Set X} {x y v : X} {ψ ψ' : TriangleClass Tα Tβ Tγ x y v}
  {r r' : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A family of endomorphisms that is smooth on the punctured disk times the tangent bundle. -/
abbrev IsSmoothTriangleFamily (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      (⟨p.2.1, K p.1 p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
    (puncturedTriangle ×ˢ Set.univ)

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The strip without the origin is carried into the disk without the vertices, continuously. -/
theorem continuousOn_stripPoint_triangle :
    ContinuousOn stripPoint ContactIndependence.triangleStrip ∧
      MapsTo stripPoint ContactIndependence.triangleStrip puncturedTriangle := by
  have hre : ∀ p : ℝ × ℝ, ((p.1 : ℂ) + p.2 * Complex.I).re = p.1 := fun p => by simp
  constructor
  · intro p hp
    rw [show stripPoint = fun q : ℝ × ℝ => HeegaardFloer.stripMap ((q.1 : ℂ) + q.2 * Complex.I) from
      funext Orientation.stripPoint_eq_stripMap]
    refine (ContinuousAt.comp (g := HeegaardFloer.stripMap) ?_ (by fun_prop)).continuousWithinAt
    exact (StripDisc.contDiffAt_stripMap (n := 0)
      (exp_pi_I_mul_add_I_ne_zero (by rw [hre]; exact hp.1.1.1)
        (by rw [hre]; exact hp.1.1.2))).continuousAt
  · intro p hp
    rw [Orientation.stripPoint_eq_stripMap]
    refine ⟨mem_closedBall_zero_iff.2 (norm_stripMap_le (by rw [hre]; exact hp.1.1.1)
      (by rw [hre]; exact hp.1.1.2)), ?_⟩
    refine stripMap_notMem_vertices (by rw [hre]; exact hp.1.1) fun h => hp.2 ?_
    simpa [Prod.ext_iff, Complex.ext_iff] using h

end FarFloer.Signs
