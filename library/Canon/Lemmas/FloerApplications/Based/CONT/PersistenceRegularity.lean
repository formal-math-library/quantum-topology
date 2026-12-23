/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity

/-!
# Regularity of discs under a diffeomorphism, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace F X'] [IsManifold 𝓘(ℝ, F) ∞ X']

/-- The discs of an almost complex path of a diagram that is nearly symmetric for analytic data
are smooth up to the boundary and converge exponentially at the ends. -/
theorem isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath {D : BasedDiagram}
    (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) {x y : D.Generator}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := by
  have h : Continuation.IsPathJoining (fun _ : ℝ => J) J J 0 :=
    { isPath := fun _ => hJ.1
      eq_bot := fun _ _ => rfl
      eq_top := fun _ _ => rfl
      contDiffOn := fun x₀ => (HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.1.2
        x₀).comp contDiffOn_snd fun _ ha => ha.2 }
  exact Continuation.isSmoothUpToBoundary_and_hasExponentialEnds A h (fun _ => hJ)
    (φ := Quot.mk _ ⟨u, hw⟩) ⟨h.isAlmostComplexFamily, hw, rfl, hol.1, hol.2⟩

/-- **Regularity through a diffeomorphism.**  Let `Φ` carry `J` to a nearly symmetric path of
analytic data of `D'` and two sets into the tori of `D'`.  Then the `J`-holomorphic discs for the
two sets are smooth up to the boundary and converge exponentially at their ends. -/
theorem isSmoothUpToBoundary_and_hasExponentialEnds_of_intertwines {D' : BasedDiagram}
    (A' : AnalyticData D')
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin D'.d → ℂ) Y]
    [IsManifold 𝓘(ℝ, Fin D'.d → ℂ) ∞ Y]
    {Φ : Y ≃ₘ^∞⟮𝓘(ℝ, Fin D'.d → ℂ), 𝓘(ℝ, Fin D'.d → ℂ)⟯ SymmetricProductSpace D'.Surface D'.d}
    {J : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) Y}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D'.d → ℂ) (SymmetricProductSpace D'.Surface D'.d)}
    (hint : ModuliTransport.Intertwines Φ J J') (hJ' : A'.IsPath J') {Tα Tβ : Set Y}
    (hα : MapsTo Φ Tα (torus (range ∘ D'.lower))) (hβ : MapsTo Φ Tβ (torus (range ∘ D'.upper)))
    {x y : Y} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {u : C(Metric.closedBall (0 : ℂ) 1, Y)}
    (hw : IsWhitneyDisk Tα Tβ x y u) (hol : IsHolomorphicDisk 𝓘(ℝ, Fin D'.d → ℂ) J u) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin D'.d → ℂ) u ∧
      HasExponentialEnds 𝓘(ℝ, Fin D'.d → ℂ) u x y := by
  obtain ⟨hs, he⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A' hJ'
    (x := ⟨Φ x, hα hx.1, hβ hx.2⟩) (y := ⟨Φ y, hα hy.1, hβ hy.2⟩)
    (u := (Φ.toHomeomorph : C(Y, SymmetricProductSpace D'.Surface D'.d)).comp u)
    ⟨fun z hz => congrArg Φ (hw.1 z hz), fun z hz => congrArg Φ (hw.2.1 z hz),
      fun z hz h => hα (hw.2.2.1 z hz h), fun z hz h => hβ (hw.2.2.2 z hz h)⟩
    (ModuliTransport.isHolomorphicDisk_comp hint hol)
  set g : C(SymmetricProductSpace D'.Surface D'.d, Y) := ⟨Φ.symm, Φ.symm.continuous⟩ with hg
  have hu : g.comp ((Φ.toHomeomorph : C(Y, SymmetricProductSpace D'.Surface D'.d)).comp u) = u :=
    ContinuousMap.ext fun z => Φ.symm_apply_apply (u z)
  have hs' := hs.comp (Φ := g) Φ.symm.contMDiff
  have he' := he.comp (Φ := g) Φ.symm.contMDiff
  rw [hu] at hs' he'
  refine ⟨hs', ?_⟩
  simpa [hg] using he'

end FarFloer.Based
