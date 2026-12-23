/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedDiagram

/-!
# The diagrams of a deformation, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.Isothermal.DeformedDiagram`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

noncomputable section

namespace FarFloer.Based.Beltrami

open FloerAnalysis
open FloerAnalysis.Beltrami

variable {A B : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [RiemannSurface A]
  [TopologicalSpace B] [ChartedSpace ℂ B] [RiemannSurface B]

namespace Deformation

open FloerAnalysis.Beltrami.Deformation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (D : Deformation S S')

variable {D₀ : BasedDiagram} (D : Deformation D₀.Surface S')

/-- The diagram on the surface at the parameter `t`, with the same circles and basepoints. -/
abbrev diagramAt (t : ℝ) : BasedDiagram :=
  D₀.pushforward (D.toBase t).symm (D.isOrientationPreservingOn_fromBase t)

/-- The diagrams of a deformation of an admissible diagram are admissible. -/
theorem isAdmissible_diagramAt (hD : D₀.IsAdmissible) (t : ℝ) : (Beltrami.Deformation.diagramAt D
    t).IsAdmissible :=
  D₀.isAdmissible_pushforward _ _ hD

/-- The same marked points, the same open set and the metric with the same area form are data at
every parameter. -/
theorem exists_dataAt (A : AnalyticData D₀) (t : ℝ) :
    ∃ A' : AnalyticData (Beltrami.Deformation.diagramAt D t), A'.marked = (D.toBase t).symm ''
      A.marked ∧
      A'.nearDiagonal = SymmetricProductSpace.map (D.toBase t).symm '' A.nearDiagonal ∧
      ∀ (x : D₀.Surface) (v w : ℂ),
        A'.metric.inner ((D.toBase t).symm x)
            (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t).symm x v))
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t).symm x w) =
          A.metric.inner x (Complex.I * v) w :=
  D₀.exists_pushforward_data _ _ A

/-- Where the weight vanishes the diagram is biholomorphic to the first one. -/
theorem exists_biholomorph_diagramAt_zero {t : ℝ} (ht : D.weight t = 0) :
    ∃ σ : (Beltrami.Deformation.diagramAt D t).Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D₀.Surface,
      (∀ p, σ p = D.toBase t p) ∧
        range (fun i => range (σ ∘ (Beltrami.Deformation.diagramAt D t).lower i)) = range (range ∘
          D₀.lower) ∧
        range (fun i => range (σ ∘ (Beltrami.Deformation.diagramAt D t).upper i)) = range (range ∘
          D₀.upper) ∧
        σ '' range (Beltrami.Deformation.diagramAt D t).w = range D₀.w := by
  obtain ⟨σ, hσ⟩ := exists_biholomorph_of_mdifferentiable (D.toBase t) (D.mdifferentiable_toBase ht)
  have hfun : ∀ p, σ p = D.toBase t p := fun p => congrFun (congrArg DFunLike.coe hσ) p
  have hco : (σ : (Beltrami.Deformation.diagramAt D t).Surface → D₀.Surface) = D.toBase t := funext
    hfun
  refine ⟨σ, hfun, ?_, ?_, ?_⟩ <;> rw [hco]
  · rfl
  · rfl
  · exact (range_comp _ _).symm

/-- Where the weight is one the diagram of the deformation of a diffeomorphism of based
diagrams is biholomorphic to the second one. -/
theorem exists_biholomorph_diagramAt_one {D₁ : BasedDiagram}
    (e : D₀.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₁.Surface) (he : D₀.IsPointedDiffeomorphism D₁ e)
    {t : ℝ} (ht : (ofDiffeomorph e he.1).weight t = 1) :
    ∃ σ : (Beltrami.Deformation.diagramAt (ofDiffeomorph e he.1) t).Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯
      D₁.Surface,
      (∀ p, σ p = e ((ofDiffeomorph e he.1).toBase t p)) ∧
        range (fun i => range (σ ∘ (Beltrami.Deformation.diagramAt (ofDiffeomorph e he.1) t).lower
          i)) =
          range (range ∘ D₁.lower) ∧
        range (fun i => range (σ ∘ (Beltrami.Deformation.diagramAt (ofDiffeomorph e he.1) t).upper
          i)) =
          range (range ∘ D₁.upper) ∧
        σ '' range (Beltrami.Deformation.diagramAt (ofDiffeomorph e he.1) t).w = range D₁.w := by
  set F := ofDiffeomorph e he.1
  obtain ⟨σ, hσ⟩ := exists_biholomorph_of_mdifferentiable ((F.toBase t).trans e)
    (F.mdifferentiable_map ht)
  have hfun : ∀ p, σ p = e (F.toBase t p) := fun p => congrFun (congrArg DFunLike.coe hσ) p
  have hco : (σ : (Beltrami.Deformation.diagramAt F t).Surface → D₁.Surface) = e ∘ F.toBase t :=
    funext hfun
  refine ⟨σ, hfun, ?_, ?_, ?_⟩ <;> rw [hco]
  · exact he.2.1
  · exact he.2.2.1
  · rw [← range_comp]
    exact (range_comp e D₀.w).trans he.2.2.2

end Deformation

end FarFloer.Based.Beltrami
