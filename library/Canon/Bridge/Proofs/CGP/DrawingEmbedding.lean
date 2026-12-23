/-
The embedding of a drawing embeds its domain.
-/
import Canon.Bridge.Proofs.CGP.Graph.Embedded
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# The embedding of a drawing embeds its domain
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB.InManifold.Drawing

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The embedding of a drawing embeds its domain. -/
theorem isEmbeddingOn (P : Drawing C o) : IsEmbeddingOn (𝓡 3) P.chart P.nhd where
  isOpen := P.isOpen_nhd
  smooth := P.contMDiffOn_chart
  injOn := P.injOn_chart
  immersed p hp := by
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp
    exact fun a b h => A.injective (by rw [hA, hA, h])

/-- The embedding of a drawing, followed by a diffeomorphism, embeds its domain. -/
theorem isEmbeddingOn_comp (P : Drawing C o) (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsEmbeddingOn (𝓡 3) (f ∘ P.chart) P.nhd where
  isOpen := P.isOpen_nhd
  smooth := f.contMDiff.comp_contMDiffOn P.contMDiffOn_chart
  injOn := (EquivLike.injective f).comp_injOn P.injOn_chart
  immersed p hp := by
    rw [mfderiv_comp p (f.mdifferentiable (by simp) _)
      ((P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt (by simp))]
    exact ((f.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
      (P.isEmbeddingOn.immersed p hp)

end RibbonGraphB.InManifold.Drawing
