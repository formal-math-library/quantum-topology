/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The space of nearly symmetric paths, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients

namespace FarFloer.Based

open FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

namespace NearlySymmetricData

open FloerAnalysis.NearlySymmetricData

variable {D : BasedDiagram} (A : NearlySymmetricData D)

/-- The open set of the data is open. -/
theorem isOpen_nearDiagonal : IsOpen A.nearDiagonal := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  exact hJ.1.2.2.1

/-- The space of paths of the data: all structures of a nearly symmetric path are nearly
symmetric. -/
theorem nearlySymmetricPaths_eq :
    nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F} =
      {J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) | A.IsPath J} := by
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  refine Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ⟨hK.1, ⟨?_, ?_⟩,
    fun _ _ => h.2.1 s hs, fun _ _ => h.2.2 s hs⟩⟩⟩
  · exact fun _ _ => h.1.1 s hs
  · exact h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun a _ => ⟨hs, mem_univ _⟩

/-- The space of paths of the data is a Baire space. -/
theorem baireSpace_nearlySymmetricPaths :
    BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F}) := by
  rw [nearlySymmetricPaths_eq]
  exact baireSpace_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset

/-- Countably many properties that hold for generic paths hold for a generic path together. -/
theorem holdsForGenericPath_forall {ι : Type*} [Countable ι]
    {P : ι → (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ i, A.HoldsForGenericPath (P i)) : A.HoldsForGenericPath fun J => ∀ i, P i J := by
  have := A.baireSpace_nearlySymmetricPaths
  choose G hGδ hG hP using h
  exact ⟨⋂ i, G i, IsGδ.iInter hGδ, dense_iInter_of_Gδ hGδ hG,
    fun J hJ i => hP i J (mem_iInter.1 hJ i)⟩

end NearlySymmetricData

end FarFloer.Based
