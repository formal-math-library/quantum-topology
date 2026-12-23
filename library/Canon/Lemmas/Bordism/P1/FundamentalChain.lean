/-
A smooth fundamental chain of a bounding manifold.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Lasagna.Decomposition.SurfaceCycle
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.StatementNotions.CurveBound.SmoothFundamentalChain

/-!
# A smooth fundamental chain of a bounding manifold

A bounding manifold has a smooth chain with boundary on its boundary which computes the integrals of
the forms of top degree that vanish near the boundary: it is the image of a fundamental chain of the
same manifold charted over the half-space.

## Main results

* `BordismB.Bounding.exists_fundamentalChain`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold AlgebraicTopology SingularSubdivision

noncomputable section

namespace BordismB.Bounding

variable {m : ℕ} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin m)) P]
  [IsManifold (𝓡 m) ∞ P] {o : Manifold.Orientation (𝓡 m) P} (W : Bounding (𝓡 m) P o)
  [MeasurableSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]
  [BorelSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m))]

/-- **A smooth fundamental chain of a bounding manifold** computes the integrals of the forms that
vanish near the boundary. -/
theorem exists_fundamentalChain :
    ∃ c : SmoothSimplex ((𝓡∂ 1).prod (𝓡 m)) W.carrier (m + 1) →₀ ℤ,
      sbdry W.carrier m (toSChain (m + 1) c) ∈
        DeRhamPeriods.chainsIn (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) m ∧
      ∀ η : (x : W.carrier) → TangentSpace ((𝓡∂ 1).prod (𝓡 m)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        IsSmoothForm ((𝓡∂ 1).prod (𝓡 m)) η →
        (∀ x ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier, ∀ᶠ y in 𝓝 x, η y = 0) →
        integral ((𝓡∂ 1).prod (𝓡 m)) W.orientation η =
          chainIntegral ((𝓡∂ 1).prod (𝓡 m)) η c := by
  have := W.compactSpace_boundary
  let φ := ProdOverHalfSpace.diffeomorph m W.carrier ∞
  have hT : T2Space (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.t2Space
  have hC : CompactSpace (ProdOverHalfSpace m W.carrier) := φ.toHomeomorph.compactSpace
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    W.orientation φ
  have hb : ∀ x, φ x ∈ (𝓡∂ (m + 1)).boundary (ProdOverHalfSpace m W.carrier) ↔
      x ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier := fun x =>
    ((φ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm
  obtain ⟨ζ, hζ⟩ := exists_isFundamentalCycle_of_boundary_collar o' (n := m + 1) (by simp)
    (c := φ ∘ W.collar) (J := 𝓡 m) (P := P)
    (fun q => (W.isLocalDiffeomorph_collar q).comp _ _ (φ.isLocalDiffeomorph _))
    (φ.injective.comp W.injective_collar) (by
      rw [image_comp, ← W.boundary_eq]
      ext y
      obtain ⟨x, rfl⟩ := φ.surjective y
      exact (hb x).trans φ.injective.mem_set_image.symm)
  obtain ⟨c', hc', hint⟩ := StatementNotions.exists_smooth_homologousRel_boundary hζ
  refine ⟨pushChain φ.symm.contMDiff (m + 1) c', ?_, fun η hη hη0 => ?_⟩
  · have h1 : singularChainBoundary W.carrier (m + 1) (toSingularChain (m + 1)
        (pushChain φ.symm.contMDiff (m + 1) c')) ∈
          singularChainsIn W.carrier (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier) m := by
      rw [toSingularChain_pushChain, singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn m _ (fun y hy => ?_)
        (boundary_mem_of_homologousRel hc' hζ.2.1)
      obtain ⟨x, rfl⟩ := φ.surjective y
      exact (φ.symm_apply_apply x).symm ▸ (hb x).1 hy
    rw [← DeRhamPeriods.smallSupp_iff_mem_chainsIn, ← schainEquiv_toSingularChain,
      ← schainEquiv_boundary]
    exact smallSupp_schainEquiv_iff.2 h1
  · rw [chainIntegral_pushChain, ← hint _ (hη.pullback φ.symm.contMDiff)]
    have hK : closure {x | η x ≠ 0} ⊆ (((𝓡∂ 1).prod (𝓡 m)).boundary W.carrier)ᶜ := fun x hx hxb =>
      mem_closure_iff_frequently.1 hx ((hη0 x hxb).mono fun y hy h => h hy)
    have hK0 : ∀ x ∉ closure {x | η x ≠ 0}, η x = 0 := fun x hx =>
      not_not.1 fun h => hx (subset_closure h)
    refine integral_eq_integral_of_injOn W.orientation o'
      (ModelWithCorners.isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)).isOpen_compl
      isClosed_closure.isCompact hK
      (fun x hx => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx)
      φ.contMDiff.contMDiffOn φ.injective.injOn (fun x _ => ho' x)
      (hη.pullback φ.symm.contMDiff) (fun x _ => ?_) hK0 fun y hy => ?_
    · rw [← pullback_comp (φ.symm.mdifferentiable (by simp)) (φ.mdifferentiable (by simp)),
        show ⇑φ.symm ∘ φ = id from funext φ.symm_apply_apply, pullback_id]
    · ext v
      rw [pullback_apply, hK0 _ fun h => hy ⟨_, h, φ.apply_symm_apply y⟩]
      rfl

end BordismB.Bounding

end
