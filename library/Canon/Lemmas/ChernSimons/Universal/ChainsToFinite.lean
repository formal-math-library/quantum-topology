/-
Cycles of the universal base carried to the base of finitely many coordinates.
-/
import Canon.Lemmas.ChernSimons.Universal.BundleMap
import Canon.Lemmas.ChernSimons.Universal.CycleDeformation
import Canon.Lemmas.ChernSimons.Universal.FrameTowerSpace
import Canon.Lemmas.ChernSimons.Universal.Truncation

/-!
# Cycles of the universal base and finitely many coordinates

A cycle of the orbit space of the frames of `ℓ²` is, for every large `N`, homotopic to the image
of a cycle of the orbit space of the frames of `ℂ^N` lying in the orbits of the tube: closed forms
have the same integrals over the two and cocycles take the same values on them.

## Main results

* `ChernSimons.Universal.exists_cycle_finiteBase`: the cycle of the finite base.
-/

open ContinuousLinearMap MulOpposite Set AlgebraicTopology Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G] (R : FrameRep I G)

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- There are truncatable frames from the degree of the representation on. -/
theorem nonempty_truncatable {N : ℕ} (hN : R.n ≤ N) : (truncatable R N).Nonempty := by
  have hg : gram (coordIncl R.n) = 1 := adjoint_coordIncl_comp R.n
  refine ⟨⟨coordIncl R.n, isometric_mem_frames hg⟩, truncatable_mono R hN ?_⟩
  show adjoint (coordIncl R.n) ∘L coordIncl R.n ∈
    frames (EuclideanSpace ℂ (Fin R.n)) (EuclideanSpace ℂ (Fin R.n))
  refine isometric_mem_frames ?_
  rw [adjoint_coordIncl_comp, gram, ← star_eq_adjoint, star_one]
  exact ContinuousLinearMap.id_comp _

omit [FiniteDimensional ℝ E] [CompactSpace G] in
/-- The orbits of truncatable frames exhaust every compact set of the base. -/
theorem exists_subset_image_truncatable {C : Set (frameBase R EllTwo)} (hC : IsCompact C) :
    ∃ N, C ⊆ frameProj R EllTwo '' truncatable R N := by
  refine hC.elim_directed_cover _ (fun N => ?_) (fun b _ => ?_)
    (Monotone.directed_le fun N M h => image_mono (truncatable_mono R h))
  · have ho : IsOpen (frameProj R EllTwo ⁻¹' (frameProj R EllTwo '' truncatable R N)) := by
      convert isOpen_truncatable R N
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro F ⟨F', hF', h⟩
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h.symm)
      rw [← hg]
      exact smul_mem_truncatable R hF' (unop g)
    exact (isQuotientMap_frameProj R EllTwo).isOpen_preimage.1 ho
  · obtain ⟨F, rfl⟩ := surjective_frameProj R EllTwo b
    obtain ⟨N, hN⟩ := mem_iUnion.1 (iUnion_truncatable R ▸ mem_univ F)
    exact mem_iUnion.2 ⟨N, mem_image_of_mem _ hN⟩

/-- A deformation of frames onto the frames of a subspace, given by the isometry `j`, carries cycles
of the base to cycles of the smaller base. -/
theorem exists_cycle_of_frameDeformation {K K' : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] {j : K' →L[ℂ] K} (hj : adjoint j ∘L j = 1) {W : Set (FrameSpace R K)}
    (hW : IsOpen W) {r : FrameSpace R K → FrameSpace R K'}
    (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K)
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K') ∞ r W)
    (hrG : ∀ (g : G), ∀ F ∈ W, r (op g • F) = op g • r F) (hr1 : ∀ F ∈ W, gram (r F).val = 1)
    {D : ℝ × FrameSpace R K → FrameSpace R K}
    (hD : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K))
      𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] K) ∞ D (univ ×ˢ W))
    (hDG : ∀ (g : G) t, ∀ F ∈ W, D (t, op g • F) = op g • D (t, F))
    (hD₀ : ∀ F ∈ W, D (0, F) = F) (hD₁ : ∀ F ∈ W, (D (1, F)).val = j ∘L (r F).val) {k : ℕ}
    {z : SmoothSimplex 𝓘(ℝ, frameModel R K) (frameBase R K) (k + 1) →₀ ℤ}
    (hz : ∀ σ ∈ z.support, ∀ x, σ.1 x ∈ frameProj R K '' W) (hzc : chainBoundary k z = 0) :
    ∃ z' : SmoothSimplex 𝓘(ℝ, frameModel R K') (frameBase R K') (k + 1) →₀ ℤ,
      chainBoundary k z' = 0 ∧
      (∀ σ ∈ z'.support, ∀ x,
        σ.1 x ∈ frameProj R K' '' (FrameSpace.tube R K' : Set (FrameSpace R K'))) ∧
      (∀ η : (x : frameBase R K) → TangentSpace 𝓘(ℝ, frameModel R K) x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        IsSmoothForm 𝓘(ℝ, frameModel R K) η → extDeriv 𝓘(ℝ, frameModel R K) η = 0 →
        chainIntegral 𝓘(ℝ, frameModel R K) η
            (pushChain (contMDiff_frameBaseMap R j hj) (k + 1) z') =
          chainIntegral 𝓘(ℝ, frameModel R K) η z) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (γ : C(frameBase R K, Z))
        (α : singularCocyclesB ℤ Z ℤ (k + 1)),
        pulledCochain 𝓘(ℝ, frameModel R K) γ α.1
            (pushChain (contMDiff_frameBaseMap R j hj) (k + 1) z') =
          pulledCochain 𝓘(ℝ, frameModel R K) γ α.1 z := by
  obtain ⟨z', hz', hsupp, hint, hval⟩ :=
    (frameBundle_isSmooth R K).exists_cycle_of_deformation (frameBundle_isSmooth R K') hW
      (r := r) hr hrG (ι := FrameSpace.map j hj) (contMDiff_frameBaseMap R j hj)
      (fun F => (frameProj_map R j hj F).symm) (K := D) hD hDG hD₀
      (fun F hF => FrameSpace.ext (hD₁ F hF)) hz hzc
  refine ⟨z', hz', fun σ hσ x => ?_, hint, fun γ α => hval γ α⟩
  obtain ⟨F, ⟨F', hF', rfl⟩, hb⟩ := hsupp σ hσ x
  exact ⟨r F', mem_frameTube_of_gram_eq_one (hr1 F' hF'), hb⟩

-- the real structures of `ℓ²` agree only up to unfolding
set_option backward.isDefEq.respectTransparency false in
-- unifying the two real structures is slow
set_option maxHeartbeats 400000 in
/-- **Cycles go to the finite bases.** For every large `N` a cycle of the universal base has the
integrals of closed forms and the values of cocycles of the image of a cycle of the base of the
frames of `ℂ^N` with simplices in the orbits of the tube, under the inclusion of coordinates. -/
theorem exists_cycle_finiteBase {k : ℕ}
    {z : SmoothSimplex 𝓘(ℝ, frameModel R EllTwo) (frameBase R EllTwo) (k + 1) →₀ ℤ}
    (hz : chainBoundary k z = 0) :
    ∃ N₀, R.n ≤ N₀ ∧ ∀ N, N₀ ≤ N →
      ∃ z' : SmoothSimplex 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N)))
          (frameBase R (EuclideanSpace ℂ (Fin N))) (k + 1) →₀ ℤ,
        chainBoundary k z' = 0 ∧
        (∀ σ ∈ z'.support, ∀ x, σ.1 x ∈ frameProj R (EuclideanSpace ℂ (Fin N)) ''
          (FrameSpace.tube R (EuclideanSpace ℂ (Fin N)) :
            Set (FrameSpace R (EuclideanSpace ℂ (Fin N))))) ∧
        (∀ η : (x : frameBase R EllTwo) →
            TangentSpace 𝓘(ℝ, frameModel R EllTwo) x [⋀^Fin (k + 1)]→L[ℝ] ℝ,
          IsSmoothForm 𝓘(ℝ, frameModel R EllTwo) η →
          extDeriv 𝓘(ℝ, frameModel R EllTwo) η = 0 →
          chainIntegral 𝓘(ℝ, frameModel R EllTwo) η
              (pushChain (contMDiff_frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N))
                (k + 1) z') =
            chainIntegral 𝓘(ℝ, frameModel R EllTwo) η z) ∧
        ∀ {Z : Type} [TopologicalSpace Z] (γ : C(frameBase R EllTwo, Z))
          (α : singularCocyclesB ℤ Z ℤ (k + 1)),
          pulledCochain 𝓘(ℝ, frameModel R EllTwo) γ α.1
              (pushChain (contMDiff_frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N))
                (k + 1) z') =
            pulledCochain 𝓘(ℝ, frameModel R EllTwo) γ α.1 z := by
  have hC : IsCompact (⋃ σ ∈ z.support, range σ.1) :=
    z.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous
  obtain ⟨N₁, hN₁⟩ := exists_subset_image_truncatable R hC
  refine ⟨max R.n N₁, le_max_left _ _, fun N hN => ?_⟩
  obtain ⟨r, D, hr, hrG, hr1, hD, hDG, hD₀, hD₁⟩ :=
    exists_truncation R (nonempty_truncatable R ((le_max_left _ _).trans hN))
  exact exists_cycle_of_frameDeformation R (adjoint_coordIncl_comp N) (isOpen_truncatable R N)
    hr hrG hr1 hD hDG hD₀ hD₁ (fun σ hσ x =>
      image_mono (truncatable_mono R ((le_max_right _ _).trans hN))
        (hN₁ (mem_biUnion hσ (mem_range_self x)))) hz

end ChernSimons.Universal
