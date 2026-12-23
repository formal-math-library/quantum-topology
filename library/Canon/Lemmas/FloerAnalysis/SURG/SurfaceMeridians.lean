/-
Meridians of a smooth handlebody on its collared surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift

/-!
# Meridians on the surface of a handlebody

The meridians of the standard handlebody, carried to an embedded one, are smooth circles of any
surface whose product neighbourhood has that handlebody on its non-positive side: they are
disjoint, they do not separate the surface, and they bound discs of the handlebody.

## Main results

* `FloerAnalysis.Surgery.exists_meridians`.
-/

open Set Filter Function Topology Metric Manifold3 Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth handlebody has meridians on its collared surface**: as many as its genus, smoothly
embedded, disjoint, with connected complement, each bounding a disc of the handlebody. -/
theorem exists_meridians [CompactSpace X] {g : ℕ} {H : Set M} (hH : IsSmoothHandlebody g H)
    {C : X × ℝ → M} (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hr : range (Diag.level C) = frontier H) :
    ∃ a : Fin g → Circle → X, (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i)) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      IsConnected (⋃ i, range (a i))ᶜ ∧
      ∀ i, ∃ D : closedBall (0 : ℂ) 1 → M, Continuous D ∧ range D ⊆ H ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = Diag.level C (a i u) := by
  obtain ⟨f, hf, hfi, rfl⟩ := hH
  rw [IsSmoothHandlebody.frontier_eq hf hfi] at hr
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  have hmem : ∀ (i : Fin g) u, standardMeridian i u ∈ carrier g := fun i u =>
    (meridianPoint_mem i (Circle.norm_coe u).le).2.2 (Circle.norm_coe u)
  -- the circles of the manifold
  have hα : ∀ i : Fin g,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (f ∘ standardMeridian i) := fun i => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
      (isSmoothEmbedding_standardMeridian i)
    have hat : ∀ u, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (standardMeridian i u) := fun u =>
      hf ⟨_, hcar (hmem i u)⟩
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨fun u => (hat u).contMDiffAt.comp u h1.contMDiffAt,
        fun u v e => h2 (hfi (hcar (hmem i u)) (hcar (hmem i v)) e), fun u => ?_⟩
    rw [mfderiv_comp u ((hat u).contMDiffAt.mdifferentiableAt (by simp))
      (h1.mdifferentiable (by simp) u),
      ← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (hat u) (by simp)]
    exact ((hat u).mfderivToContinuousLinearEquiv (by simp)).injective.comp (h3 u)
  have hsub : ∀ i : Fin g, range (f ∘ standardMeridian i) ⊆ range (Diag.level C) := fun i => by
    rw [hr, range_comp]
    exact image_mono (range_subset_iff.2 (hmem i))
  choose a ha hau using fun i => exists_lift_of_range_subset_level hC hinj (hα i) (hsub i)
  have hι : IsEmbedding (Diag.level C) := (Continuous.isClosedEmbedding
    (contMDiff_level hC).continuous fun _ _ e => congrArg Prod.fst (hinj e)).isEmbedding
  have hra : ∀ i, Diag.level C '' range (a i) = f '' range (standardMeridian i) := fun i => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext (hau i))
  refine ⟨a, ha, fun i j hij => ?_, ?_, fun i => ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have e : f (standardMeridian j v) = f (standardMeridian i u) :=
      (hau j v).symm.trans ((congrArg (Diag.level C) hv).trans (hau i u))
    exact disjoint_left.1 (disjoint_range_standardMeridian hij) (mem_range_self u)
      ⟨v, hfi (hcar (hmem j v)) (hcar (hmem i u)) e⟩
  · have himg : Diag.level C '' (⋃ i, range (a i))ᶜ =
        f '' (carrier g \ ⋃ i, range (standardMeridian (g := g) i)) := by
      rw [image_compl_eq_range_sdiff_image hι.injective, hr, image_iUnion,
        (hfi.mono hcar).image_sdiff_subset (iUnion_subset fun i => range_subset_iff.2 (hmem i)),
        image_iUnion]
      simp only [hra]
    have hcon := (isConnected_carrier_diff_meridians g).image f
      (hf.contMDiffOn.continuousOn.mono (sdiff_subset.trans hcar))
    rw [← himg] at hcon
    exact ⟨hcon.nonempty.of_image, hι.isInducing.isPreconnected_image.1 hcon.isPreconnected⟩
  · refine ⟨fun z => f (meridianPoint i z), ?_, ?_, fun z u hz => ?_⟩
    · exact hf.contMDiffOn.continuousOn.comp_continuous
        ((continuous_meridianPoint i).comp continuous_subtype_val)
        fun z => (meridianPoint_mem i (mem_closedBall_zero_iff.1 z.2)).1
    · rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem f (meridianPoint_mem i (mem_closedBall_zero_iff.1 z.2)).1
    · show f (meridianPoint i z) = _
      rw [hau i u, hz]
      rfl

end FloerAnalysis.Surgery

end
