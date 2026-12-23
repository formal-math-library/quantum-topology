/-
Left inverses of an embedding near a compact set.
-/
import Canon.Lemmas.BareCurves.CompactPrimitives

/-!
# Left inverses near a compact set

Near each of its points an embedding of manifolds has a smooth left inverse.  With bump functions
these are joined, if the points are read in a vector space.

## Main results

* `BareCurves.exists_leftInverse_of_isCompact`: smooth functions of a compact part of an embedded
  manifold extend to a neighbourhood.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **A smooth left inverse** of an embedding, near a compact set and up to a smooth function. -/
theorem exists_leftInverse_of_isCompact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (g : M → EuclideanSpace ℝ (Fin 3))
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ g) {K : Set M} (hK : IsCompact K) :
    ∃ (U : Set X) (κ : X → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ i '' K ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ U ∧ ∀ m, i m ∈ U → κ (i m) = g m := by
  -- near one point
  have h1 (m : M) : ∃ (f : SmoothBumpFunction 𝓘(ℝ, E) (i m)) (κ : X → EuclideanSpace ℝ (Fin 3)),
      (∀ x ∈ tsupport f, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ κ x) ∧
        ∀ m', i m' ∈ tsupport f → κ (i m') = g m' := by
    obtain ⟨U, p, N, hU, hN, hm, hNU, hp, hpi⟩ :=
      exists_leftInverse_nhds (hi.isImmersion.isImmersionAt m)
    obtain ⟨O, hO, rfl⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 hN
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) (i m)).mem_iff.1
      (inter_mem (hU.mem_nhds (hNU hm)) (hO.mem_nhds hm))
    refine ⟨f, g ∘ p, fun x hx => hg.contMDiffAt.comp x (hp.contMDiffAt (hU.mem_nhds (hf hx).1)),
      fun m' hm' => congrArg g (hpi m' (hf hm').2)⟩
  choose f κ hκ hκg using h1
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun m => i ⁻¹' support (f m)) fun m _ =>
    hi.contMDiff.continuous.continuousAt (f m).support_mem_nhds
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ fun x => ∑ m ∈ t, f m x :=
    contMDiff_finsetSum fun m _ => (f m).contMDiff
  have hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x => ∑ m ∈ t, f m x • κ m x :=
    contMDiff_finsetSum fun m _ => contMDiff_of_tsupport fun x hx =>
      (f m).contMDiff.contMDiffAt.smul (hκ m x (closure_mono (support_smul_subset_left _ _) hx))
  refine ⟨{x | 0 < ∑ m ∈ t, f m x}, fun x => (∑ m ∈ t, f m x)⁻¹ • ∑ m ∈ t, f m x • κ m x,
    isOpen_lt continuous_const hs.continuous, ?_, fun x hx => ?_, fun m' hm' => ?_⟩
  · rintro _ ⟨m', hm', rfl⟩
    obtain ⟨m, hm, hmm⟩ := mem_iUnion₂.1 (ht hm')
    exact Finset.sum_pos' (fun m _ => (f m).nonneg) ⟨m, hm, (f m).nonneg.lt_of_ne' hmm⟩
  · exact ((hs.contMDiffAt.inv₀ (ne_of_gt hx)).smul hk.contMDiffAt).contMDiffWithinAt
  · have h2 : ∑ m ∈ t, f m (i m') • κ m (i m') = (∑ m ∈ t, f m (i m')) • g m' := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h3 : f m (i m') = 0
      · rw [h3, zero_smul, zero_smul]
      · rw [hκg m m' (subset_closure h3)]
    exact (congrArg _ h2).trans (inv_smul_smul₀ (ne_of_gt hm') _)

end BareCurves
