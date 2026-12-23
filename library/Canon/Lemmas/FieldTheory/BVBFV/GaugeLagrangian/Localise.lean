/-
Configuration integrals that agree for small weights in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights

/-!
# Comparing configuration integrals locally

Two integrals over configurations agree if they agree with every weight that depends on one point
of the configuration alone and lives in a small open set of the interior of the manifold.

## Main results

* `BVBFV.configurationIntegral_eq_of_local`
-/

open Filter Function Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k k' m m' : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
  {F : (Fin k → M) → (Fin m → N) → (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
  {F' : (Fin k' → M) → (Fin m' → N) →
    (Fin (k' * (n + 1) + m' * n) → ConfigurationVector n k' m') → ℂ}

/-- The integrals with a weight at one point, for weights that live in a compact part of the
interior. -/
theorem configurationIntegral_eq_of_local_of_closed
    (hF : IsConfigurationIntegrable oM oN F) (hF' : IsConfigurationIntegrable oM oN F')
    (v : Fin k) (v' : Fin k') (s : ℂ) {K : Set M} (hK : IsClosed K)
    (h : ∀ c ∈ K, ∃ U ∈ 𝓝 c, ∀ χ : M → ℝ, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ →
      (∀ x ∉ U, χ x = 0) →
        configurationIntegral oM oN (fun x y w => (χ (x v) : ℂ) * F x y w) =
          s * configurationIntegral oM oN fun x y w => (χ (x v') : ℂ) * F' x y w)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ φ) (hφK : ∀ x ∉ K, φ x = 0) :
    configurationIntegral oM oN (fun x y w => (φ (x v) : ℂ) * F x y w) =
      s * configurationIntegral oM oN fun x y w => (φ (x v') : ℂ) * F' x y w := by
  choose! U hU hχ using h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ (n + 1)) hK
    (fun c : K => interior (U c)) (fun c => isOpen_interior) fun c hc =>
      mem_iUnion.2 ⟨⟨c, hc⟩, mem_interior_iff_mem_nhds.2 (hU c hc)⟩
  set S := ρ.locallyFinite.finite_nonempty_of_compact.toFinset
  have hsum : ∀ x, ∑ c ∈ S, ρ c x * φ x = φ x := fun x => by
    by_cases hx : x ∈ K
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset, ρ.sum_eq_one hx, one_mul]
      exact fun c hc => (Set.Finite.mem_toFinset _).2 ⟨x, hc⟩
    · simp [hφK x hx]
  have hsmooth : ∀ c, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ fun x => ρ c x * φ x := fun c =>
    (ρ c).contMDiff.mul hφ
  have hexpand : ∀ {k m : ℕ} {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ},
      IsConfigurationIntegrable oM oN F → ∀ v : Fin k,
        configurationIntegral oM oN (fun x y w => (φ (x v) : ℂ) * F x y w) =
          ∑ c ∈ S, configurationIntegral oM oN
            fun x y w => ((ρ c (x v) * φ (x v) : ℝ) : ℂ) * F x y w := fun {k m F} hF v => by
    rw [← (configurationIntegral_finsetSum S (fun c x y w =>
      ((ρ c (x v) * φ (x v) : ℝ) : ℂ) * F x y w) fun c _ => hF.mul_continuous
        (χ := fun z => ρ c (z.1 v) * φ (z.1 v)) ((hsmooth c).continuous.comp
          ((continuous_apply v).comp continuous_fst))).2]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
  rw [hexpand hF v, hexpand hF' v', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => hχ c c.2 _ (hsmooth c) fun x hx => ?_
  rw [notMem_support.1 fun h => hx (interior_subset (hρ c (subset_tsupport _ h))), zero_mul]

/-- **Comparing integrals locally.** -/
theorem configurationIntegral_eq_of_local
    (hF : IsConfigurationIntegrable oM oN F) (hF' : IsConfigurationIntegrable oM oN F')
    (v : Fin k) (v' : Fin k') (s : ℂ)
    (h : ∀ c : M, (𝓡∂ (n + 1)).IsInteriorPoint c → ∃ U ∈ 𝓝 c, ∀ χ : M → ℝ,
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ χ → (∀ x ∉ U, χ x = 0) →
        configurationIntegral oM oN (fun x y w => (χ (x v) : ℂ) * F x y w) =
          s * configurationIntegral oM oN fun x y w => (χ (x v') : ℂ) * F' x y w) :
    configurationIntegral oM oN F = s * configurationIntegral oM oN F' := by
  obtain ⟨f, hsupp, hf, hf0⟩ := ((𝓡∂ (n + 1)).isOpen_interior (M := M) (n := ∞)
    (by simp)).exists_contMDiff_support_eq (𝓡∂ (n + 1)) (n := ⊤)
  have hφ : ∀ ε, ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ fun x => faceCutoff ε (f x) := fun ε =>
    (contDiff_faceCutoff ε).contMDiff.comp hf
  have hlim : ∀ {x : M}, (𝓡∂ (n + 1)).IsInteriorPoint x →
      Tendsto (fun ε => faceCutoff ε (f x)) (𝓝[>] 0) (𝓝 1) := fun {x} hx =>
    tendsto_faceCutoff ((hf0 x).lt_of_ne' (by rwa [← mem_support, hsupp]))
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      configurationIntegral oM oN (fun x y w => (faceCutoff ε (f (x v)) : ℂ) * F x y w) =
        s * configurationIntegral oM oN fun x y w => (faceCutoff ε (f (x v')) : ℂ) * F' x y w := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine configurationIntegral_eq_of_local_of_closed hF hF' v v' s
      (isClosed_le continuous_const hf.continuous : IsClosed {x | ε ^ 2 ≤ f x})
      (fun c hc => h c ?_) (hφ ε) fun x hx => faceCutoff_eq_zero ?_
    · have hc' : c ∈ support f := ((pow_pos hε 2).trans_le hc).ne'
      rwa [hsupp] at hc'
    · exact (div_le_one (pow_pos hε 2)).2 (not_le.1 hx).le
  have h1 := tendsto_configurationIntegral_mul hF (l := 𝓝[>] (0 : ℝ))
    (χ := fun ε z => faceCutoff ε (f (z.1 v))) (χ₀ := fun _ => 1)
    (.of_forall fun ε => (hφ ε).continuous.comp ((continuous_apply v).comp continuous_fst))
    (.of_forall fun ε z => abs_faceCutoff_le ε _) fun x y _ _ hx => hlim (hx v)
  have h2 := tendsto_configurationIntegral_mul hF' (l := 𝓝[>] (0 : ℝ))
    (χ := fun ε z => faceCutoff ε (f (z.1 v'))) (χ₀ := fun _ => 1)
    (.of_forall fun ε => (hφ ε).continuous.comp ((continuous_apply v').comp continuous_fst))
    (.of_forall fun ε z => abs_faceCutoff_le ε _) fun x y _ _ hx => hlim (hx v')
  have h3 := tendsto_nhds_unique (h1.congr' heq) (h2.const_mul s)
  simpa using h3

end BVBFV
