/-
Pointwise limits of functionals with supports in one compact set.
-/
import Canon.Lemmas.Analysis.SmoothDualOrder
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# Limits of functionals

A sequence of functionals with supports in one compact set which converges on each smooth array has
as limit a functional with support in that set.

## Main results

* `BVTheory.exists_isDistribution_of_tendsto`: the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ}

/-- **The limit of a pointwise convergent sequence** of functionals with supports in one compact
set is a functional with support in that set. -/
theorem exists_isDistribution_of_tendsto {G : ℕ → Functional E k} (hG : ∀ j, IsDistribution (G j))
    {K : Set (Fin k → M)} (hK : IsCompact K) (hGK : ∀ j, distSupport (G j) ⊆ K)
    (hlim : ∀ s, IsSmoothKernel s → ∃ l, Tendsto (fun j => G j s) atTop (𝓝 l)) :
    ∃ F : Functional E k, IsDistribution F ∧ distSupport F ⊆ K ∧
      ∀ s, IsSmoothKernel s → Tendsto (fun j => G j s) atTop (𝓝 (F s)) := by
  classical
  let F : Functional E k := fun s => if h : IsSmoothKernel s then (hlim s h).choose else 0
  have hFlim : ∀ s, IsSmoothKernel s → Tendsto (fun j => G j s) atTop (𝓝 (F s)) := fun s hs => by
    simp only [F, dif_pos hs]
    exact (hlim s hs).choose_spec
  have hGc : ∀ j, IsCompact (distSupport (G j)) :=
    fun j => hK.of_isClosed_subset (isClosed_distSupport _) (hGK j)
  have hadm : ∀ j {s}, IsSmoothKernel s → IsAdmissible (G j) s :=
    fun j _ hs => (isAdmissible_iff (hGc j)).2 hs
  have huniq : ∀ {s l}, IsSmoothKernel s → Tendsto (fun j => G j s) atTop (𝓝 l) → F s = l :=
    fun hs h => tendsto_nhds_unique (hFlim _ hs) h
  have hfam : ∀ (m : ℕ) (σ : EuclideanSpace ℝ (Fin m) → Kernel E k),
      ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
          (fun q : EuclideanSpace ℝ (Fin m) × (Fin k → M) => σ q.1 q.2) →
        ContDiff ℝ ∞ fun t => F (σ t) := by
    intro m σ hσ
    have hσs : ∀ t, IsSmoothKernel (σ t) :=
      fun t => hσ.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨κ, hκ, hκc, -, hκ1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ K)
    choose e g χ he hg hχ hχ1 hinv using fun x => exists_pow_coordinates n (M := M) (k := k) x
    obtain ⟨T, ψ, -, hψ, O, hO, hKO, hsum⟩ :=
      exists_cutoffs hK χ (fun p _ => hχ p) fun p _ => hχ1 p
    let φ : (Fin k → M) → (Fin k → M) → ℝ := fun p x => κ x * ψ p x
    have hφ : ∀ p ∈ T, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (φ p) := fun p hp => hκ.mul (hψ p hp).1
    have hφinv : ∀ p ∈ T, ∀ x, φ p x ≠ 0 → g p (e p x) = x := fun p hp x hx =>
      hinv p x ((hψ p hp).2.1 (subset_tsupport _ (right_ne_zero_of_mul hx)))
    let w : (Fin k → M) → (Fin k → Fin E.size) → EuclideanSpace ℝ (Fin m) ×
        (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun p α q => σ q.1 (g p q.2) α
    have hw : ∀ p α, ContDiff ℝ ∞ (w p α) := fun p α => contMDiff_iff_contDiff.1
      ((contMDiff_pi_space.1 hσ α).comp
        (contDiff_fst.contMDiff.prodMk ((hg p).comp contDiff_snd.contMDiff)))
    have hwt : ∀ p t α, ContDiff ℝ ∞ fun a => w p α (t, a) :=
      fun p t α => (hw p α).comp (contDiff_const.prodMk contDiff_id)
    have hdec : ∀ j t, G j (σ t) =
        ∑ p ∈ T, ∑ α, localDual (G j) (φ p) (e p) α fun a => w p α (t, a) := fun j t => by
      rw [show G j (σ t) = G j (∑ p ∈ T, φ p • σ t) from ?_]
      · rw [(hG j).map_sum (hGc j) T fun p hp => (hσs t).mul_fun (hφ p hp)]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [sum_localDual (hG j) (hGc j) (hφ p hp) (he p) (hwt p t)]
        refine congrArg (G j) (funext fun x => funext fun α => ?_)
        by_cases hx : φ p x = 0
        · simp [hx]
        · simp [w, hφinv p hp x hx]
      refine (hG j).apply_congr (hGc j) (hσs t)
        (isSmoothKernel_sum T fun p hp => (hσs t).mul_fun (hφ p hp)) fun x hx => ?_
      filter_upwards [hκ1 x (hGK j hx), hO.mem_nhds (hKO (hGK j hx))] with y hy hyO
      funext α
      simp [φ, Finset.sum_apply, ← Finset.sum_mul, hy, hsum y hyO]
    have hLdual : ∀ p ∈ T, ∀ α, SmoothFamily.IsSmoothDual (localDual F (φ p) (e p) α) := by
      intro p hp α
      obtain ⟨θ, hθ, hθc, -, hθ1⟩ := exists_pow_cutoff (n := n) (M := EuclideanSpace ℝ (Fin n))
        ((hκc.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_mul_subset_left (f := κ) (g := ψ p))).image (he p).continuous)
        isOpen_univ (subset_univ _)
      refine SmoothFamily.isSmoothDual_of_tendsto (G := fun j => localDual (G j) (φ p) (e p) α)
        (fun j => isSmoothDual_localDual (hG j) (hGc j) (hφ p hp) (he p) α)
        (contMDiff_pow_iff_contDiff.1 hθ) hθc (fun j h _ => ?_)
        fun h hh => hFlim _ (isSmoothKernel_component (hφ p hp) (he p) hh α)
      refine congrArg (G j) (funext fun x => funext fun α' => ?_)
      by_cases hx : φ p x = 0
      · simp [hx]
      · have h1 : θ (e p x) = 1 := (hθ1 _ ⟨x, subset_tsupport _ hx, rfl⟩).eq_of_nhds
        simp [h1]
    have hFdec : (fun t => F (σ t)) =
        fun t => ∑ p ∈ T, ∑ α, localDual F (φ p) (e p) α fun a => w p α (t, a) := funext fun t =>
      huniq (hσs t) ((tendsto_finsetSum T fun p hp => tendsto_finsetSum Finset.univ fun α _ =>
        hFlim _ (isSmoothKernel_component (hφ p hp) (he p) (hwt p t α) α)).congr
          fun j => (hdec j t).symm)
    rw [hFdec]
    exact ContDiff.sum fun p hp => ContDiff.sum fun α _ => (hLdual p hp α).contDiff_family m _ (hw p α)
  obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := F) hK
    (fun s t hs ht => huniq (hs.add ht) (((hFlim s hs).add (hFlim t ht)).congr
      fun j => ((hG j).map_add s t (hadm j hs) (hadm j ht)).symm))
    (fun c s hs => huniq (hs.const_smul c) (((hFlim s hs).const_mul c).congr
      fun j => ((hG j).map_smul c s (hadm j hs)).symm))
    (fun s hs => dif_neg hs)
    (fun φ hφ h1 s hs => huniq (hs.mul_fun hφ) ((hFlim s hs).congr
      fun j => ((hG j).apply_mul_fun (hGc j) hφ (fun x hx => h1 x (hGK j hx)) hs).symm))
    (fun s hs => huniq hs.projectKernel ((hFlim s hs).congr
      fun j => ((hG j).apply_projectKernel s (hadm j hs)).symm))
    hfam
  exact ⟨F, h1, h2, hFlim⟩

end BVTheory
