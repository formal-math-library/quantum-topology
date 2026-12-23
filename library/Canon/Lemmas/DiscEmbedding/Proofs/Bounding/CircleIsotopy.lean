import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Approximation
import Canon.Lemmas.Manifold.CircleExp

/-!
# Homotopic circles in manifolds of dimension at least four

In a manifold without boundary of dimension at least four, compact or not, a homotopy of embedded
circles inside an open set is followed by a diffeomorphism with compact support in that set.

## Main results

* `DiscEmbedding.exists_diffeomorph_of_homotopy`: the diffeomorphism.
-/

open Set Function Filter Topology
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

omit [IsManifold (𝓡 n) ∞ N] in
/-- A regular closed curve has injective differential. -/
theorem injective_mfderiv_of_isEmbeddedLoop {c : Circle → N} (hce : IsEmbeddedLoop (𝓡 n) c)
    (hc : ContMDiff (𝓡 1) (𝓡 n) ∞ c) (θ : Circle) : Injective (mfderiv (𝓡 1) (𝓡 n) c θ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = θ := ⟨_, Circle.exp_arg θ⟩
  have hexp := Manifold.isLocalDiffeomorph_circleExp (n := ∞) s
  have h : mfderiv 𝓘(ℝ) (𝓡 n) (fun u => c (Circle.exp u)) s =
      (mfderiv (𝓡 1) (𝓡 n) c (Circle.exp s)).comp (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp s) :=
    mfderiv_comp s (hc.mdifferentiableAt (by simp))
      (hexp.contMDiffAt.mdifferentiableAt (by simp))
  intro x y hxy
  obtain ⟨x', rfl⟩ := ((hexp.mfderivToContinuousLinearEquiv (by simp)).surjective) x
  obtain ⟨y', rfl⟩ := ((hexp.mfderivToContinuousLinearEquiv (by simp)).surjective) y
  refine congrArg _ (hce.2 s ?_)
  rw [h]
  exact hxy

/-- **Homotopic circles are carried to each other** by a diffeomorphism with compact support in an
open set which holds the homotopy. -/
theorem exists_diffeomorph_of_homotopy [T2Space N] [SigmaCompactSpace N] (hn : 3 < n)
    {c₀ c₁ : C(Circle, N)} (h₀ : ContMDiff (𝓡 1) (𝓡 n) ∞ c₀)
    (h₁ : ContMDiff (𝓡 1) (𝓡 n) ∞ c₁) (he₀ : IsEmbeddedLoop (𝓡 n) c₀)
    (he₁ : IsEmbeddedLoop (𝓡 n) c₁) (H : c₀.Homotopy c₁) {U : Set N} (hU : IsOpen U)
    (hHU : ∀ x, H x ∈ U) :
    ∃ (Φ : N ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (C : Set N), IsCompact C ∧ C ⊆ U ∧ (∀ y ∉ C, Φ y = y) ∧
      ∀ θ, Φ (c₀ θ) = c₁ θ := by
  let F : ℝ × Circle → N := fun p => H (projIcc 0 1 zero_le_one p.1, p.2)
  have hF : Continuous F := H.continuous.comp
    ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hlow : ∀ t ≤ (0 : ℝ), ∀ θ, F (t, θ) = c₀ θ := fun t ht θ => by
    show H (_, θ) = _
    rw [projIcc_of_le_left zero_le_one ht]
    exact H.apply_zero θ
  have hhigh : ∀ t, (1 : ℝ) ≤ t → ∀ θ, F (t, θ) = c₁ θ := fun t ht θ => by
    show H (_, θ) = _
    rw [projIcc_of_right_le zero_le_one ht]
    exact H.apply_one θ
  obtain ⟨G, hG, hFG, hGU, hGemb⟩ := exists_isEmbeddedLoop_family_of_isCompact hn hF
    (isCompact_range H.continuous) (fun p => mem_range_self _)
    (show (-1 : ℝ) < 0 by norm_num) (show (1 : ℝ) < 2 by norm_num)
    (fun p hp => by
      refine ContMDiffAt.contMDiffWithinAt ?_
      rcases not_and_or.1 hp.1 with h | h
      · refine (h₀.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually
          (Iio_mem_nhds (not_le.1 h))] with q hq
        exact hlow q.1 hq.le q.2
      · refine (h₁.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [continuous_fst.continuousAt.eventually
          (Ioi_mem_nhds (not_le.1 h))] with q hq
        exact hhigh q.1 hq.le q.2)
    (fun t ht => by
      rcases not_and_or.1 ht with h | h
      · rw [show (fun θ => F (t, θ)) = c₀ from funext (hlow t (not_lt.1 h))]
        exact he₀
      · rw [show (fun θ => F (t, θ)) = c₁ from funext (hhigh t (not_lt.1 h))]
        exact he₁)
    hU fun p => hHU _
  let G' : ℝ × Circle → N := fun p => G (3 * p.1 - 1, p.2)
  have hG' : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G' := hG.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp contMDiff_fst
      |>.prodMk contMDiff_snd)
  obtain ⟨Φ, σ, hΦ, -, -, ⟨C, hC, hCU, hfix⟩, -, hσ0, hσ1, -, htrack⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (E := EuclideanSpace ℝ (Fin n)) (F := G')
      isOpen_univ hG'.contMDiffOn isCompact_univ Subset.rfl
      (fun t _ => (hGemb (3 * t - 1)).1.injOn)
      (fun t _ θ _ => injective_mfderiv_of_isEmbeddedLoop (c := fun θ => G' (t, θ))
        (hGemb (3 * t - 1))
        (hG'.comp (contMDiff_const.prodMk contMDiff_id)) θ)
      hU fun t _ θ _ => hGU _
  refine ⟨Φ 1, C, hC, hCU, hfix 1, fun θ => ?_⟩
  have h0 : G' (0, θ) = c₀ θ := by
    show G (3 * 0 - 1, θ) = _
    rw [hFG.apply_eq (show (3 * (0 : ℝ) - 1) ∉ Ioo (-1 : ℝ) 2 by norm_num),
      hlow _ (by norm_num)]
  have h1 : G' (1, θ) = c₁ θ := by
    show G (3 * 1 - 1, θ) = _
    rw [hFG.apply_eq (show (3 * (1 : ℝ) - 1) ∉ Ioo (-1 : ℝ) 2 by norm_num),
      hhigh _ (by norm_num)]
  rw [← h0, htrack 1 θ trivial, hσ1, h1]

end DiscEmbedding
