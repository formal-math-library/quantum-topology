/-
Motions of a surface act smoothly on its symmetric products, off the tuples with repeated points.
-/
import Canon.Lemmas.FurtherTheory.SymmetricProduct.TotallyRealTori
import Canon.Lemmas.FloerAnalysis.CPT.LocalSection
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftDiffeo

/-!
# Motions of unordered tuples

A smooth family of motions of a Riemann surface in a holomorphic chart moves the points of the
unordered tuples.  If the motions are cut off near the tuples with a repeated point, the maps of
the symmetric product so obtained depend smoothly on the parameter and the tuple.

## Main results

* `FloerAnalysis.GenericCurves.contMDiffAt_shift`: the motions of points.
* `FloerAnalysis.GenericCurves.contMDiffOn_map_shift`: the motions of unordered tuples.
-/

open Metric Set SymmetricProductSpace
open scoped Manifold ContDiff NNReal

namespace FloerAnalysis.GenericCurves

/-- A small motion with support in a set keeps the set. -/
theorem add_mem_of_lipschitzWith {h : ℂ → ℂ} (hL : LipschitzWith (1 / 2) h) {T : Set ℂ}
    (h0 : ∀ z ∉ T, h z = 0) {z : ℂ} (hz : z ∈ T) : z + h z ∈ T := by
  by_contra hw
  have h1 := hL.dist_le_mul (z + h z) z
  rw [h0 _ hw, dist_zero_left, dist_self_add_left] at h1
  have h2 : h z = 0 := norm_le_zero_iff.1 (by norm_num at h1; linarith)
  exact hw (by rwa [h2, add_zero])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {φ : OpenPartialHomeomorph S ℂ}

section Family

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {n₀ : N}

/-- Points moved in a holomorphic chart depend smoothly on a parameter, if the motions and the
points do. -/
theorem contMDiffAt_shift (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {h : N → ℂ → ℂ}
    (hh : ContMDiff (J.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun a : N × ℂ => h a.1 a.2) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ φ.target) (h0 : ∀ n, ∀ z ∉ K, h n z = 0)
    (hmem : ∀ z ∈ φ.target, z + h n₀ z ∈ φ.target) {g : N → S}
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g n₀) :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun n => shift φ (h n) (g n)) n₀ := by
  have hreal := mem_maximalAtlas_real hφ
  by_cases hp : g n₀ ∈ φ.source
  · have h1 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun n => φ (g n)) n₀ :=
      (contMDiffAt_of_mem_maximalAtlas hreal hp).comp n₀ hg
    have h2 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun n => φ (g n) + h n (φ (g n))) n₀ :=
      h1.add ((hh _).comp n₀ (contMDiffAt_id.prodMk h1))
    refine ((contMDiffAt_symm_of_mem_maximalAtlas hreal (hmem _ (φ.map_source hp))).comp n₀
      h2).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually (φ.open_source.mem_nhds hp)] with n hn
    exact if_pos hn
  · have hcl : IsClosed (φ.symm '' K) :=
      (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually (hcl.isOpen_compl.mem_nhds fun ⟨z, hz, hzp⟩ =>
      hp (hzp ▸ φ.map_target (hKt hz)))] with n hn
    by_cases hs : g n ∈ φ.source
    · rw [shift, if_pos hs, h0 n _ fun hz => hn ⟨_, hz, φ.left_inv hs⟩, add_zero, φ.left_inv hs]
    · exact if_neg hs

/-- A map into a symmetric product with smooth entries is smooth. -/
theorem contMDiffAt_mk [Nonempty S] {d : ℕ} {g : N → Fin d → S}
    (hg : ∀ k, ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun n => g n k) n₀) :
    ContMDiffAt J 𝓘(ℝ, Fin d → ℂ) ∞ (fun n => (mk (g n) : SymmetricProductSpace S d)) n₀ := by
  refine (contMDiff_mk_real _).comp n₀ (contMDiffAt_iff_target.2
    ⟨continuousAt_pi.2 fun k => (hg k).continuousAt, contMDiffAt_pi_space.2 fun k => ?_⟩)
  exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := g n₀ k)).comp n₀ (hg k)

end Family

/-- **Motions of unordered tuples.**  Small motions of a surface in a holomorphic chart, cut off
near the tuples with a repeated point, act on the symmetric product smoothly in the tuple and in
the parameter of the motions. -/
theorem contMDiffOn_map_shift [Nonempty S] {d : ℕ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {κ : SymmetricProductSpace S d → ℝ}
    (hκ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ κ) (hκ1 : ∀ s, κ s ∈ Icc (0 : ℝ) 1)
    (hκd : ∀ s ∈ tsupport κ, (points s).Nodup) {Λ : ℂ → P →L[ℝ] ℂ} (hΛ : ContDiff ℝ ∞ Λ)
    (hc : HasCompactSupport Λ) (hs : tsupport Λ ⊆ φ.target) (hd : ∀ z, ‖fderiv ℝ Λ z‖ ≤ 1 / 2) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : P × SymmetricProductSpace S d =>
        SymmetricProductSpace.map (shift φ fun z => κ a.2 * Λ z a.1) a.2) (ball 0 1 ×ˢ univ) := by
  rintro ⟨c, s⟩ ⟨hcb, -⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hκs : s ∈ tsupport κ
  · obtain ⟨p, rfl⟩ := mk_surjective s
    obtain ⟨W, σ, hW, hpW, -, hσs, hσ, -⟩ := exists_localSection (nodup_points_mk.1 (hκd _ hκs))
    let h : P × SymmetricProductSpace S d → ℂ → ℂ := fun a z => κ a.2 * Λ z a.1
    have hL : LipschitzWith (1 / 2) (h (c, mk p)) := by
      have hΛL : LipschitzWith (1 / 2 : ℝ≥0) Λ :=
        lipschitzWith_of_nnnorm_fderiv_le (hΛ.differentiable (by simp)) fun z => hd z
      refine LipschitzWith.of_dist_le_mul fun z w => ?_
      have h1 := hΛL.dist_le_mul z w
      rw [mem_ball_zero_iff] at hcb
      calc dist (h (c, mk p) z) (h (c, mk p) w) = κ (mk p) * ‖(Λ z - Λ w) c‖ := by
            rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hκ1 _).1, sub_apply]
        _ ≤ 1 * (‖Λ z - Λ w‖ * 1) := mul_le_mul (hκ1 _).2 (((Λ z - Λ w).le_opNorm c).trans
            (mul_le_mul_of_nonneg_left hcb.le (norm_nonneg _))) (norm_nonneg _) zero_le_one
        _ ≤ _ := by rwa [one_mul, mul_one, ← dist_eq_norm]
    have hh : ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        fun a : (P × SymmetricProductSpace S d) × ℂ => h a.1 a.2 := by
      simp only [h, ← Complex.real_smul]
      exact (hκ.comp (contMDiff_snd.comp contMDiff_fst)).smul
        ((hΛ.contMDiff.comp contMDiff_snd).clm_apply (contMDiff_fst.comp contMDiff_fst))
    have hslot := fun k => contMDiffAt_shift (n₀ := (c, mk p)) (J := 𝓘(ℝ, P).prod 𝓘(ℝ, Fin d → ℂ))
      (g := fun a : P × SymmetricProductSpace S d => σ a.2 k) hφ hh hc hs
      (fun a z hz => by simp [h, image_eq_zero_of_notMem_tsupport hz])
      (fun z hz => add_mem_of_lipschitzWith hL (fun w hw => by
        simp [h, image_eq_zero_of_notMem_tsupport fun hw' => hw (hs hw')]) hz)
      (ContMDiffAt.comp (g := fun x => σ x k) (c, mk p) ((hσs k).contMDiffAt (hW.mem_nhds hpW))
        contMDiffAt_snd)
    refine (contMDiffAt_mk hslot).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (hW.mem_nhds hpW)] with a ha
    exact (congrArg (SymmetricProductSpace.map _) (hσ _ ha).1.symm).trans (map_mk _ _)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually
      ((isClosed_tsupport κ).isOpen_compl.mem_nhds hκs)] with a ha
    refine (map_congr fun x _ => ?_).trans (map_id' a.2)
    by_cases hx : x ∈ φ.source
    · simp [shift, hx, image_eq_zero_of_notMem_tsupport ha]
    · exact if_neg hx

end FloerAnalysis.GenericCurves
