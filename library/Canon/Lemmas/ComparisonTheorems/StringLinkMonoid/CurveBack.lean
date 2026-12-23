/-
Families of diffeomorphisms of a manifold that carry the points of moving curves back.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.Relative.Ambient.Implant

/-!
# Carrying moving points back

Let finitely many smooth curves `σ i` in a manifold `S` pass, at the time `0`, through different
interior points `σ i 0`.  There is a smooth family of diffeomorphisms `F (t, ·)` of `S` that is the
identity at the time `0` and carries each point `σ i t` back to `σ i 0` for small times `t`.  The
curves may also begin or end at the time `0`.

## Main result

* `ComparisonTheorems.StringLinkMonoid.exists_back`
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.StringLinkMonoid

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {n : ℕ}

/-- A family of diffeomorphisms supported in a ball carries the points of a curve, for small times,
back to the place where the curve starts. -/
theorem exists_isSupportedFamily_back {c : ℝ → E} (hc : ContDiff ℝ ∞ c)
    {R : ℝ} (hR : 0 < R) : ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily (Metric.ball (c 0) R) Θ ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Θ t (c t) = c 0 := by
  let χ : ContDiffBump (c 0) := ⟨R / 3, R / 2, by positivity, by linarith⟩
  obtain ⟨δ, hδ, h⟩ := Manifold.exists_forall_isSupportedFamily_add (P := E)
    (O := Metric.ball (c 0) R) (G := fun b y => χ y • b)
    ((χ.contDiff.comp contDiff_snd).smul contDiff_fst) (fun y => smul_zero _)
    (isCompact_closedBall (c 0) (R / 2)) (Metric.closedBall_subset_ball (half_lt_self hR))
    fun b y hy => by rw [χ.zero_of_le_dist (not_le.1 hy).le, zero_smul]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuous.continuousAt.eventually (Metric.ball_mem_nhds (c 0) hδ))
  let b : ContDiffBump (0 : ℝ) := ⟨η / 3, η / 2, by positivity, by linarith⟩
  have hb : ∀ t, dist (b t * t) 0 < η := fun t => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg b.nonneg]
    by_cases ht : |t| < η / 2
    · exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by linarith)
    · rw [b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.1 ht), zero_mul]
      exact hη
  have hΞ := h (fun t => c (b t * t) - c 0)
    ((hc.comp (b.contDiff.mul contDiff_id)).sub contDiff_const) (by simp) fun t => by
      rw [← dist_eq_norm]
      exact hball (hb t)
  obtain ⟨Θ, hΘ, hinv⟩ := hΞ.exists_inverse
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < η / 3 by positivity)] with t ht
  have h1 := (hinv t (c 0)).1
  rwa [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le), one_smul,
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall ht), one_mul, add_sub_cancel] at h1

/-- Near the time `0` a smooth curve in a manifold, read in a chart, is part of a smooth curve that
is defined at all times. -/
theorem exists_contDiff_extChartAt [IsManifold I ∞ S] {σ : ℝ → S} {a b : ℝ} (hab : a < b)
    (h0 : 0 ∈ Icc a b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ (Icc a b)) : ∃ c : ℝ → E, ContDiff ℝ ∞ c ∧
      ∀ᶠ t in 𝓝[Icc a b] 0, σ t ∈ (extChartAt I (σ 0)).source ∧ c t = extChartAt I (σ 0) (σ t) := by
  set κ := extChartAt I (σ 0) with hκ
  obtain ⟨η, hη, h⟩ := Metric.mem_nhdsWithin_iff.1
    ((hσ 0 h0).continuousWithinAt (extChartAt_source_mem_nhds (I := I) (σ 0)))
  set a' := max a (-(η / 2)) with ha'
  set b' := min b (η / 2) with hb'
  have hab' : a' < b' := by
    rw [ha', hb', max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [h0.1]⟩, by linarith [h0.2], by linarith⟩
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsrc : ∀ t ∈ Icc a' b', σ t ∈ κ.source := fun t ht => h ⟨by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2, le_max_right a (-(η / 2)), min_le_right b (η / 2)],
    hsub ht⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t => κ (σ t)) (Icc a' b') := fun t ht =>
    (contMDiffAt_extChartAt' (by simpa only [κ, extChartAt_source] using hsrc t ht))
      |>.comp_contMDiffWithinAt t ((hσ t (hsub ht)).mono hsub)
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := PUnit.{u + 1}) (V := E) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ hab' (f := fun z => κ (σ z.2))
    ((contMDiffOn_iff_contDiffOn.1 h1).comp contDiff_snd.contDiffOn fun z hz => hz.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  refine ⟨fun t => g (PUnit.unit, t), hg.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  have h2 : Icc a' b' ∈ 𝓝[Icc a b] 0 := by
    refine mem_of_superset (inter_mem_nhdsWithin _ (Icc_mem_nhds (show -(η / 2) < 0 by linarith)
      (half_pos hη))) fun t ht => ⟨max_le ht.1.1 ht.2.1, le_min ht.1.2 ht.2.2⟩
  filter_upwards [h2] with t ht
  exact ⟨hsrc t ht, hgf PUnit.unit trivial t ht⟩

/-- A family of diffeomorphisms of a manifold that moves only points near an interior point `σ 0`
carries the points of the curve `σ`, for small times, back to `σ 0`. -/
theorem exists_back_at [T2Space S] [IsManifold I ∞ S] {σ : ℝ → S}
    {a b : ℝ} (hab : a < b) (h0 : 0 ∈ Icc a b) (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ (Icc a b))
    (hint : σ 0 ∈ I.interior S) {N : Set S} (hN : N ∈ 𝓝 (σ 0)) :
    ∃ F F' : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F' ∧
      (∀ t y, F' (t, F (t, y)) = y ∧ F (t, F' (t, y)) = y) ∧ (∀ y, F (0, y) = y) ∧
      (∀ t, ∀ y ∉ N, F (t, y) = y) ∧ ∀ᶠ t in 𝓝[Icc a b] 0, F (t, σ t) = σ 0 := by
  classical
  set κ := extChartAt I (σ 0) with hκ
  obtain ⟨c, hc, hcσ⟩ := exists_contDiff_extChartAt hab h0 hσ
  have hc0 : c 0 = κ (σ 0) := (hcσ.self_of_nhdsWithin h0).2
  have h1 : (κ.target ∩ interior (range I)) ∩ κ.symm ⁻¹' N ∈ 𝓝 (c 0) := by
    have h2 := isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hint)
    rw [hc0]
    refine inter_mem (mem_of_superset h2 fun y hy => ⟨interior_subset hy,
      interior_mono (extChartAt_target_subset_range (σ 0)) hy⟩) ?_
    exact (continuousAt_extChartAt_symm (σ 0)).preimage_mem_nhds (by rwa [extChartAt_to_inv])
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨Θ, hΘ, hΘc⟩ := exists_isSupportedFamily_back hc hR
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfix : ∀ {Ξ : ℝ → E → E}, Manifold.IsSupportedFamily (Metric.ball (c 0) R) Ξ →
      ∀ t, ∀ y ∈ frontier (range I), Ξ t y = y := fun hΞ t y hy =>
    hΞ.eq_of_notMem t fun h => hy.2 (hball h).1.2
  have hO : Metric.ball (c 0) R ∩ range I ⊆ κ.target := fun y hy => (hball hy.1).1.1
  have hcomp : ∀ {Ξ Ξ' : ℝ → E → E}, Manifold.IsSupportedFamily (Metric.ball (c 0) R) Ξ →
      (∀ t y, Ξ' t (Ξ t y) = y) → ∀ t (y : S),
        (if (if y ∈ κ.source then κ.symm (Ξ t (κ y)) else y) ∈ κ.source then
          κ.symm (Ξ' t (κ (if y ∈ κ.source then κ.symm (Ξ t (κ y)) else y)))
        else (if y ∈ κ.source then κ.symm (Ξ t (κ y)) else y)) = y := by
    intro Ξ Ξ' hΞ hl t y
    by_cases hy : y ∈ κ.source
    · have h2 : Ξ t (κ y) ∈ κ.target := by
        by_cases h : κ y ∈ Metric.ball (c 0) R
        · exact (hball (hΞ.mapsTo t h)).1.1
        · rw [hΞ.eq_of_notMem t h]
          exact κ.map_source hy
      rw [if_pos hy, if_pos (κ.map_target h2), κ.right_inv h2, hl, κ.left_inv hy]
    · rw [if_neg hy, if_neg hy]
  refine ⟨_, _, Skein.contMDiff_extChartAt_implant (σ 0) hΘ hO (hfix hΘ),
    Skein.contMDiff_extChartAt_implant (σ 0) hΘ' hO (hfix hΘ'), fun t y =>
      ⟨hcomp hΘ (fun t y => (hinv t y).1) t y, hcomp hΘ' (fun t y => (hinv t y).2) t y⟩,
    fun y => ?_, fun t y hy => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [hΘ.2.1, κ.left_inv h]
    · rfl
  · dsimp only
    split_ifs with h
    · rw [hΘ.eq_of_notMem t fun h2 => hy ?_, κ.left_inv h]
      have := (hball h2).2
      rwa [mem_preimage, κ.left_inv h] at this
    · rfl
  · filter_upwards [hcσ, hΘc.filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [if_pos ht.1, ← ht.2, ht', hc0]
    exact κ.left_inv (mem_extChartAt_source (σ 0))

/-- A family of diffeomorphisms of a manifold carries the points of finitely many curves through
different interior points, for small times, back to these points. -/
theorem exists_back [T2Space S] [IsManifold I ∞ S] {σ : Fin n → ℝ → S}
    {a b : ℝ} (hab : a < b) (h0 : 0 ∈ Icc a b) (hσ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ i) (Icc a b))
    (hint : ∀ i, σ i 0 ∈ I.interior S) (hinj : Function.Injective fun i => σ i 0) :
    ∃ F F' : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F' ∧
      (∀ t y, F' (t, F (t, y)) = y ∧ F (t, F' (t, y)) = y) ∧ (∀ y, F (0, y) = y) ∧
      ∀ᶠ t in 𝓝[Icc a b] 0, ∀ i, F (t, σ i t) = σ i 0 := by
  classical
  obtain ⟨D, hD, hDd⟩ := (finite_range fun i => σ i 0).t2_separation
  have hdis : ∀ i j, i ≠ j → ∀ y ∈ D (σ i 0), y ∉ D (σ j 0) := fun i j hij y hy =>
    (hDd (mem_range_self i) (mem_range_self j) (hinj.ne hij)).notMem_of_mem_left hy
  have key : ∀ s : Finset (Fin n), ∃ F F' : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F' ∧
      (∀ t y, F' (t, F (t, y)) = y ∧ F (t, F' (t, y)) = y) ∧ (∀ y, F (0, y) = y) ∧
      (∀ t y, (∀ i ∈ s, y ∉ D (σ i 0)) → F (t, y) = y) ∧
      ∀ i ∈ s, ∀ᶠ t in 𝓝[Icc a b] 0, F (t, σ i t) = σ i 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Prod.snd, Prod.snd, contMDiff_snd, contMDiff_snd, fun _ _ => ⟨rfl, rfl⟩,
        fun _ => rfl, fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert i₀ s hi₀ ih =>
      obtain ⟨F, F', hF, hF', hinv, hF0, hFD, hFσ⟩ := ih
      obtain ⟨G, G', hG, hG', ginv, hG0, hGD, hGσ⟩ :=
        exists_back_at hab h0 (hσ i₀) (hint i₀) ((hD _).2.mem_nhds (hD (σ i₀ 0)).1)
      refine ⟨fun z => F (z.1, G z), fun z => G' (z.1, F' z), hF.comp (contMDiff_fst.prodMk hG),
        hG'.comp (contMDiff_fst.prodMk hF'), fun t y => ⟨?_, ?_⟩, fun y => ?_, fun t y hy => ?_,
        fun i hi => ?_⟩
      · simp only [(hinv t _).1, (ginv t _).1]
      · simp only [(ginv t _).2, (hinv t _).2]
      · simp only [hG0, hF0]
      · simp only [hGD t y (hy i₀ (Finset.mem_insert_self _ _))]
        exact hFD t y fun i hi => hy i (Finset.mem_insert_of_mem hi)
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · filter_upwards [hGσ] with t ht
          rw [ht]
          exact hFD _ _ fun j hj => hdis i j (fun h => hi₀ (h ▸ hj)) _ (hD _).1
        · filter_upwards [hFσ i hi, (hσ i 0 h0).continuousWithinAt
            ((hD (σ i 0)).2.mem_nhds (hD (σ i 0)).1)] with t ht ht'
          rw [hGD _ _ (hdis i i₀ (fun h => hi₀ (h ▸ hi)) _ ht'), ht]
  obtain ⟨F, F', hF, hF', hinv, hF0, -, hFσ⟩ := key Finset.univ
  exact ⟨F, F', hF, hF', hinv, hF0, eventually_all.2 fun i => hFσ i (Finset.mem_univ i)⟩

end ComparisonTheorems.StringLinkMonoid
