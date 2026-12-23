/-
The ends of the strands of a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlaneMap
import Canon.Lemmas.BarNatan.DiskCob3.RadialStretch

/-!
# The ends of the strands of a smoothing

Near the unit circle a smoothing consists of rays.  So it may be pushed into the open disc.

## Main results

* `BarNatan.DiskCob3.exists_push`
-/

open Set Metric Topology Filter

namespace BarNatan.DiskCob3

variable {B W : Set ℂ} {b : ℂ}

theorem mem_curve (S : DiskCob3 B) (hb : b ∈ B) : b ∈ S.curve := by
  have h := (S.isRadial.self_of_nhdsWithin self_mem_Iic b (S.subset_sphere hb)).2 hb
  rwa [one_smul] at h

/-- Near a point `b` of the boundary the smoothing is a ray. -/
theorem exists_ray (S : DiskCob3 B) (hb : b ∈ B) :
    ∃ r < (1 : ℝ), ∀ s ∈ Ioo r 1, s • b ∈ S.curve ∧ s • b ∈ ball (0 : ℂ) 1 := by
  obtain ⟨r, hr, h⟩ := exists_radial S
  have hb1 := S.subset_sphere hb
  refine ⟨max r 0, max_lt hr one_pos, fun s hs => ?_⟩
  obtain ⟨hrs, hs0⟩ := max_lt_iff.1 hs.1
  have hn : ‖s • b‖ = s := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb1, mul_one, Real.norm_of_nonneg hs0.le]
  exact ⟨(h _ (by rwa [hn]) (by rw [hn]; exact hs.2.le)).2 ((smul_mem_rays hs0 hb1).2 hb),
    mem_ball_zero_iff.2 (by rw [hn]; exact hs.2)⟩

/-- The points near `b` leave every closed part of the open disc. -/
theorem eventually_smul_notMem (S : DiskCob3 B) (hb : b ∈ B) (hW : IsClosed W)
    (hW1 : W ⊆ ball 0 1) : ∀ᶠ s : ℝ in 𝓝[<] 1, s • b ∉ W := by
  have h2 : Tendsto (fun s : ℝ => s • b) (𝓝[<] 1) (𝓝 ((1 : ℝ) • b)) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  refine h2 (hW.isOpen_compl.mem_nhds fun h3 => ?_)
  rw [one_smul] at h3
  have h4 := mem_ball_zero_iff.1 (hW1 h3)
  rw [mem_sphere_zero_iff_norm.1 (S.subset_sphere hb)] at h4
  exact lt_irrefl _ h4

/-- A smoothing may be pushed into the open disc along its strands. -/
theorem exists_push (S : DiskCob3 B) (hW : IsClosed W) (hW1 : W ⊆ ball 0 1) :
    ∃ ρ : ℂ → ℂ, Continuous ρ ∧ ∀ z ∈ S.curve, ρ z ∈ ball 0 1 ∧
      ∃ A ⊆ S.curve, IsPreconnected A ∧ z ∈ A ∧ ρ z ∈ A ∧ (z ∈ ball 0 1 → A ⊆ ball 0 1) ∧
        (z ∉ W → Disjoint A W) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radial S
  obtain ⟨r₂, hr₂, h₂⟩ := exists_lt_subset_ball hW hW1
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (max_lt hr₁ hr₂) one_pos)
  obtain ⟨hr, hr0⟩ := max_lt_iff.1 hr
  obtain ⟨hr₁', hr₂'⟩ := max_lt_iff.1 hr
  have hm : ∀ z : ℂ, 0 < max r ‖z‖ := fun z => hr0.trans_le (le_max_left _ _)
  refine ⟨fun z => ((r / max r ‖z‖ : ℝ) : ℂ) * z, ?_, fun z hz => ?_⟩
  · exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop)
      fun z => (hm z).ne')).mul continuous_id
  rcases le_or_gt ‖z‖ r with hzr | hzr
  · simp only [max_eq_left hzr, div_self hr0.ne', Complex.ofReal_one, one_mul]
    exact ⟨mem_ball_zero_iff.2 (hzr.trans_lt hr1), {z}, singleton_subset_iff.2 hz,
      isPreconnected_singleton, rfl, rfl, singleton_subset_iff.2, disjoint_singleton_left.2⟩
  have hz0 : 0 < ‖z‖ := hr0.trans hzr
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (S.subset_closedBall hz)
  have hn : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * z‖ = t * ‖z‖ := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hrz : 0 < r / ‖z‖ := div_pos hr0 hz0
  simp only [max_eq_right hzr.le]
  have h3 : ‖((r / ‖z‖ : ℝ) : ℂ) * z‖ = r := by rw [hn _ hrz.le, div_mul_cancel₀ _ hz0.ne']
  refine ⟨mem_ball_zero_iff.2 (h3.trans_lt hr1), (fun t : ℝ => (t : ℂ) * z) '' Icc (r / ‖z‖) 1,
    ?_, ?_, ?_, ?_, fun hz2 => ?_, fun _ => disjoint_left.2 ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := hrz.trans_le ht.1
    have h4 : r ≤ t * ‖z‖ := (div_le_iff₀ hz0).1 ht.1
    refine (h₁ _ (by rw [hn t ht0.le]; exact hr₁'.trans_le h4) ?_).2 ((mul_mem_rays_iff ht0).2
      ((h₁ z (hr₁'.trans hzr) hz1).1 hz))
    rw [hn t ht0.le]
    exact mul_le_one₀ ht.2 hz0.le hz1
  · exact isPreconnected_Icc.image _ (by fun_prop)
  · exact ⟨1, ⟨(div_le_one hz0).2 hzr.le, le_rfl⟩, by simp⟩
  · exact mem_image_of_mem _ ⟨le_rfl, (div_le_one hz0).2 hzr.le⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff, hn t (hrz.le.trans ht.1)]
    exact (mul_le_of_le_one_left hz0.le ht.2).trans_lt (mem_ball_zero_iff.1 hz2)
  · rintro _ ⟨t, ht, rfl⟩ h
    have h4 := mem_ball_zero_iff.1 (h₂ h)
    rw [hn t (hrz.le.trans ht.1)] at h4
    exact ((div_le_iff₀ hz0).1 ht.1).not_gt (h4.trans hr₂')

end BarNatan.DiskCob3
