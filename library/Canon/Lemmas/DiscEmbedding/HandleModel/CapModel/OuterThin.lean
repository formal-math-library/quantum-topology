/-
Thin fibres over a slightly smaller disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.HandleModel.StoreyEmbedding

/-!
# Thin fibres over a slightly smaller disc

A thin fibre over a point of a disc further from the rim than the level lies in a given
neighbourhood of the disc and off the low part of the tube of its framed circle; conversely the
points of the disc off the low part are that far from the rim.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_thinDisc`: the two statements.
-/

open Set Metric Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D : PlumbedDiscs J M ι} {i : ι} {C : ℂ × ℂ → M}

/-- A point of a rim is met once by the discs. -/
theorem eq_of_toFun_eq_rim (D : PlumbedDiscs J M ι) {i j : ι} {x y : ℂ} (hx : ‖x‖ = 1)
    (hy : ‖y‖ ≤ 1) (he : D.toFun j (y, 0) = D.toFun i (x, 0)) : j = i ∧ y = x := by
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  obtain ⟨h1, h2, -⟩ | ⟨pq, h, ⟨-, -, -, h3⟩ | ⟨-, -, h3, -⟩⟩ := eq_cases
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_zero_iff.2 hx.le) h0 h0 he
  · exact ⟨h1, h2⟩
  · rw [sheetFlip_zero, add_zero] at h3
    linarith [h3 ▸ hx, (D.norm_pairs pq h).2, D.radius_pos]
  · rw [sheetFlip_zero, add_zero] at h3
    linarith [h3 ▸ hx, (D.norm_pairs pq h).1, D.radius_pos]

/-- In the collar a point of the thin disc is read at the level of its distance to the rim. -/
theorem collar_reading {δ : ℝ} (hcol : ∀ (s ρ : ℝ) (v : ℂ), |ρ| < δ → ‖v‖ < δ →
      D.toFun i ((1 - ρ : ℝ) * exp ((2 * Real.pi * s : ℝ) * Complex.I), v) =
        C (⟨s, v.re⟩, ⟨ρ, v.im⟩))
    {x v : ℂ} (hx : ‖x‖ ≤ 1) (hxδ : 1 - ‖x‖ < δ) (hv : ‖v‖ < δ) :
    D.toFun i (x, v) = C (⟨x.arg / (2 * Real.pi), v.re⟩, ⟨1 - ‖x‖, v.im⟩) := by
  rw [← hcol _ _ _ (by rwa [abs_of_nonneg (by linarith)]) hv,
    show (2 * Real.pi * (x.arg / (2 * Real.pi)) : ℝ) = x.arg by field_simp, sub_sub_cancel,
    norm_mul_exp_arg_mul_I]

/-- **Thin fibres over a slightly smaller disc.** -/
theorem exists_thinDisc [T2Space M] (hC : IsTube J circlePeriods C) (hcol : D.HasCollar i C) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ U : Set M, IsOpen U → D.disc i ⊆ U →
      ∃ η₀ > (0 : ℝ), ∀ σ ∈ Icc 0 (2 * η₀),
        (∀ x v : ℂ, ‖x‖ < 1 - σ → ‖v‖ ≤ η₀ → D.toFun i (x, v) ∈ U \ lowBox C κ σ) ∧
        ∀ x : ℂ, ‖x‖ ≤ 1 → D.toFun i (x, 0) ∉ lowBox C κ σ → ‖x‖ < 1 - σ := by
  obtain ⟨δ, hδ, hcol⟩ := hcol
  have hcont : ContinuousOn (D.toFun i) (ball 0 2 ×ˢ ball 0 D.radius) :=
    (D.contMDiffOn i).continuousOn
  have hsub : ∀ {r : ℝ}, r ≤ 1 →
      closedBall (0 : ℂ) r ×ˢ ({0} : Set ℂ) ⊆ ball 0 2 ×ˢ ball 0 D.radius :=
    fun hr => prod_mono ((closedBall_subset_closedBall hr).trans
      (closedBall_subset_ball one_lt_two)) (singleton_subset_iff.2 (mem_ball_self D.radius_pos))
  have hcpt : ∀ r : ℝ, IsCompact (closedBall (0 : ℂ) r ×ˢ ({0} : Set ℂ)) := fun r =>
    (isCompact_closedBall _ _).prod isCompact_singleton
  set K := D.toFun i '' (closedBall (0 : ℂ) (1 - δ / 2) ×ˢ ({0} : Set ℂ))
  have hK : IsClosed K :=
    ((hcpt _).image_of_continuousOn (hcont.mono (hsub (by linarith)))).isClosed
  obtain ⟨κ₀, hκ₀, hdisj⟩ := exists_disjoint_tubeBox_of_isClosed hC hK fun s => by
    rintro ⟨⟨y, w⟩, ⟨hy, hw⟩, he⟩
    obtain rfl : w = 0 := hw
    have h0 := hcol s 0 0 (by rwa [abs_zero]) (by rwa [norm_zero])
    simp only [sub_zero, ofReal_one, one_mul, Complex.zero_re, Complex.zero_im] at h0
    have hy' : ‖y‖ ≤ 1 - δ / 2 := mem_closedBall_zero_iff.1 hy
    obtain ⟨-, h⟩ := D.eq_of_toFun_eq_rim (norm_exp_ofReal_mul_I _)
      (y := y) (by linarith) ((h0.trans (congrArg C (Prod.ext (Complex.ext rfl rfl)
        (Complex.ext rfl rfl)))).trans he.symm).symm
    rw [h, norm_exp_ofReal_mul_I] at hy'
    linarith
  refine ⟨κ₀, hκ₀, fun κ ⟨hκ, hκle⟩ U hU hDU => ?_⟩
  have hdom : IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) := isOpen_ball.prod isOpen_ball
  obtain ⟨ε₁, hε₁, h₁⟩ := (hcpt 1).exists_thickening_subset_open
    (hcont.isOpen_inter_preimage hdom hU) fun p ⟨hp, hp'⟩ => ⟨hsub le_rfl ⟨hp, hp'⟩, hDU
      ⟨p.1, hp, congrArg (D.toFun i) (Prod.ext rfl (mem_singleton_iff.1 hp').symm)⟩⟩
  obtain ⟨ε₂, hε₂, h₂⟩ := (hcpt (1 - δ / 2)).exists_thickening_subset_open
    (hcont.isOpen_inter_preimage hdom (hC.isCompact_image_box κ).isClosed.isOpen_compl)
    fun p hp => ⟨hsub (by linarith) hp, fun h => disjoint_left.1 hdisj
      (tubeBox_mono C hκle h) ⟨p, hp, rfl⟩⟩
  refine ⟨min (min ε₁ ε₂) (min δ κ) / 8, by positivity, fun σ ⟨hσ, hσle⟩ => ?_⟩
  obtain ⟨hm1, hm2⟩ := And.intro (min_le_left (min ε₁ ε₂) (min δ κ))
    (min_le_right (min ε₁ ε₂) (min δ κ))
  have e1 := min_le_left ε₁ ε₂
  have e2 := min_le_right ε₁ ε₂
  have e3 := min_le_left δ κ
  have e4 := min_le_right δ κ
  have hm0 : 0 < min (min ε₁ ε₂) (min δ κ) := by positivity
  refine ⟨fun x v hx hv => ?_, fun x hx hlow => ?_⟩
  · have hthick : ∀ {r ε : ℝ}, ‖x‖ ≤ r → ‖v‖ < ε →
        (x, v) ∈ Metric.thickening ε (closedBall (0 : ℂ) r ×ˢ ({0} : Set ℂ)) := fun {r ε} hxr hvε =>
      Metric.mem_thickening_iff.2 ⟨(x, 0), ⟨mem_closedBall_zero_iff.2 hxr, rfl⟩, by
        simpa [Prod.dist_eq, dist_eq_norm, (norm_nonneg v).trans_lt hvε] using hvε⟩
    refine ⟨(h₁ (hthick (by linarith) (by linarith))).2, fun hlow => ?_⟩
    rcases le_or_gt ‖x‖ (1 - δ / 2) with h | h
    · exact (h₂ (hthick h (by linarith))).2 (lowBox_subset_tubeBox C κ σ hlow)
    · obtain ⟨p, ⟨-, -, hp⟩, he⟩ := hlow
      rw [collar_reading hcol (by linarith) (by linarith) (by linarith)] at he
      rw [((hC.eq_iff _ _).1 he).1] at hp
      dsimp only at hp
      linarith
  · by_contra hge
    refine hlow ⟨_, ⟨?_, ?_, ?_⟩, (collar_reading hcol hx (by linarith [not_lt.1 hge])
      (by rwa [norm_zero])).symm⟩
    · show |(0 : ℂ).re| ≤ κ
      simp [hκ.le]
    · show ‖(⟨1 - ‖x‖, (0 : ℂ).im⟩ : ℂ)‖ ≤ κ
      rw [show (⟨1 - ‖x‖, (0 : ℂ).im⟩ : ℂ) = ((1 - ‖x‖ : ℝ) : ℂ) from Complex.ext rfl rfl,
        norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [not_lt.1 hge]
    · show 1 - ‖x‖ ≤ σ
      linarith [not_lt.1 hge]

end DiscEmbedding.PlumbedDiscs
