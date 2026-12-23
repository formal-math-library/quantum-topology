import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Assembly
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.CircleTwist
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedFold
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedFrame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPicture
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedStages
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedPlanar

/-!
# The planar map of a stage of paired discs

In the picture of a stage the crosses of a couple fill the two discs and the band.  Moved onto a
round disc and twisted along its circle, what is left of the picture is the disc less the parallel
subdiscs, so it gives a planar map of the stage with the crosses.

## Main results

* `DiscEmbedding.PairedDiscs.exists_pairedPlanar`: the planar map over given turns and crosses.
* `DiscEmbedding.PairedDiscs.eventually_exists_pairedPlanar`: turns, crosses and planar map.
-/

open Set Metric Function Complex Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open SaddleBlock StageHandle StageEmbedding PairTube

namespace StageEmbedding

/-- The turn of a point of the circle in the open first quadrant. -/
theorem exists_turn_of_quadrant {u : ℂ} (hu : ‖u‖ = 1) (h1 : 0 < u.re) (h2 : 0 < u.im) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 4), circlePoint a = u := by
  have hpos : 0 < arg u := by
    refine (arg_nonneg_iff.2 h2.le).lt_of_ne fun h => h2.ne' ?_
    exact (arg_eq_zero_iff.1 h.symm).2
  have hlt : arg u < Real.pi / 2 := by
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
    rwa [abs_of_pos hpos] at this
  refine ⟨arg u / (2 * Real.pi), ⟨div_pos hpos Real.two_pi_pos, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ Real.two_pi_pos]
    linarith
  · rw [circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simpa [hu] using norm_mul_exp_arg_mul_I u

/-- Turns in the second, third and fourth quadrants, in this order. -/
theorem exists_turns_of_quadrants {u v w : ℂ} (hu : ‖u‖ = 1) (hu1 : u.re < 0) (hu2 : 0 < u.im)
    (hv : ‖v‖ = 1) (hv1 : v.re < 0) (hv2 : v.im < 0) (hw : ‖w‖ = 1) (hw1 : 0 < w.re)
    (hw2 : w.im < 0) :
    ∃ a b c, a < b ∧ b < c ∧ c < a + 1 ∧ circlePoint a = u ∧ circlePoint b = v ∧
      circlePoint c = w := by
  have hI := circlePoint_quarter
  obtain ⟨a, ha, hau⟩ := exists_turn_of_quadrant (u := -I * u) (by simp [hu]) (by simpa using hu2)
    (by simpa using neg_pos.2 hu1)
  obtain ⟨b, hb, hbv⟩ := exists_turn_of_quadrant (u := -v) (by simp [hv]) (by simpa using hv1)
    (by simpa using hv2)
  obtain ⟨c, hc, hcw⟩ := exists_turn_of_quadrant (u := I * w) (by simp [hw])
    (by simpa using neg_pos.2 hw2) (by simpa using hw1)
  have hII : I * I = -1 := I_mul_I
  refine ⟨a + 1 / 4, b + 1 / 4 + 1 / 4, c + 1 / 4 + 1 / 4 + 1 / 4, by linarith [ha.2, hb.1],
    by linarith [hb.2, hc.1], by linarith [hc.2, ha.1], ?_, ?_, ?_⟩ <;>
    simp only [circlePoint_add, hI]
  · rw [hau]; linear_combination (-u) * hII
  · rw [hbv]; linear_combination (-v) * hII
  · rw [hcw]; linear_combination (w * I * I - w) * hII

/-- Twists inside disjoint discs make one embedding of the plane. -/
theorem exists_planeTwist {n : ℕ} {p : Fin n → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsep : Pairwise fun i j => Disjoint (closedBall (p i) (3 / 2 * ε))
      (closedBall (p j) (3 / 2 * ε)))
    {G : Fin n → ℂ → ℂ} (hc : ∀ a, ContinuousOn (G a) {0}ᶜ) (hi : ∀ a, InjOn (G a) {0}ᶜ)
    (hn : ∀ a x, ‖G a x‖ = ‖x‖) (hfix : ∀ a x, 3 / 2 ≤ ‖x‖ → G a x = x) :
    ∃ T : ℂ → ℂ, Continuous T ∧ Injective T ∧
      (∀ y, (∀ a, 3 / 2 * ε ≤ ‖y - p a‖) → T y = y) ∧
      ∀ a u, ‖u‖ ≤ 3 / 2 → T (p a + ε • u) = p a + ε • G a u := by
  have hG0 : ∀ a, G a 0 = 0 := fun a => norm_eq_zero.1 (by rw [hn, norm_zero])
  have hGc : ∀ a, Continuous (G a) := fun a => continuous_iff_continuousAt.2 fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [ContinuousAt, hG0]
      refine squeeze_zero_norm (fun y => (hn a y).le) ?_
      exact continuous_norm.tendsto' _ _ norm_zero
    · exact (hc a).continuousAt (isOpen_compl_singleton.mem_nhds hx)
  have hGi : ∀ a, Injective (G a) := fun a x y he => by
    have h := congrArg norm he
    rw [hn, hn] at h
    rcases eq_or_ne x 0 with rfl | hx
    · exact (norm_eq_zero.1 (by rw [← h, norm_zero])).symm
    · exact hi a hx (fun hy : y = 0 => hx (norm_eq_zero.1 (by rw [h, hy, norm_zero]))) he
  let D : Fin n → ℂ → ℂ := fun a y => ε • (G a (ε⁻¹ • (y - p a)) - ε⁻¹ • (y - p a))
  have hout : ∀ a y, 3 / 2 * ε ≤ ‖y - p a‖ → D a y = 0 := fun a y h => by
    have h' : 3 / 2 ≤ ‖ε⁻¹ • (y - p a)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, le_div_iff₀ hε]
      exact h
    simp only [D, hfix a _ h', sub_self, smul_zero]
  have hlocal : ∀ a y, ‖y - p a‖ ≤ 3 / 2 * ε →
      y + ∑ b, D b y = p a + ε • G a (ε⁻¹ • (y - p a)) := fun a y h => by
    rw [Finset.sum_eq_single a (fun b _ hb => hout b y ?_) (fun h => (h (Finset.mem_univ a)).elim)]
    · simp only [D, smul_sub, smul_inv_smul₀ hε.ne']
      abel
    · refine (not_le.1 fun hle => disjoint_left.1 (hsep hb) (mem_closedBall_iff_norm.2 hle)
        (mem_closedBall_iff_norm.2 h)).le
  have hmap : ∀ a u, ‖u‖ ≤ 3 / 2 → p a + ε • u + ∑ b, D b (p a + ε • u) = p a + ε • G a u := by
    intro a u hu
    rw [hlocal a _ (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]; nlinarith),
      add_sub_cancel_left, inv_smul_smul₀ hε.ne']
  have hfar : ∀ y, (∀ a, 3 / 2 * ε ≤ ‖y - p a‖) → y + ∑ b, D b y = y := fun y h => by
    simp [Finset.sum_eq_zero fun b _ => hout b y (h b)]
  refine ⟨fun y => y + ∑ a, D a y, continuous_id.add (continuous_finsetSum _ fun a _ =>
    (((hGc a).comp (by fun_prop)).sub (by fun_prop)).const_smul ε), ?_, hfar, hmap⟩
  have hcases : ∀ y, (∀ a, 3 / 2 * ε ≤ ‖y - p a‖) ∨
      ∃ a u, ‖u‖ < 3 / 2 ∧ y = p a + ε • u := fun y => by
    by_cases h : ∀ a, 3 / 2 * ε ≤ ‖y - p a‖
    · exact Or.inl h
    push Not at h
    obtain ⟨a, ha⟩ := h
    refine Or.inr ⟨a, ε⁻¹ • (y - p a), ?_, by rw [smul_inv_smul₀ hε.ne', add_sub_cancel]⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, div_lt_iff₀ hε]
    exact ha
  have hnorm : ∀ a u, ‖p a + ε • u - p a‖ = ε * ‖u‖ := fun a u => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  intro y z he
  dsimp only at he
  rcases hcases y with hy | ⟨a, u, hu, rfl⟩ <;> rcases hcases z with hz | ⟨b, v, hv, rfl⟩
  · rwa [hfar y hy, hfar z hz] at he
  · rw [hfar y hy, hmap b v hv.le] at he
    have := hy b
    rw [he, hnorm, hn] at this
    nlinarith
  · rw [hfar z hz, hmap a u hu.le] at he
    have := hz a
    rw [← he, hnorm, hn] at this
    nlinarith
  · rw [hmap a u hu.le, hmap b v hv.le] at he
    obtain rfl : a = b := by
      by_contra hab
      refine disjoint_left.1 (hsep hab)
        (mem_closedBall_iff_norm.2 ?_ : p a + ε • G a u ∈ closedBall (p a) (3 / 2 * ε))
        (mem_closedBall_iff_norm.2 ?_)
      · rw [hnorm, hn]; nlinarith
      · rw [he, hnorm, hn]; nlinarith
    rw [hGi a (smul_right_injective ℂ hε.ne' (add_left_cancel he))]

/-- Twists about given centres, carried onto the parallel subdiscs, make one embedding of the
plane that takes the disc less the subdiscs outside the round discs. -/
theorem exists_planarTwist {n : ℕ} {p : Fin n → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsep : Pairwise fun i j => Disjoint (closedBall (p i) (3 / 2 * ε))
      (closedBall (p j) (3 / 2 * ε)))
    (hin : ∀ c, ‖p c‖ + 3 / 2 * ε < 1)
    {G : Fin n → ℂ → ℂ} (hc : ∀ a, ContinuousOn (G a) {0}ᶜ) (hi : ∀ a, InjOn (G a) {0}ᶜ)
    (hn : ∀ a x, ‖G a x‖ = ‖x‖) (hfix : ∀ a x, 3 / 2 ≤ ‖x‖ → G a x = x) :
    ∃ U : ℂ → ℂ, Continuous U ∧ Injective U ∧ (∀ a, 1 ≤ ‖a‖ → U a = a) ∧
      (∀ c u, ‖u‖ ≤ 3 / 2 → U (parallelDisc n c u) = p c + ε • G c u) ∧
      ∀ a ∈ planarDisc n, ‖U a‖ ≤ 1 ∧ (∀ c, ε ≤ ‖U a - p c‖) ∧ (‖U a‖ = 1 → ‖a‖ = 1) ∧
        ∀ c, ‖U a - p c‖ ≤ ε → a ∈ parallelDisc n c '' sphere 0 1 := by
  have hout : ∀ y : ℂ, 1 ≤ ‖y‖ → ∀ c, 3 / 2 * ε ≤ ‖y - p c‖ := fun y hy c => by
    linarith [norm_sub_norm_le y (p c), hin c]
  obtain ⟨h, hhfix, hpar⟩ := exists_homeomorph_parallelDisc (p := p)
    (a := fun _ : Fin n => 3 / 2 * ε) (fun _ => by linarith) hsep fun a x hx => by
      rw [mem_closedBall_iff_norm] at hx
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' x (p a), hin a, norm_sub_rev x (p a)]
  have hpar' : ∀ c, ∀ u : ℂ, ‖u‖ ≤ 3 / 2 → h (parallelDisc n c u) = p c + ε • u := fun c u hu => by
    have := hpar c ((2 / 3 : ℝ) • u) (by rw [norm_smul, Real.norm_of_nonneg] <;> linarith)
    rwa [smul_smul, smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul,
      show 3 / 2 * ε * (2 / 3) = ε by ring] at this
  obtain ⟨T, hTc, hTi, hTfix, hTin⟩ := exists_planeTwist hε hsep hc hi hn hfix
  refine ⟨T ∘ h, hTc.comp h.continuous, hTi.comp h.injective, fun a ha => ?_,
    fun c u hu => by rw [comp_apply, hpar' c u hu, hTin c u hu], fun a ha => ?_⟩
  · rw [comp_apply, hhfix a ha, hTfix a (hout a ha)]
  have ha1 := mem_closedBall_zero_iff.1 ha.1
  simp only [comp_apply]
  by_cases hfar : ∀ c, 3 / 2 * ε ≤ ‖h a - p c‖
  · rw [hTfix _ hfar]
    refine ⟨not_lt.1 fun hlt => ?_, fun c => by linarith [hfar c], fun he => ?_,
      fun c hle => by linarith [hfar c]⟩
    · have := h.injective (hhfix _ hlt.le)
      rw [this] at hlt
      linarith
    · have := h.injective (hhfix _ he.ge)
      rwa [this] at he
  push Not at hfar
  obtain ⟨c, hca⟩ := hfar
  obtain ⟨u, hu, he⟩ : ∃ u : ℂ, ‖u‖ ≤ 3 / 2 ∧ h a = p c + ε • u := by
    refine ⟨ε⁻¹ • (h a - p c), ?_, by rw [smul_inv_smul₀ hε.ne', add_sub_cancel]⟩
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, div_le_iff₀ hε]
    exact hca.le
  obtain rfl : parallelDisc n c u = a := h.injective ((hpar' c u hu).trans he.symm)
  have hu1 : 1 ≤ ‖u‖ := not_lt.1 fun hlt => ha.2 c ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩
  have hG : ‖ε • G c u‖ = ε * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le, hn]
  have hlt1 : ‖p c + ε • G c u‖ < 1 := by
    have := norm_add_le (p c) (ε • G c u)
    rw [hG] at this
    nlinarith [hin c]
  have hother : ∀ d, d ≠ c → ε < ‖p c + ε • G c u - p d‖ := fun d hd => by
    refine not_le.1 fun hle => disjoint_left.1 (hsep hd)
      (mem_closedBall_iff_norm.2 (hle.trans (by linarith))) (mem_closedBall_iff_norm.2 ?_)
    rw [add_sub_cancel_left, hG]
    nlinarith
  rw [he, hTin c u hu]
  refine ⟨hlt1.le, fun d => ?_, fun h1 => absurd h1 hlt1.ne, fun d hd => ?_⟩
  · rcases eq_or_ne d c with rfl | hd
    · rw [add_sub_cancel_left, hG]; exact le_mul_of_one_le_right hε.le hu1
    · exact (hother d hd).le
  · obtain rfl : d = c := by_contra fun hne => (hother d hne).not_ge hd
    rw [add_sub_cancel_left, hG] at hd
    exact ⟨u, mem_sphere_zero_iff_norm.2 (le_antisymm (by nlinarith) hu1), rfl⟩

/-- Within a band of half width `b` the squeeze reaches everything below `b`. -/
theorem exists_univBall_eq {δ η x : ℝ} (hδ : 0 < δ)
    (hx : |x| < OpenPartialHomeomorph.univBall (0 : ℝ) δ η) :
    ∃ u, |u| < 1 ∧ OpenPartialHomeomorph.univBall (0 : ℝ) δ (η * u) = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  set B := OpenPartialHomeomorph.univBall (0 : ℝ) δ
  obtain ⟨u, hu, hux⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    (f := fun u => B (η * u))
    ((OpenPartialHomeomorph.continuous_univBall _ _).comp (by fun_prop)).continuousOn
    (show x ∈ Icc (B (η * -1)) (B (η * 1)) by
      rw [mul_neg, mul_one, univBall_zero_neg hδ]; exact ⟨h1.le, h2.le⟩)
  dsimp only at hux
  refine ⟨u, abs_lt.2 ⟨hu.1.lt_of_ne fun he => ?_, hu.2.lt_of_ne fun he => ?_⟩, hux⟩
  · rw [← hux, ← he, mul_neg, mul_one, univBall_zero_neg hδ] at h1
    exact lt_irrefl _ h1
  · rw [← hux, he, mul_one] at h2
    exact lt_irrefl _ h2

/-- The squeeze keeps a band in a band. -/
theorem abs_univBall_le_of_abs_le {δ η x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ η) :
    |OpenPartialHomeomorph.univBall (0 : ℝ) δ x| ≤ OpenPartialHomeomorph.univBall (0 : ℝ) δ η := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  refine abs_le.2 ⟨?_, (strictMono_univBall_real hδ).monotone h2⟩
  rw [← univBall_zero_neg hδ]
  exact (strictMono_univBall_real hδ).monotone h1

theorem IsTurn.bandPoint_add_int {c : Bool → ℝ} {φ : Bool → ℝ → ℝ} {η : ℝ} {L : Bool → ℝ → ℝ}
    (hL : ∀ s, IsTurn (c s) (φ s) η (L s)) (s : Bool) (t y : ℝ) (m : ℤ) :
    bandPoint L s (t + m) y = bandPoint L s t y := by
  rw [bandPoint, bandPoint, (hL s).add_int,
    circlePoint_eq_circlePoint_iff.2 ⟨-m, by push_cast; ring⟩]

/-- An edge point of one band off the crossing is on the edge: the crossing has none. -/
theorem not_mem_edge_of_crossing {c : Bool → ℝ} {φ : Bool → ℝ → ℝ} {η : ℝ} {L : Bool → ℝ → ℝ}
    (hL : ∀ s, IsTurn (c s) (φ s) η (L s)) {s : Bool} {t x y : ℝ} {m : ℤ} (hx : |x| < 1)
    (hy : |y| ≤ 1) (ht : t = c s - φ s (η * x) + m) : bandPoint L s t y ∉ edge := by
  intro he
  rw [ht, IsTurn.bandPoint_add_int hL, bandPoint, (hL s).crossing x hx.le, circlePoint_squareTurn,
    rimPoint_squareDir hx.le] at he
  have he' : bandPoint L (!s) (c (!s) - φ (!s) (η * y)) x ∈ edge := by
    rw [bandPoint, (hL _).crossing y hy, circlePoint_squareTurn, rimPoint_squareDir hy]
    cases s
    · simpa [sheet, SaddleBlock.swap] using he
    · simpa [sheet, SaddleBlock.swap] using he
  exact hx.ne (abs_eq_one_of_bandPoint_mem_edge hx.le he')

end StageEmbedding

namespace PairedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {P : PairedDiscs J M ι} {ε δ η : ℝ} {i : ι}

/-- **A cross in the picture**: its surface lies in the two discs and the band, its edge on
their boundary, and its corners in the quadrants turned by a quarter. -/
theorem exists_cross_place (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (k : {k // k ∈ P.couples}) (hi : k.1.1.1 = i) (hη : 0 < η) (hη' : η ≤ 1 / 64)
    (hb : OpenPartialHomeomorph.univBall (0 : ℝ) δ η ≤ 1 / 256) {K : ℂ ≃ₜ ℂ}
    (hKle : ∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * P.halfLength : ℝ)‖ ≤
      ε * (1 + OpenPartialHomeomorph.univBall (0 : ℝ) δ η ^ 2) → ‖K z‖ ≤ ε)
    (hKeq : ∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * P.halfLength : ℝ)‖ =
        ε * (1 + OpenPartialHomeomorph.univBall (0 : ℝ) δ η ^ 2) →
      P.halfLength - |z.re| ≤ ε * (1 + OpenPartialHomeomorph.univBall (0 : ℝ) δ η ^ 2) *
        Real.cos (2 * Real.pi * OpenPartialHomeomorph.univBall (0 : ℝ) δ η) → ‖K z‖ = ε)
    (hKband : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ OpenPartialHomeomorph.univBall (0 : ℝ) δ η →
      ‖K (sheetBand ε P.halfLength (s, t))‖ ≤ ε)
    (hKedge : ∀ s ∈ Icc (OpenPartialHomeomorph.univBall (0 : ℝ) δ η / 8)
        (1 - OpenPartialHomeomorph.univBall (0 : ℝ) δ η / 8),
      ∀ t : ℝ, |t| = OpenPartialHomeomorph.univBall (0 : ℝ) δ η →
        ‖K (sheetBand ε P.halfLength (s, t))‖ = ε)
    {F : ℂ → M} {C₀ C₁ : ℂ × ℂ → M}
    (hmer : ∀ z : ℂ, |z.im| ≤ 1 → ∀ b, 0 ≤ (if b then z.im else -z.im) →
      C₀ (z, 0) = F (P.footPlace ε k.1 b
        ((z.re : ℂ) + (OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im : ℝ) * I)))
    (hlon : ∀ z : ℂ, |z.im| ≤ 1 / 64 →
      (Int.fract z.re, -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im) ∈ bandBox ∧
      C₁ (z, 0) = F (k.1.1.2 + sheetBand ε P.halfLength
        (Int.fract z.re, -OpenPartialHomeomorph.univBall (0 : ℝ) δ z.im)))
    {L : Bool → ℝ → ℝ} (hL : ∀ s, IsTurn (pairedCentre s) (pairedLine δ s) η (L s))
    {β : ℝ × ℝ × ℝ → M}
    (hβ : ∀ s t y, |y| ≤ 1 →
      β (bandPoint L s t y) = (if s then C₁ else C₀) (⟨t, holeLevel s * (η * y)⟩, 0)) :
    (∀ e ∈ surface, ∃ z, k.1.1.2 + z ∈ P.kept (ε / 2) i ∧ ‖K z‖ ≤ ε ∧
      β e = F (k.1.1.2 + z) ∧ (e ∈ edge → ‖K z‖ = ε)) ∧
    ∀ x y : ℝ, |x| = 1 → |y| = 1 → ∃ z, k.1.1.2 + z ∈ P.kept (ε / 2) i ∧ ‖K z‖ = ε ∧
      β (x, y, 0) = F (k.1.1.2 + z) ∧ 0 < -y * z.re ∧ 0 < x * z.im := by
  set B := OpenPartialHomeomorph.univBall (0 : ℝ) δ with hB
  set b := B η with hbdef
  have hl := P.halfLength_gt hεr hε k.2
  have hb0 : 0 < b := by
    have := strictMono_univBall_real hδ hη
    rwa [OpenPartialHomeomorph.univBall_apply_zero] at this
  have hbl : ε * (1 + b ^ 2) < P.halfLength := by
    nlinarith [pow_le_one₀ (n := 2) hb0.le (by linarith : b ≤ 1)]
  have hneg : ∀ x, B (-x) = -B x := fun x => univBall_zero_neg hδ x
  have hlevel : ∀ s (y : ℝ), |y| ≤ 1 → |holeLevel s * (η * y)| ≤ η := fun s y hy => by
    rw [abs_mul, show |holeLevel s| = 1 by cases s <;> simp [holeLevel], one_mul, abs_mul,
      abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hy
  -- the meridian band
  have hfoot : ∀ (b' : Bool) (t : ℝ) (h : ℝ), |h| ≤ b →
      ∃ z, P.footPlace ε k.1 b' ((t : ℂ) + (h : ℝ) * I) = k.1.1.2 + z ∧
        k.1.1.2 + z ∈ P.kept (ε / 2) i ∧ ‖K z‖ ≤ ε ∧
        z = endShift P.halfLength b' + polarPoint (ε * (1 + h ^ 2), if b' then t else -t - 1 / 2) ∧
        (|h| = b → Real.cos (2 * Real.pi * t) ≥ -Real.cos (2 * Real.pi * b) → ‖K z‖ = ε) := by
    intro b' t h hh
    set r := ε * (1 + h ^ 2) with hr
    have hr0 : ε ≤ r := by nlinarith
    refine ⟨endShift P.halfLength b' + polarPoint (r, if b' then t else -t - 1 / 2), by
      simp [footPlace, hr], ?_, ?_, rfl, fun hhb hcos => ?_⟩
    · have := footPlace_mem_picture hε hεr k.2 b' (z := (t : ℂ) + (h : ℝ) * I)
        (by simp; linarith)
      rw [hi] at this
      simpa [footPlace, hr] using this
    · set σ : ℝ := if b' then 1 else -1
      have hσ : |σ| = 1 := by cases b' <;> simp [σ]
      refine hKle _ σ hσ ?_
      rw [show ((σ * P.halfLength : ℝ) : ℂ) = endShift P.halfLength b' by
        cases b' <;> simp [σ, endShift], add_sub_cancel_left,
        norm_polarPoint (q := (_, _)) (hε.le.trans hr0)]
      exact mul_le_mul_of_nonneg_left (by
        linarith [pow_le_pow_left₀ (abs_nonneg h) hh 2, sq_abs h]) hε.le
    · have hrb : r = ε * (1 + b ^ 2) := by rw [hr, ← sq_abs h, hhb]
      have hrl : r < P.halfLength := by rw [hrb]; exact hbl
      set σ : ℝ := if b' then 1 else -1
      have hσ : |σ| = 1 := by cases b' <;> simp [σ]
      refine hKeq _ σ hσ ?_ ?_
      · rw [show ((σ * P.halfLength : ℝ) : ℂ) = endShift P.halfLength b' by
          cases b' <;> simp [σ, endShift], add_sub_cancel_left,
          norm_polarPoint (q := (_, _)) (hε.le.trans hr0)]
        exact hrb
      · rw [← hrb]
        have hbound := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * t))
        cases b' <;> simp only [Bool.false_eq_true, if_false, if_true]
        · rw [add_re, polarPoint_eq, add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero,
            zero_mul, sub_zero, add_zero,
            show 2 * Real.pi * (-t - 1 / 2) = -(2 * Real.pi * t + Real.pi) by ring, Real.cos_neg,
            Real.cos_add_pi, show (endShift P.halfLength false).re = -P.halfLength by
              simp [endShift], abs_of_neg (by nlinarith)]
          nlinarith
        · rw [add_re, polarPoint_eq, add_re, ofReal_re, mul_re, I_re, ofReal_im, mul_zero,
            zero_mul, sub_zero, add_zero, show (endShift P.halfLength true).re = P.halfLength by
              simp [endShift], abs_of_pos (by nlinarith)]
          nlinarith
  have hmer' : ∀ (t y : ℝ) (b' : Bool), |y| ≤ 1 →
      0 ≤ (if b' then -y else y) → β (bandPoint L false t y) =
        F (P.footPlace ε k.1 b' ((t : ℂ) + (B (-(η * y)) : ℝ) * I)) := fun t y b' hy hby => by
    rw [hβ false t y hy, if_neg (by simp),
      hmer _ (le_trans (hlevel false y hy) (by linarith)) b']
    · simp [holeLevel, hB]
    · cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at hby ⊢ <;>
        simp [holeLevel] <;> nlinarith
  refine ⟨fun e he => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨s, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL he
    cases s
    · obtain ⟨z, hz, hzk, hzle, -, hzeq⟩ := hfoot (decide (y ≤ 0)) t (B (-(η * y)))
        (abs_univBall_le_of_abs_le hδ (by simpa [holeLevel] using hlevel false y hy))
      refine ⟨z, hzk, hzle, ?_, fun hedge => ?_⟩
      · rw [hmer' t y _ hy, hz]
        by_cases h : y ≤ 0 <;> simp [h]
        linarith
      refine hzeq ?_ ?_
      · rcases (abs_eq zero_le_one).1 (abs_eq_one_of_bandPoint_mem_edge hy hedge) with rfl | rfl
        · rw [mul_one, hneg, abs_neg, abs_of_pos hb0]
        · rw [mul_neg, mul_one, neg_neg, abs_of_pos hb0]
      · by_contra hcos
        rw [not_le] at hcos
        obtain ⟨m, hm⟩ : ∃ m : ℤ, |t - 1 / 2 - m| < b := by
          refine ⟨_root_.round (t - 1 / 2 : ℝ), not_le.1 fun hle => ?_⟩
          set d := t - 1 / 2 - _root_.round (t - 1 / 2)
          have hd : |d| ≤ 1 / 2 := abs_sub_round _
          have e : Real.cos (2 * Real.pi * t) = -Real.cos (2 * Real.pi * |d|) := by
            rw [show 2 * Real.pi * t = 2 * Real.pi * d + Real.pi +
              (_root_.round (t - 1 / 2) : ℤ) * (2 * Real.pi) by simp only [d]; ring,
              Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
            rcases abs_choice d with e | e <;> rw [e]
            rw [mul_neg, Real.cos_neg]
          rw [e, neg_lt_neg_iff] at hcos
          exact hcos.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi
            (mul_nonneg Real.two_pi_pos.le hb0.le) (by nlinarith [Real.pi_pos])
            (mul_le_mul_of_nonneg_left hle Real.two_pi_pos.le))
        obtain ⟨u, hu, hux⟩ := exists_univBall_eq hδ (x := -(t - 1 / 2 - m))
          (by rwa [abs_neg])
        refine not_mem_edge_of_crossing hL (x := u) (m := m) hu hy ?_ hedge
        simp [pairedCentre, pairedLine, hux]
        ring
    · obtain ⟨hbox, hC⟩ := hlon (⟨t, holeLevel true * (η * y)⟩ : ℂ)
        ((hlevel true y hy).trans hη')
      have hβt : β (bandPoint L true t y) = F (k.1.1.2 + sheetBand ε P.halfLength
          (Int.fract t, -B (η * y))) := by
        rw [hβ true t y hy, if_pos rfl, hC]
        simp [holeLevel, hB]
      have htt : |(-B (η * y))| ≤ b := by
        rw [abs_neg]
        exact abs_univBall_le_of_abs_le hδ (by simpa [holeLevel] using hlevel true y hy)
      have hs : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      refine ⟨_, ?_, hKband _ hs _ htt, hβt, fun hedge => ?_⟩
      · have hbx : (Int.fract t, -B (η * y)) ∈ bandBox :=
          ⟨hs, abs_le.1 (htt.trans (by linarith))⟩
        have := P.sheetBand_mem_kept hε hεr k.2 hbx (ε' := ε / 2)
          (by linarith [(bandReach_mem hε hs).1])
        rwa [hi] at this
      refine hKedge _ ?_ _ ?_
      · by_contra hs'
        obtain ⟨m, hm⟩ : ∃ m : ℤ, |8 * (t - m)| < b := by
          rcases lt_or_ge (Int.fract t) (b / 8) with h | h
          · refine ⟨⌊t⌋, ?_⟩
            rw [Int.self_sub_floor, abs_of_nonneg (by linarith [hs.1])]
            linarith
          · refine ⟨⌊t⌋ + 1, ?_⟩
            have h' : 1 - b / 8 < Int.fract t := not_le.1 fun h'' => hs' ⟨h, h''⟩
            push_cast
            rw [show t - (⌊t⌋ + 1 : ℝ) = Int.fract t - 1 by rw [Int.fract]; ring,
              abs_of_nonpos (by linarith [hs.2])]
            linarith
        obtain ⟨u, hu, hux⟩ := exists_univBall_eq hδ (x := -(8 * (t - m)))
          (by rwa [abs_neg])
        refine not_mem_edge_of_crossing hL (x := u) (m := m) hu hy ?_ hedge
        simp [pairedCentre, pairedLine, hux]
        ring
      · rcases (abs_eq zero_le_one).1 (abs_eq_one_of_bandPoint_mem_edge hy hedge) with rfl | rfl
        · rw [mul_one, abs_neg, abs_of_pos hb0]
        · rw [mul_neg, mul_one, hneg, neg_neg, abs_of_pos hb0]
  · have hp : bandPoint L false (1 / 2 - B (η * x)) y = (x, y, 0) := by
      have := (hL false).crossing x hx.le
      simp only [pairedCentre, pairedLine, Bool.false_eq_true, if_false] at this
      rw [bandPoint, this, circlePoint_squareTurn, rimPoint_squareDir hx.le]
      rfl
    have hBy : B (-(η * y)) = -(y * b) := by
      rcases (abs_eq zero_le_one).1 hy with rfl | rfl
      · rw [mul_one, hneg, one_mul]
      · rw [mul_neg, mul_one, neg_neg]; ring
    have hBx : B (η * x) = x * b := by
      rcases (abs_eq zero_le_one).1 hx with rfl | rfl
      · rw [mul_one, one_mul]
      · rw [mul_neg, mul_one, hneg]; ring
    obtain ⟨z, hz, hzk, -, hzv, hzeq⟩ := hfoot (decide (y ≤ 0)) (1 / 2 - x * b) (-(y * b))
      (by rw [abs_neg, abs_mul, hy, one_mul, abs_of_pos hb0])
    have hcosb : 0 < Real.cos (2 * Real.pi * b) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hsinb : 0 < Real.sin (2 * Real.pi * b) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.two_pi_pos hb0) (by nlinarith [Real.pi_pos])
    have hcos : Real.cos (2 * Real.pi * (1 / 2 - x * b)) = -Real.cos (2 * Real.pi * b) ∧
        Real.sin (2 * Real.pi * (1 / 2 - x * b)) = x * Real.sin (2 * Real.pi * b) := by
      rcases (abs_eq zero_le_one).1 hx with rfl | rfl
      · rw [show 2 * Real.pi * (1 / 2 - 1 * b) = Real.pi - 2 * Real.pi * b by ring,
          Real.cos_pi_sub, Real.sin_pi_sub, one_mul]
        exact ⟨rfl, rfl⟩
      · rw [show 2 * Real.pi * (1 / 2 - -1 * b) = 2 * Real.pi * b + Real.pi by ring,
          Real.cos_add_pi, Real.sin_add_pi, neg_one_mul]
        exact ⟨rfl, rfl⟩
    refine ⟨z, hzk, hzeq (by rw [abs_neg, abs_mul, hy, one_mul, abs_of_pos hb0]) hcos.1.ge, ?_,
      ?_⟩
    · rw [← hp, hmer' _ y (decide (y ≤ 0)) hy.le, hBy, hBx, ← hz]
      by_cases h : y ≤ 0 <;> simp [h]
      linarith
    · have hr : 0 < ε * (1 + (-(y * b)) ^ 2) := by positivity
      have hrl : ε * (1 + (-(y * b)) ^ 2) < P.halfLength := by
        rwa [neg_sq, mul_pow, ← sq_abs y, hy, one_pow, one_mul]
      have hxx : x * x = 1 := by rw [← abs_mul_abs_self, hx, one_mul]
      have hp : x * x * (ε * (1 + (-(y * b)) ^ 2) * Real.sin (2 * Real.pi * b)) =
          ε * (1 + (-(y * b)) ^ 2) * Real.sin (2 * Real.pi * b) := by rw [hxx, one_mul]
      have hp' := mul_pos hr hsinb
      rw [hzv, add_re, add_im, im_endShift, zero_add, polarPoint_eq]
      have hc1 := mul_le_of_le_one_right hr.le (Real.cos_le_one (2 * Real.pi * b))
      rcases (abs_eq zero_le_one).1 hy with rfl | rfl
      · rw [show decide ((1 : ℝ) ≤ 0) = false by simp]
        simp only [Bool.false_eq_true, if_false, add_re, add_im, mul_re, mul_im, ofReal_re,
          ofReal_im, I_re, I_im, endShift, neg_re]
        rw [show 2 * Real.pi * (-(1 / 2 - x * b) - 1 / 2) =
          -(2 * Real.pi * (1 / 2 - x * b) + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi,
          Real.sin_neg, Real.sin_add_pi, hcos.1, hcos.2]
        constructor <;> nlinarith
      · rw [show decide ((-1 : ℝ) ≤ 0) = true by simp]
        simp only [if_true, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
          endShift]
        rw [hcos.1, hcos.2]
        constructor <;> nlinarith

/-- **The twist along the edge of a cross**, from the circle onto its picture. -/
theorem exists_seamTwist {K : ℂ ≃ₜ ℂ} (hε : 0 < ε) {F : ℂ → M} {p : ℂ} [T2Space M]
    (hFc : ContinuousOn (fun u => F (p + K.symm (ε • u))) (sphere 0 1))
    (hFi : InjOn (fun u => F (p + K.symm (ε • u))) (sphere 0 1))
    (hquad : ∀ z, (0 < (K z).re ↔ 0 < z.re) ∧ ((K z).re < 0 ↔ z.re < 0) ∧
      (0 < (K z).im ↔ 0 < z.im) ∧ ((K z).im < 0 ↔ z.im < 0))
    {β : ℝ × ℝ × ℝ → M} (hβc : ContinuousOn β surface) (hβi : InjOn β surface)
    (hedge : ∀ e ∈ edge, ∃ z, ‖K z‖ = ε ∧ β e = F (p + z))
    (hcorner : ∀ x y : ℝ, |x| = 1 → |y| = 1 → ∃ z, ‖K z‖ = ε ∧
      β (x, y, 0) = F (p + z) ∧ 0 < -y * z.re ∧ 0 < x * z.im) :
    ∃ G : ℂ → ℂ, ContinuousOn G {0}ᶜ ∧ InjOn G {0}ᶜ ∧ (∀ x, ‖G x‖ = ‖x‖) ∧
      (∀ x, 3 / 2 ≤ ‖x‖ → G x = x) ∧
      ∀ e ∈ edge, F (p + K.symm (ε • G (edgeMap e))) = β e := by
  set Φ : ℂ → M := fun u => F (p + K.symm (ε • u)) with hΦ
  have hpt : ∀ z, ‖K z‖ = ε → ∃ u : ℂ, ‖u‖ = 1 ∧ F (p + z) = Φ u ∧ K z = ε • u := fun z hz =>
    ⟨ε⁻¹ • K z, by rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, hz, inv_mul_cancel₀ hε.ne'],
      by simp only [hΦ, smul_inv_smul₀ hε.ne', K.symm_apply_apply], (smul_inv_smul₀ hε.ne' _).symm⟩
  set H : Set ((ℝ × ℝ × ℝ) × ℂ) := {w | w ∈ edge ×ˢ sphere (0 : ℂ) 1 ∧ β w.1 = Φ w.2}
  have hH : IsCompact H := by
    have hbox : IsCompact (edge ×ˢ sphere (0 : ℂ) 1) :=
      isCompact_edge.prod (isCompact_sphere _ _)
    refine hbox.of_isClosed_subset ?_ fun w hw => hw.1
    have hc1 : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℂ => (β w.1, Φ w.2))
        (edge ×ˢ sphere (0 : ℂ) 1) :=
      ((hβc.mono edge_subset_surface).comp continuous_fst.continuousOn fun w hw => hw.1).prodMk
        (hFc.comp continuous_snd.continuousOn fun w hw => hw.2)
    exact hc1.preimage_isClosed_of_isClosed hbox.isClosed isClosed_diagonal
  have hemb : ContinuousOn (fun w : (ℝ × ℝ × ℝ) × ℂ => (edgeMap w.1, w.2)) H :=
    (continuousOn_edgeMap.comp continuous_fst.continuousOn fun w hw => hw.1.1).prodMk
      continuous_snd.continuousOn
  obtain ⟨g, hgc, hgb, hgv⟩ := exists_bijOn_of_graph (hH.image_of_continuousOn hemb)
    (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ (he : edgeMap v.1 = edgeMap w.1)
      have h1 := bijOn_edgeMap.injOn hv.1.1 hw.1.1 he
      exact Prod.ext he (hFi hv.1.2 hw.1.2 (by rw [← hv.2, ← hw.2, h1])))
    (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ (he : v.2 = w.2)
      have h1 := hβi (edge_subset_surface hv.1.1) (edge_subset_surface hw.1.1)
        (by rw [hv.2, hw.2, he])
      exact Prod.ext (congrArg edgeMap h1) he)
  have hex : ∀ e ∈ edge, ∀ z, ‖K z‖ = ε → β e = F (p + z) →
      ∃ u, ‖u‖ = 1 ∧ g (edgeMap e) = u ∧ β e = Φ u ∧ K z = ε • u := by
    intro e he z hz hβe
    obtain ⟨u, hu, hu', hKu⟩ := hpt z hz
    exact ⟨u, hu, hgv (edgeMap e, u)
      ⟨(e, u), ⟨⟨he, mem_sphere_zero_iff_norm.2 hu⟩, hβe.trans hu'⟩, rfl⟩, hβe.trans hu', hKu⟩
  have hsphere : Prod.fst '' ((fun w : (ℝ × ℝ × ℝ) × ℂ => (edgeMap w.1, w.2)) '' H) =
      sphere 0 1 := by
    rw [image_image]
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact bijOn_edgeMap.mapsTo hw.1.1)
      fun c hc => ?_
    obtain ⟨e, he, rfl⟩ := bijOn_edgeMap.surjOn hc
    obtain ⟨z, hz, hβe⟩ := hedge e he
    obtain ⟨u, hu, hu', -⟩ := hpt z hz
    exact ⟨(e, u), ⟨⟨he, mem_sphere_zero_iff_norm.2 hu⟩, hβe.trans hu'⟩, rfl⟩
  rw [hsphere] at hgc hgb
  have hgm : MapsTo g (sphere 0 1) (sphere 0 1) := fun c hc => by
    obtain ⟨w, ⟨v, hv, rfl⟩, hw⟩ := hgb.mapsTo hc
    exact hw ▸ hv.1.2
  -- three corners
  have hcor : ∀ x y : ℝ, |x| = 1 → |y| = 1 → ∀ t, circlePoint t = ‖(⟨x, y⟩ : ℂ)‖⁻¹ • ⟨x, y⟩ →
      ‖g (circlePoint t)‖ = 1 ∧ 0 < -y * (g (circlePoint t)).re ∧
        0 < x * (g (circlePoint t)).im := by
    intro x y hx hy t ht
    obtain ⟨he, hem⟩ := edgeMap_corner hx hy
    obtain ⟨z, hz, hβe, h1, h2⟩ := hcorner x y hx hy
    obtain ⟨u, hu, hgu, -, hKu⟩ := hex _ he z hz hβe
    rw [ht, ← hem, hgu]
    obtain ⟨q1, q2, q3, q4⟩ := hquad z
    have hre : (K z).re = ε * u.re := by rw [hKu, Complex.smul_re, smul_eq_mul]
    have him : (K z).im = ε * u.im := by rw [hKu, Complex.smul_im, smul_eq_mul]
    rw [hre] at q1 q2
    rw [him] at q3 q4
    refine ⟨hu, ?_, ?_⟩
    · rcases (abs_eq zero_le_one).1 hy with rfl | rfl
      · have := q2.2 (by linarith)
        nlinarith
      · have := q1.2 (by linarith)
        nlinarith
    · rcases (abs_eq zero_le_one).1 hx with rfl | rfl
      · have := q3.2 (by linarith)
        nlinarith
      · have := q4.2 (by linarith)
        nlinarith
  have hdir : circlePoint (1 / 8) = ‖(⟨1, 1⟩ : ℂ)‖⁻¹ • (⟨1, 1⟩ : ℂ) ∧
      circlePoint (3 / 8) = ‖(⟨-1, 1⟩ : ℂ)‖⁻¹ • (⟨-1, 1⟩ : ℂ) ∧
      circlePoint (5 / 8) = ‖(⟨-1, -1⟩ : ℂ)‖⁻¹ • (⟨-1, -1⟩ : ℂ) := by
    have h1 : circlePoint (1 / 8) = ‖(⟨1, 1⟩ : ℂ)‖⁻¹ • (⟨1, 1⟩ : ℂ) := by
      rw [circlePoint_eq, show 2 * Real.pi * (1 / 8) = Real.pi / 4 by ring,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.norm_def, normSq_apply,
        show (1 : ℝ) * 1 + 1 * 1 = 2 by norm_num]
      refine Complex.ext ?_ ?_ <;> simp
    have h2 : circlePoint (3 / 8) = ‖(⟨-1, 1⟩ : ℂ)‖⁻¹ • (⟨-1, 1⟩ : ℂ) := by
      rw [show (3 / 8 : ℝ) = 1 / 4 + 1 / 8 by norm_num, circlePoint_add, circlePoint_quarter, h1]
      refine Complex.ext ?_ ?_ <;> simp [Complex.norm_def, normSq_apply]
    refine ⟨h1, h2, ?_⟩
    rw [show (5 / 8 : ℝ) = 1 / 4 + 3 / 8 by norm_num, circlePoint_add, circlePoint_quarter, h2]
    refine Complex.ext ?_ ?_ <;> simp [Complex.norm_def, normSq_apply]
  obtain ⟨u1, u2, u3⟩ := hcor 1 1 abs_one abs_one _ hdir.1
  obtain ⟨v1, v2, v3⟩ := hcor (-1) 1 (by simp) abs_one _ hdir.2.1
  obtain ⟨w1, w2, w3⟩ := hcor (-1) (-1) (by simp) (by simp) _ hdir.2.2
  obtain ⟨a₀, a₁, a₂, ha, ha', ha'', e₀, e₁, e₂⟩ := exists_turns_of_quadrants u1 (by linarith)
    (by linarith) v1 (by linarith) (by linarith) w1 (by linarith) (by linarith)
  obtain ⟨G, hGc, hGi, hGn, hGfix, hGg, -⟩ := exists_circleTwist hgc hgb.injOn hgm
    (t₀ := 1 / 8) (t₁ := 3 / 8) (t₂ := 5 / 8) (by norm_num) (by norm_num) (by norm_num) ha ha'
    ha'' e₀.symm e₁.symm e₂.symm
  refine ⟨G, hGc, hGi, hGn, hGfix, fun e he => ?_⟩
  obtain ⟨z, hz, hβe⟩ := hedge e he
  obtain ⟨u, -, hgu, hβu, -⟩ := hex e he z hz hβe
  rw [hGg _ (bijOn_edgeMap.mapsTo he), hgu, hβu]

variable {n : ℕ} {q : Fin n → {k // k ∈ P.couples}}

/-- **The picture onto round discs**: the moves of one couple, together for all of a sheet. -/
theorem exists_pictureMove (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i)
    (hqi : Injective q) (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) {K : ℂ ≃ₜ ℂ}
    {b : ℝ} (hb0 : 0 < b)
    (hKfix : ∀ z : ℂ, (P.halfLength + 3 * ε ≤ |z.re| ∨ 2 * ε ≤ |z.im|) → K z = z)
    (hKlt : ∀ z : ℂ, ∀ σ : ℝ, |σ| = 1 → ‖z - (σ * P.halfLength : ℝ)‖ < ε * (1 + b ^ 2) →
      ‖K z‖ < ε) :
    ∃ W : ℂ ≃ₜ ℂ, (∀ y, 1 - P.radius / 2 ≤ ‖y‖ → W y = y) ∧
      (∀ a z, ‖K z‖ ≤ ε → W.symm ((q a).1.1.2 + K z) = (q a).1.1.2 + z ∧
        ‖(q a).1.1.2 + z‖ < 1 - P.radius / 2) ∧
      ∀ y, ‖y‖ ≤ 1 → (∀ a, ε ≤ ‖y - (q a).1.1.2‖) →
        ‖W.symm y‖ ≤ 1 ∧ W.symm y ∈ P.kept (ε / 2) i ∧
        ∀ a b', ε < ‖W.symm y - ((q a).1.1.2 + endShift P.halfLength b')‖ := by
  set p : Fin n → ℂ := fun a => (q a).1.1.2
  set l := P.halfLength
  have hr0 := P.radius_pos
  have hpl : ∀ a, ‖p a‖ + l + P.radius < 1 := fun a => (P.norm_couples _ (q a).2).1
  set A : Fin n → Set ℂ := fun a => {x | |(x - p a).re| < l + 3 * ε ∧ |(x - p a).im| < 2 * ε}
  have hAdisj : Pairwise fun a c => Disjoint (A a) (A c) := fun a c hac =>
    disjoint_left.2 fun x ha hc => by
      have h1 : 2 * P.radius < |(p a - p c).im| :=
        (P.rows _ (q a).2 _ (q c).2).1 ((hq a).trans (hq c).symm) fun he =>
          hac (hqi (Subtype.ext he))
      have h2 := abs_sub (x - p c).im (x - p a).im
      rw [show (x - p c).im - (x - p a).im = (p a - p c).im by simp] at h2
      linarith [ha.2, hc.2]
  let f : Fin n → ℂ ≃ₜ ℂ := fun a =>
    (Homeomorph.subRight (p a)).trans (K.trans (Homeomorph.addRight (p a)))
  have hf : ∀ a y, y ∉ A a → f a y = y := fun a y hy => by
    simp only [A, mem_ofPred_eq, not_and_or, not_lt] at hy
    show K (y - p a) + p a = y
    rw [hKfix _ hy, sub_add_cancel]
  obtain ⟨W, hWout, hWin⟩ := exists_homeomorph_combine hAdisj f hf
  set m := 1 - P.radius / 2 with hm
  have hWfix : ∀ y, m ≤ ‖y‖ → W y = y := fun y hy => hWout y fun a ha => by
    obtain ⟨h1, h2⟩ := ha
    have h3 := norm_add_le (p a) (y - p a)
    rw [add_sub_cancel] at h3
    linarith [norm_le_abs_re_add_abs_im (y - p a), hpl a]
  have hA : ∀ a z, ‖K z‖ ≤ ε → p a + z ∈ A a ∧ W (p a + z) = p a + K z := fun a z hz => by
    have hmem : p a + z ∈ A a := by
      by_contra h
      simp only [A, mem_ofPred_eq, add_sub_cancel_left, not_and_or, not_lt] at h
      rw [hKfix z h] at hz
      rcases h with h | h
      · linarith [abs_re_le_norm z, P.halfLength_pos]
      · linarith [abs_im_le_norm z]
    refine ⟨hmem, ?_⟩
    rw [hWin a _ hmem]
    show K (p a + z - p a) + p a = _
    rw [add_sub_cancel_left, add_comm]
  refine ⟨W, hWfix, fun a z hz => ⟨W.symm_apply_eq.2 (hA a z hz).2.symm, ?_⟩,
    fun y hy hyo => ?_⟩
  · obtain ⟨h1, h2⟩ : |z.re| < l + 3 * ε ∧ |z.im| < 2 * ε := by
      simpa [A] using (hA a z hz).1
    linarith [norm_add_le (p a) z, norm_le_abs_re_add_abs_im z, hpl a]
  set x := W.symm y
  have hWx : W x = y := W.apply_symm_apply y
  have hx1 : ‖x‖ ≤ 1 := not_lt.1 fun hlt => by
    have := hWfix x (by linarith)
    rw [hWx] at this
    linarith [this ▸ hlt]
  have hfar : ∀ a b', ε < ‖x - (p a + endShift l b')‖ := fun a b' => by
    refine (lt_mul_of_one_lt_right hε (by nlinarith : 1 < 1 + b ^ 2)).trans_le
      (not_lt.1 fun hlt => ?_)
    obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ((σ * l : ℝ) : ℂ) = endShift l b' :=
      ⟨if b' then 1 else -1, by cases b' <;> simp, by cases b' <;> simp [endShift]⟩
    rw [← sub_sub, ← hs] at hlt
    have hK' := hKlt _ σ hσ hlt
    have := (hA a _ hK'.le).2
    rw [add_sub_cancel, hWx] at this
    have h' := hyo a
    rw [show (q a).1.1.2 = p a from rfl, this, add_sub_cancel_left] at h'
    linarith
  refine ⟨hx1, ⟨hx1, fun k h hi b' => ?_⟩, hfar⟩
  obtain ⟨a, rfl⟩ := hall k h hi
  linarith [hfar a b']

/-- The planar map of a stage with no couples: the disc itself, squeezed from the rim. -/
theorem exists_pairedPlanar_of_isEmpty [IsEmpty (Fin n)] (hε : 0 < ε)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) {sock : Fin n → Bool → ℂ × ℂ → M}
    {N : M × ℂ → M} {κ : ℝ}
    (hF : IsStageFrame J (P.toFun i) (-1) sock pairedCentre (pairedLine δ) (P.stage ε i) N κ)
    (hη0 : 0 ≤ η) (hη : η < 1) (β : Fin n → ℝ × ℝ × ℝ → M) :
    ∃ θ, IsPlanarMap (P.toFun i) (P.stage ε i) κ η β θ := by
  have hk : ∀ x : ℂ, ‖x‖ ≤ 1 → x ∈ P.kept ε i := fun x hx =>
    ⟨hx, fun k h hi b => by
      obtain ⟨a, -⟩ := hall k h hi
      exact isEmptyElim a⟩
  have hshrink : ∀ a ∈ planarDisc n, (1 - η : ℝ) • a ∈ P.kept ε i ∧
      ‖(1 - η : ℝ) • a‖ = (1 - η) * ‖a‖ ∧ ‖a‖ ≤ 1 := fun a ha => by
    have h1 := mem_closedBall_zero_iff.1 ha.1
    have h2 : ‖(1 - η : ℝ) • a‖ = (1 - η) * ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    exact ⟨hk _ (by nlinarith [norm_nonneg a]), h2, h1⟩
  have h1η : (0 : ℝ) < 1 - η := by linarith
  refine ⟨fun a => P.toFun i ((1 - η : ℝ) • a, 0), ⟨?_, ?_, ?_, fun a => isEmptyElim a,
    fun a => isEmptyElim a, fun a _ => rfl, fun a ha x hx he => ?_⟩⟩
  · exact (P.contMDiffOn i).continuousOn.comp
      ((continuous_const_smul (1 - η : ℝ)).prodMk continuous_const).continuousOn fun a ha =>
        P.mk_zero_mem_domain (hshrink a ha).1.1
  · exact fun a ha a' ha' he => smul_right_injective ℂ h1η.ne'
      (P.eq_of_kept hε (hshrink a ha).1 (hshrink a' ha').1 he)
  · exact fun a ha => P.mem_stage_iff.2 (Or.inl ⟨_, (hshrink a ha).1, rfl⟩)
  · have hmem : P.toFun i ((1 - η : ℝ) • a, 0) ∈ P.stage ε i :=
      P.mem_stage_iff.2 (Or.inl ⟨_, (hshrink a ha).1, rfl⟩)
    obtain ⟨hx1, -⟩ := hF.rim_unique _ hmem x 0 0 hx (by simpa using hF.pos.le)
      (by simpa using hF.pos.le) (by rw [hF.apply_zero _ hmem]; exact he)
    obtain ⟨hk', hnorm, h1⟩ := hshrink a ha
    rw [← P.eq_of_kept hε hk' (hk x hx1) he, hnorm]
    exact ⟨mul_le_of_le_one_right h1η.le h1, fun h => mul_left_cancel₀ h1η.ne'
      (h.trans (mul_one _).symm)⟩

/-- **The planar map of a stage of paired discs**, for all small thicknesses and any crosses. -/
theorem exists_pairedPlanar [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) (j : Fin n → Bool → ℤ)
    {N : M × ℂ → M} {κ : ℝ}
    (hF : IsStageFrame J (P.toFun i) (-1)
      (fun a s => P.turnedSocket ε δ (j a s) (!s) (q a)) pairedCentre (pairedLine δ) (P.stage ε i)
      N κ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (L : Bool → ℝ → ℝ) (β : Fin n → ℝ × ℝ × ℝ → M),
      (∀ s, IsTurn (pairedCentre s) (pairedLine δ s) η (L s)) →
      (∀ a, ContinuousOn (β a) surface ∧ InjOn (β a) surface ∧ ∀ s t y, |y| ≤ 1 →
        β a (bandPoint L s t y) =
          P.turnedSocket ε δ (j a s) (!s) (q a) (⟨t, holeLevel s * (η * y)⟩, 0)) →
      ∃ θ, IsPlanarMap (P.toFun i) (P.stage ε i) κ η β θ := by
  obtain ⟨F, hFc, hFS, hFk, -, hFi, hFmer, hFlon⟩ :=
    exists_stageFold hε hεr hδ hδr hq hqi hall j
  have hB0 : Tendsto (OpenPartialHomeomorph.univBall (0 : ℝ) δ) (𝓝[>] 0) (𝓝 0) :=
    ((OpenPartialHomeomorph.continuous_univBall (0 : ℝ) δ).tendsto' 0 0
      (OpenPartialHomeomorph.univBall_apply_zero _ _)).mono_left nhdsWithin_le_nhds
  have hr0 := P.radius_pos
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 64 by norm_num),
    Ioo_mem_nhdsGT (half_pos hr0), hB0.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 256 by
      norm_num))] with η hη hη64 hηr hb L β hL hβ
  replace hη : 0 < η := hη
  set b := OpenPartialHomeomorph.univBall (0 : ℝ) δ η with hbdef
  have hb0 : 0 < b := by
    have := strictMono_univBall_real hδ hη
    rwa [OpenPartialHomeomorph.univBall_apply_zero] at this
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨a₀⟩⟩
  · exact exists_pairedPlanar_of_isEmpty hε hall hF hη.le (by linarith [hη64.2]) β
  set p : Fin n → ℂ := fun a => (q a).1.1.2
  set l := P.halfLength
  have hpl : ∀ a, ‖p a‖ + l + P.radius < 1 := fun a => (P.norm_couples _ (q a).2).1
  have hlr : P.radius < l := P.radius_lt_halfLength (q a₀).2
  obtain ⟨K, hKfix, hKlt, hKle, hKeq, hKband, hKedge, hquad⟩ :=
    exists_pairPicture hε (P.halfLength_gt hεr hε (q a₀).2) ⟨hb0, by linarith⟩ hb0 hb
  obtain ⟨W, hWfix, hWin, hpre⟩ := exists_pictureMove hε hεr hq hqi hall hb0 hKfix hKlt
  set m := 1 - P.radius / 2 with hm
  have hm0 : 0 < m := by linarith [hpl a₀, norm_nonneg (p a₀)]
  have hσm : η < 1 - m := by linarith [hηr.2]
  have hsep : Pairwise fun a c => Disjoint (closedBall (p a) (3 / 2 * ε))
      (closedBall (p c) (3 / 2 * ε)) := fun a c hac => by
    refine (disjoint_closedBall_closedBall_iff (by linarith) (by linarith)).2 ?_
    rw [dist_eq_norm]
    have : 2 * P.radius < |(p a - p c).im| :=
      (P.rows _ (q a).2 _ (q c).2).1 ((hq a).trans (hq c).symm) fun he =>
        hac (hqi (Subtype.ext he))
    linarith [abs_im_le_norm (p a - p c)]
  have hWsymm : ∀ a u, ‖u‖ = 1 → W.symm (p a + ε • u) = p a + K.symm (ε • u) ∧
      p a + K.symm (ε • u) ∈ P.kept (ε / 2) i ∧
      (∀ c b', ε < ‖p a + K.symm (ε • u) - (p c + endShift l b')‖) ∧
      ‖p a + K.symm (ε • u)‖ < m := fun a u hu => by
    have hn : ‖ε • u‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.le, hu, mul_one]
    obtain ⟨hW, hlt⟩ := hWin a (K.symm (ε • u)) (by rw [K.apply_symm_apply, hn])
    rw [K.apply_symm_apply] at hW
    obtain ⟨-, hk, hf⟩ := hpre (p a + ε • u)
      (by linarith [norm_add_le (p a) (ε • u), hpl a]) fun c => by
        rcases eq_or_ne a c with rfl | hac
        · rw [show (q a).1.1.2 = p a from rfl, add_sub_cancel_left, hn]
        · exact (not_le.1 fun hle => disjoint_left.1 (hsep hac)
            (mem_closedBall_iff_norm.2 (by rw [add_sub_cancel_left, hn]; linarith))
            (mem_closedBall_iff_norm.2 (hle.trans (by linarith)))).le
    rw [hW] at hk hf
    exact ⟨hW, hk, hf, hlt⟩
  -- the crosses in the picture
  have hplace := fun a => exists_cross_place hε hεr hδ (q a) (hq a) hη hη64.2 hb hKle hKeq hKband
    hKedge (F := F) (C₀ := P.turnedSocket ε δ (j a false) true (q a))
    (C₁ := P.turnedSocket ε δ (j a true) false (q a)) (hFmer a) (hFlon a) hL (β := β a)
    fun s t y hy => by rw [(hβ a).2.2 s t y hy]; cases s <;> rfl
  choose G hGc hGi hGn hGfix hGseam using fun a => exists_seamTwist (p := p a) (K := K) hε
    (hFc.comp (continuous_const.add (K.symm.continuous.comp (continuous_const_smul ε))).continuousOn
      fun u hu => (hWsymm a u (mem_sphere_zero_iff_norm.1 hu)).2.1)
    (fun u hu u' hu' he => by
      obtain ⟨-, hk, hf, -⟩ := hWsymm a u (mem_sphere_zero_iff_norm.1 hu)
      exact smul_right_injective ℂ hε.ne' (K.symm.injective (add_left_cancel
        (hFi _ hk _ (hWsymm a u' (mem_sphere_zero_iff_norm.1 hu')).2.1 hf he))))
    hquad (hβ a).1 (hβ a).2.1
    (fun e he => by
      obtain ⟨z, -, -, hz, heq⟩ := (hplace a).1 e (edge_subset_surface he)
      exact ⟨z, heq he, hz⟩)
    (fun x y hx hy => by
      obtain ⟨z, -, h1, h2, h3⟩ := (hplace a).2 x y hx hy
      exact ⟨z, h1, h2, h3⟩)
  obtain ⟨U, hUc, hUi, hUfix, hUpar, hΩ⟩ := exists_planarTwist hε hsep
    (fun c => by linarith [hpl c]) hGc hGi hGn hGfix
  have hfarrim : ∀ (x : ℂ) c b', m ≤ ‖x‖ → 2 * ε < ‖x - (p c + endShift l b')‖ :=
      fun x c b' hx => by
    linarith [norm_sub_norm_le x (p c + endShift l b'), norm_add_le (p c) (endShift l b'),
        norm_endShift P.halfLength_pos.le b', hpl c]
  have hkept : ∀ x : ℂ, ‖x‖ ≤ 1 → m ≤ ‖x‖ → x ∈ P.kept ε i := fun x h1 h2 =>
    ⟨h1, fun k hk hi b' => by
      obtain ⟨c, rfl⟩ := hall k hk hi
      exact (hfarrim x c b' h2).le⟩
  set v : ℂ → ℂ := fun a => rimSqueeze m η (W.symm (U a))
  have hv : ∀ a ∈ planarDisc n, v a ∈ P.kept (ε / 2) i ∧
      (∀ c b', ε < ‖v a - (p c + endShift l b')‖) ∧
      (‖v a‖ ≤ 1 - η ∧ (‖v a‖ = 1 - η → ‖a‖ = 1)) := by
    intro a ha
    obtain ⟨h1, h2, h3, -⟩ := hΩ a ha
    obtain ⟨hx1, hxk, hxf⟩ := hpre _ h1 h2
    set x := W.symm (U a) with hxdef
    rcases le_or_gt ‖x‖ m with hle | hlt
    · rw [show v a = x from rimSqueeze_of_le hle η]
      exact ⟨hxk, hxf, by linarith, fun he => by linarith⟩
    obtain ⟨e1, -, -⟩ := rimSqueeze_props hm0 hη.le hσm hx1 hlt.le
    have hτe : (‖x‖ - m) / (1 - m) * (1 - m) = ‖x‖ - m := div_mul_cancel₀ _ (by linarith)
    have hτ : (‖x‖ - m) / (1 - m) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hτ0 : 0 ≤ (‖x‖ - m) / (1 - m) := div_nonneg (by linarith) (by linarith)
    change ‖v a‖ = _ at e1
    have hvm : m ≤ ‖v a‖ := by nlinarith
    have hvf : ∀ c b', ε < ‖v a - (p c + endShift l b')‖ := fun c b' => by
      linarith [hfarrim (v a) c b' hvm]
    refine ⟨⟨by nlinarith, fun k hk hi b' => ?_⟩, hvf, by nlinarith, fun he => h3 ?_⟩
    · obtain ⟨c, rfl⟩ := hall k hk hi
      linarith [hvf c b']
    · have hx : ‖x‖ = 1 := by nlinarith
      rw [← W.apply_symm_apply (U a), ← hxdef, hWfix _ (by linarith), hx]
  have hvi : InjOn v (planarDisc n) := fun a ha c hc he =>
    hUi (W.symm.injective (rimSqueeze_injective hm0 hη.le hσm
      (mem_closedBall_zero_iff.2 (hpre _ (hΩ a ha).1 (hΩ a ha).2.1).1)
      (mem_closedBall_zero_iff.2 (hpre _ (hΩ c hc).1 (hΩ c hc).2.1).1) he))
  refine ⟨F ∘ v, ⟨?_, fun a ha c hc he => hvi ha hc
    (hFi _ (hv a ha).1 _ (hv c hc).1 (hv a ha).2.1 he), fun a ha => hFS (hv a ha).1,
    fun c e he => ?_, fun c a ha e he hae => ?_, fun a ha => ?_, fun a ha x hx hae => ?_⟩⟩
  · exact hFc.comp (((continuous_rimSqueeze hm0 (by linarith) η).comp
      (W.symm.continuous.comp hUc)).continuousOn) fun a ha => (hv a ha).1
  · have h1 : ‖edgeMap e‖ = 1 := mem_sphere_zero_iff_norm.1 (bijOn_edgeMap.mapsTo he)
    obtain ⟨hW, -, -, hlt⟩ := hWsymm c (G c (edgeMap e)) ((hGn c _).trans h1)
    simp only [v, comp_apply]
    rw [hUpar c _ (by rw [h1]; norm_num), hW, rimSqueeze_of_le hlt.le]
    exact hGseam c e he
  · obtain ⟨z, hzk, hzle, hz, -⟩ := (hplace c).1 e he
    have hv' := hFi _ (hv a ha).1 _ hzk (hv a ha).2.1 (hae.trans hz)
    obtain ⟨hWz, hzlt⟩ := hWin c z hzle
    obtain ⟨h1, h2, -, h4⟩ := hΩ a ha
    have hW' : W.symm (U a) = p c + z := by
      refine rimSqueeze_injective hm0 hη.le hσm (mem_closedBall_zero_iff.2 (hpre _ h1 h2).1)
        (mem_closedBall_zero_iff.2 hzk.1) ?_
      rwa [rimSqueeze_of_le hzlt.le]
    rw [← hWz] at hW'
    exact h4 c (by rw [W.symm.injective hW', add_sub_cancel_left]; exact hzle)
  · simp only [v, comp_apply]
    rw [hUfix a ha.ge, show W.symm a = a from W.symm_apply_eq.2 (hWfix a (by linarith)).symm]
    obtain ⟨-, e2, -⟩ := rimSqueeze_props hm0 hη.le hσm ha.le (by linarith)
    rw [e2, ha, div_self (by linarith : (1 : ℝ) - m ≠ 0), mul_one, div_one]
    have hn : ‖(1 - η : ℝ) • a‖ = 1 - η := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), ha, mul_one]
    exact (hFk _ (hkept _ (by linarith) (by linarith))).2
  · have hmem : F (v a) ∈ P.stage ε i := hFS (hv a ha).1
    obtain ⟨hx1, -⟩ := hF.rim_unique _ hmem x 0 0 hx (by simpa using hF.pos.le)
      (by simpa using hF.pos.le) (by rw [hF.apply_zero _ hmem]; exact hae)
    rcases le_or_gt ‖x‖ m with hxm | hxm
    · exact ⟨by linarith, fun he => by linarith⟩
    have hxk := hkept x hx1 hxm.le
    rw [← hFi _ (hv a ha).1 _ (hFk x hxk).1 (hv a ha).2.1 (hae.trans (hFk x hxk).2.symm)]
    exact (hv a ha).2.2

/-- Turns, crosses and a planar map over them, for all small thicknesses. -/
theorem eventually_exists_pairedPlanar [T2Space M] [IsManifold J ∞ M]
    (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) (j : Fin n → Bool → ℤ)
    {N : M × ℂ → M} {κ : ℝ}
    (hF : IsStageFrame J (P.toFun i) (-1)
      (fun a s => P.turnedSocket ε δ (j a s) (!s) (q a)) pairedCentre (pairedLine δ) (P.stage ε i)
      N κ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (L : Bool → ℝ → ℝ) (β : Fin n → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (pairedCentre s) (pairedLine δ s) η (L s)) ∧
        (∀ a, ContinuousOn (β a) surface ∧ InjOn (β a) surface ∧
          ∀ s t y, |y| ≤ 1 → β a (bandPoint L s t y) =
            P.turnedSocket ε δ (j a s) (!s) (q a) (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (P.toFun i) (P.stage ε i) κ η β θ := by
  filter_upwards [eventually_exists_pairedCross hδ hF,
    exists_pairedPlanar hε hεr hδ hδr hq hqi hall j hF] with η h hθ
  obtain ⟨-, -, T, β, hT, hβ⟩ := h
  obtain ⟨θ, hθ⟩ := hθ T β hT hβ
  exact ⟨T, β, θ, hT, hβ, hθ⟩

end PairedDiscs

end DiscEmbedding
