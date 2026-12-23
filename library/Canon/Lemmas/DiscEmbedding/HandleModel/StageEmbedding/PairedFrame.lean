import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Collisions
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPieces

/-!
# The frame of a stage of paired discs

The stage of a disc of paired discs has a product neighbourhood in which it has the coordinates of
the disc near its rim, reflected, and those of all its turned sockets: the circle round a tube and
the loop along it cross once, at the middle of the tube.

## Main results

* `DiscEmbedding.PairedDiscs.exists_pairedFrame`: the frame.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace DiscEmbedding

namespace StageEmbedding

/-- Where the two sockets of a couple cross: half way round the tube, at the start of the loop. -/
def pairedCentre (s : Bool) : ℝ := if s then 0 else 1 / 2

/-- The lines of the two sockets of a couple at their crossing. -/
def pairedLine (δ : ℝ) (s : Bool) (x : ℝ) : ℝ :=
  if s then OpenPartialHomeomorph.univBall (0 : ℝ) δ x / 8
  else OpenPartialHomeomorph.univBall (0 : ℝ) δ x

theorem continuous_pairedLine (δ : ℝ) (s : Bool) : Continuous (pairedLine δ s) := by
  have h := OpenPartialHomeomorph.continuous_univBall (0 : ℝ) δ
  cases s
  · exact h
  · exact h.div_const 8

theorem strictMono_pairedLine {δ : ℝ} (hδ : 0 < δ) (s : Bool) : StrictMono (pairedLine δ s) := by
  have h := strictMono_univBall_real hδ
  intro x y hxy
  cases s <;> simp [pairedLine] <;> linarith [h hxy]

end StageEmbedding

namespace PairedDiscs

open StageEmbedding PairTube StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {P : PairedDiscs J M ι} {ε δ : ℝ} {i : ι} {n : ℕ} {q : Fin n → {k // k ∈ P.couples}}
  {j : Fin n → Bool → ℤ} {g : ℂ → ℂ}

theorem continuousOn_stagePiece {r η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : r < P.radius)
    (hrη : r < η) (hband : ∀ a, PairTube.band (-2) 2 η ⊆ P.tubeDomain ε (q a).1)
    (hg : P.IsStagePhase ε i q j g) :
    ∀ o, ContinuousOn (P.stagePiece ε δ i q j g o) (P.stageBase ε i o ×ˢ closedBall 0 r) := by
  have hw : Continuous (rimWeight P.radius) := by unfold rimWeight; fun_prop
  rintro (_ | a)
  · refine (P.contMDiffOn i).continuousOn.comp (continuousOn_fst.prodMk
      ((hg.continuousOn.comp continuousOn_fst fun z hz => hz.1).mul
        ((continuous_blendSqueeze δ).comp ((hw.comp continuous_fst).prodMk
          (continuous_conj.comp continuous_snd))).neg.continuousOn)) fun z ⟨hx, hv⟩ => ⟨?_, ?_⟩
    · exact mem_ball_zero_iff.2 (hx.1.trans_lt one_lt_two)
    · rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hv
      show ‖g z.1 * -blendSqueeze δ (rimWeight P.radius z.1) (conj z.2)‖ < P.radius
      rw [norm_mul, hg.norm_eq _ hx, one_mul, norm_neg]
      exact ((norm_blendSqueeze_le hδ hδ1 (rimWeight_mem _ _) _).trans
        (by simpa using hv)).trans_lt hr
  · refine P.contMDiffOn_tubeMap.continuousOn.comp
      (continuous_fst.prodMk (((contDiff_bandPhase _).continuous.comp
        (continuous_re.comp continuous_fst)).mul
        ((OpenPartialHomeomorph.continuous_univBall _ _).comp
          (continuous_conj.comp continuous_snd)).neg)).continuousOn fun z ⟨hx, hv⟩ => ?_
    rw [mem_closedBall_zero_iff] at hv
    refine hband a ⟨⟨by linarith [hx.2.1, hrη, norm_nonneg z.2],
      by linarith [hx.2.2, hrη, norm_nonneg z.2]⟩, ?_⟩
    show ‖bandPhase (j a false) z.1.re * -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj z.2)‖ < η
    rw [norm_mul, norm_bandPhase, one_mul, norm_neg]
    exact ((norm_univBall_zero_le hδ hδ1 _).trans (by simpa using hv)).trans_lt hrη

/-- Near the meetings of the bases the pieces meet only there. -/
theorem eventually_stagePiece_injective [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε)
    (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ) (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i)
    (hqi : Injective q) (hg : P.IsStagePhase ε i q j g) :
    ∀ o o', ∀ x ∈ P.stageBase ε i o, ∀ y ∈ P.stageBase ε i o',
      P.stagePiece ε δ i q j g o (x, 0) = P.stagePiece ε δ i q j g o' (y, 0) →
      ∀ᶠ z in 𝓝 ((x, (0 : ℂ)), (y, (0 : ℂ))), z.1.1 ∈ P.stageBase ε i o →
        z.2.1 ∈ P.stageBase ε i o' →
        P.stagePiece ε δ i q j g o z.1 = P.stagePiece ε δ i q j g o' z.2 →
          P.stagePiece ε δ i q j g o (z.1.1, 0) = P.stagePiece ε δ i q j g o' (z.2.1, 0) ∧
            z.1.2 = z.2.2 := by
  have h16 : 16 * ε ≤ P.radius := by linarith
  have hsmall : ∀ {x y : ℂ} {η : ℝ}, 0 < η →
      ∀ᶠ z : (ℂ × ℂ) × ℂ × ℂ in 𝓝 ((x, 0), (y, 0)), ‖z.1.2‖ < η ∧ ‖z.2.2‖ < η := fun hη =>
    (((continuous_snd.comp continuous_fst).norm.tendsto' _ 0 (by simp)).eventually_lt_const hη).and
      (((continuous_snd.comp continuous_snd).norm.tendsto' _ 0 (by simp)).eventually_lt_const hη)
  -- a disc and a tube at a foot
  have hdt : ∀ a b, ∀ y ∈ pieceBox, |y.im| = 1 → (3 / 4 < if b then y.im else -y.im) →
      ∀ᶠ z : (ℂ × ℂ) × ℂ × ℂ in 𝓝 ((P.footPlace ε (q a).1 b y, 0), (y, 0)),
        z.1.1 ∈ P.kept ε i → z.2.1 ∈ pieceBox →
        P.stagePiece ε δ i q j g none z.1 = P.stagePiece ε δ i q j g (some a) z.2 →
          P.stagePiece ε δ i q j g none (z.1.1, 0) =
            P.stagePiece ε δ i q j g (some a) (z.2.1, 0) ∧ z.1.2 = z.2.2 := by
    intro a b y hy h1 h2
    obtain ⟨hx, hxr, -⟩ := footPlace_mem_kept hε hεr (q a).2 b h1
    rw [hq a] at hx
    let u : (ℂ × ℂ) × ℂ × ℂ → ℂ × ℂ := fun z =>
      (z.1.1, g z.1.1 * -blendSqueeze δ (rimWeight P.radius z.1.1) (conj z.1.2))
    let w : (ℂ × ℂ) × ℂ × ℂ → ℂ := fun z =>
      bandPhase (j a false) z.2.1.re * -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj z.2.2)
    let v : (ℂ × ℂ) × ℂ × ℂ → ℂ × ℂ := fun z =>
      (P.footPlace ε (q a).1 b z.2.1, footSign b * w z)
    set s : Set ((ℂ × ℂ) × ℂ × ℂ) := {z | z.1.1 ∈ P.kept ε i} with hs
    have hu : ContinuousWithinAt u s ((P.footPlace ε (q a).1 b y, 0), (y, 0)) := by
      refine (continuous_fst.comp continuous_fst).continuousWithinAt.prodMk
        (((hg.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
          fun z hz => hz).mul ?_) _ hx)
      exact ((continuous_blendSqueeze δ).comp (((by unfold rimWeight; fun_prop :
        Continuous (rimWeight P.radius)).comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_conj.comp (continuous_snd.comp continuous_fst)))).neg.continuousOn
    have hv : Continuous v := ((P.continuous_footPlace ε (q a).1 b).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_const.mul
        (((contDiff_bandPhase _).continuous.comp (continuous_re.comp
          (continuous_fst.comp continuous_snd))).mul
          ((OpenPartialHomeomorph.continuous_univBall _ _).comp
            (continuous_conj.comp (continuous_snd.comp continuous_snd))).neg))
    have hreg := eventually_eq_of_regular (isOpen_ball.prod isOpen_ball) (P.contMDiffOn i)
      (P.mk_zero_mem_domain hx.1) (P.bijective_mfderiv i _ (P.mk_zero_mem_domain hx.1))
      (P.mem_interior i _ (P.mk_zero_mem_domain hx.1)) hu hv.continuousWithinAt
      (by simp [u, blendSqueeze, OpenPartialHomeomorph.univBall_apply_zero])
      (by simp [v, w, OpenPartialHomeomorph.univBall_apply_zero])
    have hside : ∀ᶠ z : (ℂ × ℂ) × ℂ × ℂ in 𝓝 ((P.footPlace ε (q a).1 b y, 0), (y, 0)),
        3 / 4 < if b then z.2.1.im else -z.2.1.im := by
      have hc := continuous_im.comp (continuous_fst.comp (continuous_snd (X := ℂ × ℂ) (Y := ℂ × ℂ)))
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 ⊢
      · exact (hc.neg.tendsto' _ _ rfl).eventually_const_lt h2
      · exact (hc.tendsto' _ _ rfl).eventually_const_lt h2
    filter_upwards [eventually_nhdsWithin_iff.1 hreg, hside] with z hz hb hzx hzy he
    have hwz : ‖w z‖ < P.radius := by
      simp only [w]
      rw [norm_mul, norm_bandPhase, one_mul, norm_neg]
      exact (show ‖_‖ < δ by simpa using univBall_mem_ball (0 : ℂ) hδ (conj z.2.2)).trans_le hδr
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz hzx (by
      simp only [stagePiece] at he
      rw [P.tubeMap_foot hε h16 (q a).2 b hb (abs_le.2 hzy.2) hwz, hq a] at he
      exact he))
    simp only [u, v] at e1 e2
    have him : |z.2.1.im| = 1 := by
      have h5 := hzx.2 _ (q a).2 (hq a) b
      rw [e1, P.norm_footPlace_sub hε] at h5
      refine le_antisymm (abs_le.2 hzy.2) ?_
      have h6 : 2 ≤ 1 + z.2.1.im ^ 2 := le_of_mul_le_mul_left (by linarith) hε
      nlinarith [abs_nonneg z.2.1.im, sq_abs z.2.1.im, abs_le.2 hzy.2]
    have hfoot := stagePiece_foot hε hεr hδ hδr hq hg a b him hb
    refine ⟨by rw [e1]; exact hfoot 0, ?_⟩
    rw [e1, hg.foot a b _ him, rimWeight_eq_zero P.radius_pos
      (footPlace_mem_kept hε hεr (q a).2 b him).2.1, blendSqueeze_zero] at e2
    simp only [w] at e2
    have hne : footSign b * bandPhase (j a false) z.2.1.re ≠ 0 := mul_ne_zero
      (by cases b <;> simp [footSign]) (norm_ne_zero_iff.1 (by simp [norm_bandPhase]))
    rw [← mul_assoc] at e2
    exact star_injective (univBall_injective _ _ (neg_injective (mul_left_cancel₀ hne e2)))
  intro o o' x hx y hy he
  rcases stagePiece_zero_cases hε hεr hq hqi hx hy he with ⟨rfl, rfl, rfl⟩ |
      ⟨a, rfl, rfl, hp⟩ | ⟨a, ⟨b, rfl, rfl, h1, h2, rfl⟩ | ⟨b, rfl, rfl, h1, h2, rfl⟩⟩
  · let f : ℂ × ℂ → ℂ × ℂ := fun z =>
      (z.1, g z.1 * -blendSqueeze δ (rimWeight P.radius z.1) (conj z.2))
    have hf : ContinuousOn f {z | z.1 ∈ P.kept ε i} :=
      continuousOn_fst.prodMk ((hg.continuousOn.comp continuousOn_fst fun z hz => hz).mul
        ((continuous_blendSqueeze δ).comp (((by unfold rimWeight; fun_prop :
          Continuous (rimWeight P.radius)).comp continuous_fst).prodMk
            (continuous_conj.comp continuous_snd))).neg.continuousOn)
    set s : Set ((ℂ × ℂ) × ℂ × ℂ) := {z | z.1.1 ∈ P.kept ε i ∧ z.2.1 ∈ P.kept ε i}
    have hreg := eventually_eq_of_regular (isOpen_ball.prod isOpen_ball) (P.contMDiffOn i)
      (P.mk_zero_mem_domain hx.1) (P.bijective_mfderiv i _ (P.mk_zero_mem_domain hx.1))
      (P.mem_interior i _ (P.mk_zero_mem_domain hx.1))
      ((hf.comp continuousOn_fst fun z (hz : z ∈ s) => hz.1) ((x, 0), (x, 0)) ⟨hx, hx⟩)
      ((hf.comp continuousOn_snd fun z (hz : z ∈ s) => hz.2) ((x, 0), (x, 0)) ⟨hx, hx⟩)
      (by simp [f, blendSqueeze, OpenPartialHomeomorph.univBall_apply_zero])
      (by simp [f, blendSqueeze, OpenPartialHomeomorph.univBall_apply_zero])
    filter_upwards [eventually_nhdsWithin_iff.1 hreg] with z hz h1 h2 he'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hz ⟨h1, h2⟩ he')
    simp only [f, comp_apply] at e1 e2
    refine ⟨by rw [stagePiece_zero, stagePiece_zero, e1], ?_⟩
    rw [← e1] at e2
    have hne : g z.1.1 ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_eq _ h1])
    exact star_injective (blendSqueeze_injective hδ (rimWeight_mem _ _)
      (neg_injective (mul_left_cancel₀ hne e2)))
  · obtain ⟨η, hη, -, hinj⟩ := P.exists_band_tubeMap hε h16 (q a).2
    have hδ1 : δ ≤ 1 := by
      linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
    filter_upwards [hsmall (x := x) (y := y) hη] with z ⟨hv, hw⟩ h1 h2 he'
    have hmem : ∀ u : ℂ, u ∈ pieceBox → ∀ v : ℂ, ‖v‖ < η → (u, bandPhase (j a false) u.re *
        -OpenPartialHomeomorph.univBall (0 : ℂ) δ (conj v)) ∈ PairTube.band (-2) 2 η := by
      refine fun u hu v hv => ⟨⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩, ?_⟩
      rw [norm_mul, norm_bandPhase, one_mul, norm_neg]
      exact ((norm_univBall_zero_le hδ hδ1 _).trans (by simp)).trans_lt hv
    obtain ⟨e1, e2⟩ := (hinj _ (hmem _ h1 _ hv) _ (hmem _ h2 _ hw)).1 he'
    dsimp only at e1 e2
    obtain ⟨m, hm⟩ := mem_circlePeriods.1 e2
    have hre : z.2.1.re = z.1.1.re + m := by
      have := congrArg re hm
      simp at this
      linarith
    refine ⟨?_, ?_⟩
    · rw [stagePiece_zero, stagePiece_zero]
      show P.tubeMap ε _ _ = P.tubeMap ε _ _
      rw [show z.2.1 = z.1.1 + m by rw [hm]; ring]
      exact (P.tubeMap_add (z.1.1, 0) (mem_circlePeriods.2 ⟨m, rfl⟩)).symm
    · rw [hre, bandPhase_add_int] at e1
      exact star_injective (univBall_injective _ _ (neg_injective
        (mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [norm_bandPhase])) e1)))
  · exact hdt a b y hy h1 h2
  · filter_upwards [(continuous_swap.tendsto ((x, (0 : ℂ)), (P.footPlace ε (q a).1 b x, (0 : ℂ)))
      ).eventually (hdt a b x hx h1 h2)] with z hz h3 h4 he'
    obtain ⟨e1, e2⟩ := hz h4 h3 he'.symm
    exact ⟨e1.symm, e2.symm⟩

/-- Near the rim there is only the disc. -/
theorem exists_rim_radius [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q) {r : ℝ} (hr : 0 < r) (hrr : r < P.radius)
    (hc : ∀ o, ContinuousOn (P.stagePiece ε δ i q j g o) (P.stageBase ε i o ×ˢ closedBall 0 r))
    (hg : P.IsStagePhase ε i q j g) (o : Option (Fin n)) :
    ∃ κ > 0, ∀ x ∈ P.stageBase ε i o, ∀ y : ℂ, |‖y‖ - 1| < κ → ∀ w v : ℂ, ‖w‖ < κ → ‖v‖ < κ →
      P.stagePiece ε δ i q j g o (x, w) = P.toFun i (y, v) → o = none ∧ x = y := by
  have hA : IsCompact (P.stageBase ε i o) := by
    rcases o with _ | a
    · exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (P.isClosed_kept i)
        fun x hx => mem_closedBall_zero_iff.2 hx.1
    · exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨κ, hκ, -, h⟩ := exists_collision_radius hA (isCompact_sphere (0 : ℂ) 1) Subset.rfl
    (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3 / 2)))
    hr (hc o) (g := fun z => P.toFun i (z.1, z.2))
    ((P.contMDiffOn i).continuousOn.comp (by fun_prop) fun z hz =>
      ⟨closedBall_subset_ball (by norm_num) hz.1, closedBall_subset_ball hrr hz.2⟩)
    (R := fun z => o = none ∧ z.1.1 = z.2.1) fun x hx b hb he => by
      rw [mem_sphere_zero_iff_norm] at hb
      have hbk : b ∈ P.kept ε i := P.mem_kept_of_norm_eq_one (by linarith) hb
      have he' : P.stagePiece ε δ i q j g o (x, 0) = P.stagePiece ε δ i q j g none (b, 0) :=
        he.trans (stagePiece_zero (o := none) b).symm
      rcases stagePiece_zero_cases hε hεr hq hqi hx hbk he' with ⟨rfl, -, rfl⟩ |
          ⟨a, -, h0, -⟩ | ⟨a, ⟨c, -, h0, -⟩ | ⟨c, -, rfl, h1, -, h2⟩⟩
      · let f : ℂ × ℂ → ℂ × ℂ := fun z =>
          (z.1, g z.1 * -blendSqueeze δ (rimWeight P.radius z.1) (conj z.2))
        set s : Set ((ℂ × ℂ) × ℂ × ℂ) := {z | z.1.1 ∈ P.kept ε i}
        have hf : ContinuousOn (fun z : (ℂ × ℂ) × ℂ × ℂ => f z.1) s :=
          (continuous_fst.comp continuous_fst).continuousOn.prodMk
            ((hg.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
              fun z hz => hz).mul ((continuous_blendSqueeze δ).comp (((by
                unfold rimWeight; fun_prop :
                Continuous (rimWeight P.radius)).comp (continuous_fst.comp continuous_fst)).prodMk
                  (continuous_conj.comp (continuous_snd.comp continuous_fst)))).neg.continuousOn)
        have hreg := eventually_eq_of_regular (isOpen_ball.prod isOpen_ball) (P.contMDiffOn i)
          (P.mk_zero_mem_domain hx.1) (P.bijective_mfderiv i _ (P.mk_zero_mem_domain hx.1))
          (P.mem_interior i _ (P.mk_zero_mem_domain hx.1)) (hf ((x, 0), (x, 0)) hx)
          (continuous_snd.continuousWithinAt (x := ((x, (0 : ℂ)), (x, (0 : ℂ)))))
          (by simp [f, blendSqueeze, OpenPartialHomeomorph.univBall_apply_zero]) rfl
        filter_upwards [eventually_nhdsWithin_iff.1 hreg] with z hz h1 _ he''
        exact ⟨rfl, (congrArg Prod.fst (hz h1 he'') : (f z.1).1 = z.2.1)⟩
      · exact absurd h0 (by simp)
      · exact absurd h0 (by simp)
      · have := (footPlace_mem_kept hε hεr (q a).2 c h1).2.1
        rw [← h2, hb] at this
        linarith [P.radius_pos]
  refine ⟨min κ (1 / 2), lt_min hκ (by norm_num), fun x hx y hy w v hw hv he => ?_⟩
  have hy1 : |‖y‖ - 1| < 1 / 2 := hy.trans_le (min_le_right _ _)
  have hy0 : y ≠ 0 := fun h => by norm_num [h] at hy1
  refine h ((x, w), (y, v)) hx (mem_closedBall_zero_iff.2 (by linarith [(abs_lt.1 hy1).2]))
    ⟨x, hx, by simpa using hκ⟩ ⟨(‖y‖⁻¹ : ℝ) • y, ?_, ?_⟩ (hw.trans_le (min_le_left _ _))
    (hv.trans_le (min_le_left _ _)) he
  · simp [hy0]
  · rw [dist_eq_norm]
    show ‖y - (‖y‖⁻¹ : ℝ) • y‖ < κ
    rw [show y - (‖y‖⁻¹ : ℝ) • y = (1 - ‖y‖⁻¹) • y by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm y, ← abs_mul, abs_norm, sub_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0), one_mul]
    exact hy.trans_le (min_le_left _ _)

/-- The sockets in the bases of the pieces, each in the row of its couple. -/
theorem exists_socketBase_row (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius) (hq : ∀ a, (q a).1.1.1 = i) (hg : P.IsStagePhase ε i q j g) (a : Fin n)
    (s : Bool) {z : ℂ} (hz : |z.im| ≤ 1 / 64) :
    ∃ o, ∃ x ∈ P.stageBase ε i o, (o = some a ∨ o = none ∧
      |(x - (q a).1.1.2).im| ≤ 3 * ε ∧ ‖x‖ ≤ 1 - P.radius / 2) ∧
      ∀ v, P.stagePiece ε δ i q j g o (x, v) =
        P.turnedSocket ε δ (j a s) (!s) (q a) (z, socketFibre s v) := by
  have hδ1 : δ ≤ 1 := by
    linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
  cases s
  · obtain ⟨y, hy, -, -, hv⟩ := exists_socketBase_meridian (P := P) (ε := ε) (i := i) (q := q)
      (j := j) (g := g) hδ hδ1 a (z := z) (by linarith)
    exact ⟨some a, y, hy, Or.inl rfl, hv⟩
  · rcases exists_socketBase_longitude hε hεr hδ hδr hq hg a hz with
      ⟨m, -, y, hy, -, -, hv⟩ | ⟨x, hx, h1, h2, -, hv⟩
    · exact ⟨some a, y, hy, Or.inl rfl, hv⟩
    · exact ⟨none, x, hx, Or.inr ⟨rfl, h1, h2⟩, hv⟩

/-- The turned sockets of a couple cross once. -/
theorem isCrossing_turnedSocket (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q) (hg : P.IsStagePhase ε i q j g) (a : Fin n)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 64) :
    IsCrossing J (fun s => P.turnedSocket ε δ (j a s) (!s) (q a)) pairedCentre (pairedLine δ)
      κ where
  isTube s := (P.turnedSocket_spec (hsock (q a) (!s)) (j a s)).1
  continuous := continuous_pairedLine δ
  strictMono := strictMono_pairedLine hδ
  pos := hκ
  crossing t u v ht hu hv := by
    have h16 : 16 * ε ≤ P.radius := by linarith
    have hδ1 : δ ≤ 1 := by
      linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
    have hu' : |OpenPartialHomeomorph.univBall (0 : ℝ) δ u| ≤ 1 / 64 := by
      simpa using ((norm_univBall_zero_le hδ hδ1 u).trans hu).trans hκ1
    have ht' : |OpenPartialHomeomorph.univBall (0 : ℝ) δ t| ≤ 1 / 64 := by
      simpa using ((norm_univBall_zero_le hδ hδ1 t).trans ht).trans hκ1
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu'
    simp only [turnedSocket, Bool.not_false, Bool.not_true, socket_true, socket_false, pairedCentre,
      pairedLine, Bool.false_eq_true, if_false, if_true, zero_sub]
    rw [sub_eq_add_neg, bandPhase_middle _ (by rw [abs_neg]; linarith),
      bandPhase_eq_one_of_abs_le _ (by rw [abs_neg, abs_div]; norm_num; linarith),
      one_mul, one_mul]
    simp only [meridian, longitude, bandCircle, neg_neg, conj_re, conj_im,
      univBall_zero_neg hδ]
    rw [P.loopMap_eq_tube hε h16 (q a).2 (n := 0)
      (show ‖_‖ < P.radius from
        (show ‖OpenPartialHomeomorph.univBall (0 : ℂ) δ v‖ < δ by
          simpa using univBall_mem_ball (0 : ℂ) hδ v).trans_le hδr)
      (by simp [abs_lt]; constructor <;> linarith)]
    simp [crossing]
    congr 2
    ring
  meet z z' hz hz' he := by
    have hδ1 : δ ≤ 1 := by
      linarith [(P.norm_couples _ (q a).2).1, norm_nonneg (q a).1.1.2, P.halfLength_pos]
    obtain ⟨y, hy, hyi, ⟨m, hyr⟩, hyv⟩ := exists_socketBase_meridian (P := P) (ε := ε) (i := i)
      (q := q) (j := j) (g := g) hδ hδ1 a (z := z) (by linarith)
    simp only [Bool.not_false, Bool.not_true] at he
    have hfalse := hyv 0
    simp only [socketFibre, map_zero, smul_zero] at hfalse
    rcases exists_socketBase_longitude hε hεr hδ hδr hq hg a (hz'.trans hκ1) with
      ⟨p, -, y', hy', hr', hi', hv'⟩ | ⟨x, hx, -, -, -, hv'⟩
    · have htrue := hv' 0
      simp only [socketFibre, map_zero, smul_zero] at htrue
      rw [← hfalse, ← htrue, stagePiece_zero, stagePiece_zero] at he
      obtain ⟨-, hp⟩ := P.eq_of_tube_tube hε (by linarith) (q a).2 (q a).2
        ((abs_le.2 hy.2).trans one_le_two) ((abs_le.2 hy'.2).trans one_le_two) he
      obtain ⟨d, hd⟩ := mem_circlePeriods.1 hp
      have e1 := congrArg re hd
      have e2 := congrArg im hd
      simp [hyr, hr', hyi, hi'] at e1 e2
      refine ⟨-d - m, p, ?_, ?_⟩
      · simp [pairedCentre, pairedLine]
        linarith
      · simp [pairedCentre, pairedLine, univBall_zero_neg hδ]
        linarith
    · exfalso
      have htrue := hv' 0
      simp only [socketFibre, map_zero, smul_zero] at htrue
      rw [← hfalse, ← htrue] at he
      rcases stagePiece_zero_cases hε hεr hq hqi (o := some a) (o' := none) hy hx he with
        ⟨h0, -, -⟩ | ⟨c, -, h0, -⟩ | ⟨c, ⟨b, h0, -⟩ | ⟨b, -, h0, h1, -⟩⟩
      · simp at h0
      · simp at h0
      · simp at h0
      · rw [hyi] at h1
        have := norm_univBall_zero_le hδ hδ1 z.im
        simp only [Real.norm_eq_abs, h1] at this
        linarith

/-- The frame, for thin sockets. -/
theorem exists_pairedFrame_of_le_one [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε)
    (hεr : 32 * ε ≤ P.radius)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius) (hδ1 : δ ≤ 1)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) (j : Fin n → Bool → ℤ) :
    ∃ (N : M × ℂ → M) (κ : ℝ), IsStageFrame J (P.toFun i) (-1)
      (fun a s => P.turnedSocket ε δ (j a s) (!s) (q a)) pairedCentre (pairedLine δ) (P.stage ε i)
      N κ := by
  obtain ⟨g, hg⟩ := P.exists_isStagePhase hε hεr hq hqi j
  have h16 : 16 * ε ≤ P.radius := by linarith
  choose η hη hband _ using fun a => P.exists_band_tubeMap hε h16 (q a).2
  obtain ⟨η₀, hη₀a, hη₀⟩ := (((eventually_all.2 fun a => eventually_le_nhds (hη a)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hη₀ : 0 < η₀ := hη₀
  set r := min P.radius η₀ / 2
  have hr : 0 < r := half_pos (lt_min P.radius_pos hη₀)
  have hrr : r < P.radius := by
    linarith [min_le_left P.radius η₀, P.radius_pos, show r = min P.radius η₀ / 2 from rfl]
  have hc := continuousOn_stagePiece (η := η₀) hδ hδ1 hrr (by
    linarith [min_le_right P.radius η₀, show r = min P.radius η₀ / 2 from rfl])
    (fun a p hp => hband a (show p ∈ PairTube.band (-2) 2 (η a) from
      ⟨⟨by linarith [hp.1.1, hη₀a a], by linarith [hp.1.2, hη₀a a]⟩, hp.2.trans_le (hη₀a a)⟩)) hg
  have hA : ∀ o, IsCompact (P.stageBase (n := n) ε i o) := by
    rintro (_ | a)
    · exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (P.isClosed_kept i)
        fun x hx => mem_closedBall_zero_iff.2 hx.1
    · exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨N, κ₁, hκ₁, -, hS, hNc, hNi, hN0, hNv⟩ := exists_thickened hA hr hc
    (fun o o' x hx y hy he v _ => stagePiece_seam hε hεr hδ hδr hq hqi hg hx hy he v)
    (eventually_stagePiece_injective hε hεr hδ hδr hq hqi hg)
  rw [iUnion_stageBase hq hall] at hS hNc hNi hN0
  choose k₂ hk₂ hrim using exists_rim_radius (δ := δ) hε hεr hq hqi hr hrr hc hg
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3, hκ4⟩ := ((eventually_mem_nhdsWithin.and
      ((eventually_le_nhds hκ₁).and ((eventually_all.2 fun o => eventually_lt_nhds (hk₂ o)).and
      ((eventually_le_nhds (show (0 : ℝ) < 1 / 64 by norm_num)).and
      (eventually_le_nhds (show 0 < P.radius / 8 by linarith [P.radius_pos]))))
        |>.filter_mono nhdsWithin_le_nhds)) : ∀ᶠ κ in 𝓝[>] (0 : ℝ), _).exists
  have hkept : ∀ x : ℂ, 1 - κ ≤ ‖x‖ → ‖x‖ ≤ 1 → x ∈ P.kept ε i := fun x h1 h2 =>
    ⟨h2, fun k hk _ b => by
      linarith [norm_le_norm_add_norm_sub' x (k.1.2 + endShift P.halfLength b),
        norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
        (P.norm_couples k hk).1, P.radius_pos]⟩
  have hzero : ∀ a s (z : ℂ), |z.im| ≤ κ → ∃ o, ∃ x ∈ P.stageBase ε i o, (o = some a ∨ o = none ∧
      |(x - (q a).1.1.2).im| ≤ 3 * ε ∧ ‖x‖ ≤ 1 - P.radius / 2) ∧
      P.stagePiece ε δ i q j g o (x, 0) = P.turnedSocket ε δ (j a s) (!s) (q a) (z, 0) ∧
      ∀ v, P.stagePiece ε δ i q j g o (x, v) =
        P.turnedSocket ε δ (j a s) (!s) (q a) (z, socketFibre s v) := fun a s z hz => by
    obtain ⟨o, x, hx, h1, hv⟩ := exists_socketBase_row hε hεr hδ hδr hq hg a s (hz.trans hκ3)
    exact ⟨o, x, hx, h1, by simpa [socketFibre] using hv 0, hv⟩
  have hsmem : ∀ a s (z : ℂ), |z.im| ≤ κ →
      P.turnedSocket ε δ (j a s) (!s) (q a) (z, 0) ∈ P.stage ε i := fun a s z hz => by
    obtain ⟨o, x, hx, -, h0, -⟩ := hzero a s z hz
    rw [← h0, ← iUnion_stageBase (δ := δ) (j := j) (g := g) hq hall]
    exact mem_iUnion.2 ⟨o, x, hx, rfl⟩
  have hle : closedBall (0 : ℂ) κ ⊆ closedBall 0 κ₁ := closedBall_subset_closedBall hκ1
  have huniq : ∀ s ∈ P.stage ε i, ∀ x v w : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ → ‖w‖ ≤ κ →
      N (s, w) = P.toFun i (x, v) → ‖x‖ ≤ 1 ∧ s = P.toFun i (x, 0) := by
    intro s hs x v w hx hv hw he
    rw [← iUnion_stageBase (δ := δ) (j := j) (g := g) hq hall] at hs
    obtain ⟨o, y, hy, rfl⟩ := mem_iUnion.1 hs
    rw [hNv o y hy w (hw.trans hκ1)] at he
    obtain ⟨rfl, rfl⟩ := hrim o y hy x (hx.trans_lt (hκ2 o)) w v (hw.trans_lt (hκ2 o))
      (hv.trans_lt (hκ2 o)) he
    exact ⟨hy.1, stagePiece_zero none y⟩
  refine ⟨N, κ, hκ, by simp, 
    fun a => isCrossing_turnedSocket hε hεr hδ hδr hsock hq hqi hg a hκ hκ3,
    ?_, hS, hNc.mono (prod_mono Subset.rfl hle), hNi.mono (prod_mono Subset.rfl hle), hN0,
    fun a s z hz => hsmem a s z hz, fun a s z v hz hv => ?_, fun x hx hx1 => ?_, huniq,
    fun a s z x hz hx he => ?_⟩
  · intro a b hab s s' z z' hz hz' he
    obtain ⟨o, x, hx, h1, h0, -⟩ := hzero a s z hz
    obtain ⟨o', y, hy, h1', h0', -⟩ := hzero b s' z' hz'
    rw [← h0, ← h0'] at he
    have hrow := (P.rows _ (q a).2 _ (q b).2).1 ((hq a).trans (hq b).symm)
      fun hh => hab (hqi (Subtype.ext hh))
    have hfar : ∀ x : ℂ, |(x - (q a).1.1.2).im| ≤ 3 * ε →
        |(x - (q b).1.1.2).im| ≤ 3 * ε → False := by
      intro x ha hb
      simp only [sub_im] at ha hb hrow
      have := abs_sub_le (q a).1.1.2.im x.im (q b).1.1.2.im
      rw [abs_sub_comm _ x.im] at this
      linarith
    rcases stagePiece_zero_cases hε hεr hq hqi hx hy he with ⟨rfl, rfl, rfl⟩ |
        ⟨c, rfl, rfl, -⟩ | ⟨c, ⟨e, rfl, rfl, h2, -, rfl⟩ | ⟨e, rfl, rfl, h2, -, rfl⟩⟩
    · simp only [reduceCtorEq, false_or, true_and] at h1 h1'
      exact hfar x h1.1 h1'.1
    · simp at h1 h1'
      exact hab (h1.symm.trans h1')
    · simp only [reduceCtorEq, false_or, true_and, Option.some.injEq, false_and, or_false] at h1 h1'
      subst h1'
      exact hfar _ h1.1 (footPlace_mem_kept hε hεr (q c).2 e h2).2.2
    · simp only [reduceCtorEq, false_or, true_and, Option.some.injEq, false_and, or_false] at h1 h1'
      subst h1
      exact hfar _ (footPlace_mem_kept hε hεr (q c).2 e h2).2.2 h1'.1
  · obtain ⟨o, y, hy, -, h0, hyv⟩ := hzero a s z hz
    rw [← h0, hNv o y hy v (hv.trans hκ1), hyv]
  · have hxk := hkept x hx hx1
    have h1 : rimWeight P.radius x = 1 := rimWeight_eq_one P.radius_pos (by linarith)
    have h2 : g x = -1 := hg.rim x hxk (by linarith [P.radius_pos])
    have hfix : ∀ v : ℂ, P.stagePiece ε δ i q j g none (x, v) =
        P.toFun i (x, ⟨v.re, -1 * v.im⟩) := fun v => by
      simp only [stagePiece, h1, h2, blendSqueeze]
      congr 2
      refine Complex.ext ?_ ?_ <;> simp
    refine ⟨P.mem_stage_iff.2 (Or.inl ⟨x, hxk, rfl⟩), fun v hv => ?_⟩
    have := hNv none x hxk v (hv.trans hκ1)
    rw [stagePiece_zero] at this
    rw [this, hfix v]
  · have hm := hsmem a s z hz
    have h1 := (huniq _ hm x 0 0 hx (by simpa using hκ.le) (by simpa using hκ.le)
      (by rw [hN0 _ hm]; exact he)).1
    have hxk := hkept x (by linarith [(abs_le.1 hx).1]) h1
    obtain ⟨o, y, hy, h3, h0, -⟩ := hzero a s z hz
    rw [← h0] at he
    replace he : P.stagePiece ε δ i q j g o (y, 0) = P.stagePiece ε δ i q j g none (x, 0) :=
      he.trans (stagePiece_zero none x).symm
    have hsmall : ‖x‖ ≤ 1 - P.radius / 2 := by
      rcases stagePiece_zero_cases hε hεr hq hqi hy hxk he with ⟨rfl, -, rfl⟩ |
          ⟨c, -, h4, -⟩ | ⟨c, ⟨e, -, h4, -⟩ | ⟨e, -, rfl, h4, -, rfl⟩⟩
      · simp only [reduceCtorEq, false_or, true_and] at h3
        exact h3.2
      · simp at h4
      · simp at h4
      · exact (footPlace_mem_kept hε hεr (q c).2 e h4).2.1
    linarith [(abs_le.1 hx).1, P.radius_pos]

/-- **The frame of a stage of paired discs.** -/
theorem exists_pairedFrame [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius)
    (hδ : 0 < δ) (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    (hq : ∀ a, (q a).1.1.1 = i) (hqi : Injective q)
    (hall : ∀ k ∈ P.couples, k.1.1 = i → ∃ a, (q a).1 = k) (j : Fin n → Bool → ℤ) :
    ∃ (N : M × ℂ → M) (κ : ℝ), IsStageFrame J (P.toFun i) (-1)
      (fun a s => P.turnedSocket ε δ (j a s) (!s) (q a)) pairedCentre (pairedLine δ) (P.stage ε i)
      N κ := by
  rcases P.couples.eq_empty_or_nonempty with he | ⟨k, hk⟩
  · have hno : ∀ k : {k // k ∈ P.couples}, False := fun k => by simpa [he] using k.2
    obtain ⟨N, κ, h⟩ := exists_pairedFrame_of_le_one (δ := min δ 1) hε hεr (lt_min hδ one_pos)
      ((min_le_left _ _).trans hδr) (min_le_right _ _) (fun k => (hno k).elim) hq hqi hall j
    exact ⟨N, κ, { h with
      crossing := fun a => (hno (q a)).elim
      disjoint := fun a => (hno (q a)).elim
      socket_mem := fun a => (hno (q a)).elim
      socket_eq := fun a => (hno (q a)).elim
      rim_socket := fun a => (hno (q a)).elim }⟩
  · exact exists_pairedFrame_of_le_one hε hεr hδ hδr
      (by linarith [(P.norm_couples k hk).1, norm_nonneg k.1.2, P.halfLength_pos]) hsock hq
      hqi hall j

end PairedDiscs

end DiscEmbedding
