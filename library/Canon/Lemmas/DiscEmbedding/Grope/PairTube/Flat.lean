import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Band
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Basic
import Canon.Lemmas.DiscEmbedding.Grope.FlatNegligible
import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph

/-!
# First stages are flat surfaces

The tube of a couple is regular along itself, so near each point of a first stage off its rim the
stage is the zero section of a chart: of the disc away from the holes, of the tube elsewhere.

## Main results

* `DiscEmbedding.PairedDiscs.exists_band_tubeMap`: the tube is injective near itself.
* `DiscEmbedding.PairedDiscs.isFlatAt_stages`: the stages are flat off the rims.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A complex number in polar coordinates counted in turns. -/
theorem exists_polarPoint_eq (a : ℂ) : ∃ θ : ℝ, polarPoint (‖a‖, θ) = a := by
  refine ⟨arg a / (2 * Real.pi), ?_⟩
  rw [polarPoint, circlePoint, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  exact norm_mul_exp_arg_mul_I a

/-- A regular map which reads a set as its zero section near a point is a flat chart. -/
theorem isFlatAt_of_eventually [IsManifold J ∞ M] {f : ℂ × ℂ → M} {U : Set (ℂ × ℂ)} {C : Set M}
    {z : ℂ} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ f U) (hz : (z, (0 : ℂ)) ∈ U)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J f (z, 0))) (hint : f (z, 0) ∈ J.interior M)
    (h : ∀ᶠ q in 𝓝 (z, 0), f q ∈ C ↔ q.2 = 0) : IsFlatAt C (f (z, 0)) := by
  obtain ⟨e, he, -, heq⟩ := exists_openPartialHomeomorph hU hf hz hbij hint
  obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 h
  refine ⟨(Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph.trans (e.restrOpen W hWo),
    ?_, fun q hq => ?_⟩
  · have h1 : e (z, 0) = f (z, 0) := heq he
    rw [← h1]
    simpa using ⟨e.map_source he, by rwa [e.left_inv he]⟩
  · simp at hq
    have h1 : e (q.2, q.1) = f (q.2, q.1) := heq hq.1
    show e (q.2, q.1) ∈ C ↔ _
    rw [h1]
    exact hW hq.2

namespace PairedDiscs

variable {ι : Type*} (P : PairedDiscs J M ι) {k k' : (ι × ℂ) × (ι × ℂ)} {ε : ℝ}

/-- Half a segment is longer than a radius. -/
theorem radius_lt_halfLength (h : k ∈ P.couples) : P.radius < P.halfLength := by
  obtain ⟨h1, -⟩ := P.mem_pairs k h true
  obtain ⟨h2, -⟩ := P.mem_pairs k h false
  have hne : endPair P.halfLength k true ≠ endPair P.halfLength k false := fun he => by
    have := congrArg (fun q => q.1.2) he
    simp [endPair, endShift, CharZero.eq_neg_self_iff, P.halfLength_pos.ne'] at this
  have h3 := (P.separated _ h1 _ h2).1 rfl hne
  simp [endPair, endShift] at h3
  rw [← two_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos P.halfLength_pos] at h3
  norm_num at h3
  linarith

/-- Where the tube of a couple is a regular map inside the thickened second sheet. -/
def tubeDomain (ε : ℝ) (k : (ι × ℂ) × (ι × ℂ)) : Set (ℂ × ℂ) :=
  (fun p => (k.2.2, (0 : ℂ)) + PairTube.tubeModel ε P.halfLength p) ⁻¹'
      (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius) ∩
    fderiv ℝ (PairTube.tubeModel ε P.halfLength) ⁻¹'
      range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ))

theorem isOpen_tubeDomain : IsOpen (P.tubeDomain ε k) :=
  ((isOpen_ball.prod isOpen_ball).preimage
    (continuous_const.add (PairTube.contDiff_tubeModel ε P.halfLength).continuous)).inter
    ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℂ × ℂ)).preimage
      ((PairTube.contDiff_tubeModel ε P.halfLength).continuous_fderiv (by simp)))

theorem add_mem_tubeDomain {p : ℂ × ℂ} (hp : p ∈ P.tubeDomain ε k) {n : ℂ}
    (hn : n ∈ circlePeriods) : (p.1 + n, p.2) ∈ P.tubeDomain ε k := by
  have hper : (fun x => PairTube.tubeModel ε P.halfLength (x + (n, 0))) =
      PairTube.tubeModel ε P.halfLength := funext fun x => by
    rw [← PairTube.tubeModel_add ε P.halfLength hn (z := x.1) (w := x.2)]
    exact congrArg _ (Prod.ext rfl (add_zero _))
  have he : (p.1 + n, p.2) = p + (n, 0) := Prod.ext rfl (add_zero _).symm
  refine ⟨?_, ?_⟩
  · simpa [PairTube.tubeModel_add ε P.halfLength hn] using hp.1
  · show fderiv ℝ (PairTube.tubeModel ε P.halfLength) (p.1 + n, p.2) ∈
      range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ))
    rw [he, ← fderiv_comp_add_right, hper]
    exact hp.2

theorem contMDiffOn_tubeMap :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (P.tubeMap ε k) (P.tubeDomain ε k) :=
  (P.contMDiffOn k.2.1).comp
    (contDiff_const.add (PairTube.contDiff_tubeModel ε P.halfLength)).contMDiff.contMDiffOn
    fun _ hp => hp.1

theorem bijective_mfderiv_tubeMap {p : ℂ × ℂ} (hp : p ∈ P.tubeDomain ε k) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (P.tubeMap ε k) p) := by
  have hd := contDiff_const (c := (k.2.2, (0 : ℂ))) |>.add
    (PairTube.contDiff_tubeModel ε P.halfLength)
  show Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J
    (P.toFun k.2.1 ∘ fun p => (k.2.2, (0 : ℂ)) + PairTube.tubeModel ε P.halfLength p) p)
  rw [mfderiv_comp p (((P.contMDiffOn k.2.1).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp.1)).mdifferentiableAt (by simp))
    (hd.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, fderiv_const_add]
  obtain ⟨E, hE⟩ := hp.2
  refine (P.bijective_mfderiv _ _ hp.1).comp ?_
  rw [← hE]
  exact E.bijective

theorem tubeMap_mem_interior {p : ℂ × ℂ} (hp : p ∈ P.tubeDomain ε k) :
    P.tubeMap ε k p ∈ J.interior M :=
  P.mem_interior _ _ hp.1

theorem mk_zero_mem_tubeDomain (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℂ}
    (hz : |z.im| ≤ 2) : (z, (0 : ℂ)) ∈ P.tubeDomain ε k :=
  ⟨P.mem_domain_tube hε hεr h hz,
    (LinearEquiv.ofBijective
      (fderiv ℝ (PairTube.tubeModel ε P.halfLength) (z, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
      (PairTube.bijective_fderiv_tubeModel hε P.halfLength_pos z)).toContinuousLinearEquiv, rfl⟩

theorem tubeMap_add (p : ℂ × ℂ) {n : ℂ} (hn : n ∈ circlePeriods) :
    P.tubeMap ε k (p.1 + n, p.2) = P.tubeMap ε k p := by
  simp only [tubeMap, PairTube.tubeModel_add ε P.halfLength hn]

/-- A tube is injective modulo turns near itself. -/
theorem exists_band_tubeMap [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) :
    ∃ η > 0, PairTube.band (-2) 2 η ⊆ P.tubeDomain ε k ∧
      ∀ p ∈ PairTube.band (-2) 2 η, ∀ q ∈ PairTube.band (-2) 2 η,
        P.tubeMap ε k p = P.tubeMap ε k q ↔ p.2 = q.2 ∧ q.1 - p.1 ∈ circlePeriods :=
  PairTube.exists_band_injective P.isOpen_tubeDomain P.contMDiffOn_tubeMap
    (fun _ hp => P.bijective_mfderiv_tubeMap hp) (fun _ hp _ hn => P.add_mem_tubeDomain hp hn)
    (fun p _ hn => P.tubeMap_add p hn)
    (fun z hz => P.mk_zero_mem_tubeDomain hε hεr h (abs_le.2 hz))
    (fun z z' hz hz' he => (P.eq_of_tube_tube hε hεr h h (abs_le.2 hz) (abs_le.2 hz') he).2)
    (by norm_num)

/-- Beyond a foot the core of a tube runs in the first sheet, outside the hole. -/
theorem exists_kept_of_tubeMap (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℂ}
    (hz : 1 ≤ |z.im|) (hz' : |z.im| ≤ 2) :
    ∃ x ∈ P.kept ε k.1.1, P.toFun k.1.1 (x, 0) = P.tubeMap ε k (z, 0) := by
  obtain ⟨b, a, ha, hmap⟩ : ∃ b a, ‖a‖ = ε * (1 + z.im ^ 2) ∧
      P.tubeMap ε k (z, 0) = P.toFun k.2.1 (k.2.2 + endShift P.halfLength b, sheetFlip b a) := by
    rcases le_abs.1 hz with h1 | h1
    · refine ⟨true, _, norm_tubeFibre hε z.im z.re, ?_⟩
      simp [tubeMap, PairTube.tubeModel_of_three_quarters_lt ε P.halfLength
        (p := (z, 0)) (show 3 / 4 < z.im by linarith), endShift, sheetFlip]
    · refine ⟨false, (starRingEnd ℂ) (polarPoint (ε * (1 + z.im ^ 2), z.re + 1 / 2)),
        by rw [RCLike.norm_conj, norm_tubeFibre hε], ?_⟩
      simp [tubeMap, PairTube.tubeModel_of_lt_neg ε P.halfLength
        (p := (z, 0)) (show z.im < -(3 / 4) by linarith), endShift, sheetFlip]
  obtain ⟨hb, hs⟩ := P.mem_pairs k h b
  have hsq : 1 ≤ z.im ^ 2 ∧ z.im ^ 2 ≤ 4 :=
    ⟨by nlinarith [sq_abs z.im], by nlinarith [sq_abs z.im, abs_nonneg z.im]⟩
  have har : ‖a‖ < P.radius := by rw [ha]; nlinarith
  refine ⟨k.1.2 + endShift P.halfLength b + a, ⟨?_, fun k' h' hi b' => ?_⟩, ?_⟩
  · linarith [norm_add_le (k.1.2 + endShift P.halfLength b) a,
      norm_add_le k.1.2 (endShift P.halfLength b), norm_endShift P.halfLength_pos.le b,
      (P.norm_couples k h).1]
  · by_cases hk : (k', b') = (k, b)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
      rw [add_sub_cancel_left, ha]
      nlinarith
    · have hne : endPair P.halfLength k b ≠ endPair P.halfLength k' b' := fun he => hk <| by
        obtain rfl : k' = k := by
          by_contra hne
          have h6 := congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2.im) he
          simp [endPair, im_endShift] at h6
          have h5 := (P.rows k' h' k h).1 hi hne
          simp [h6] at h5
          linarith [P.radius_pos]
        refine Prod.ext rfl ?_
        have h6 := congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2) he
        cases b <;> cases b' <;>
          simp [endPair, endShift, CharZero.eq_neg_self_iff, CharZero.neg_eq_self_iff,
            P.halfLength_pos.ne'] at h6 ⊢
      have h7 := (P.separated _ hb _ (P.mem_pairs k' h' b').1).1 hi.symm hne
      simp only [endPair] at h7
      have h8 := norm_sub_norm_le
        (k.1.2 + endShift P.halfLength b - (k'.1.2 + endShift P.halfLength b')) (-a)
      rw [norm_neg, sub_neg_eq_add, show k.1.2 + endShift P.halfLength b -
        (k'.1.2 + endShift P.halfLength b') + a = k.1.2 + endShift P.halfLength b + a -
          (k'.1.2 + endShift P.halfLength b') by ring] at h8
      linarith
  · have hp := P.plumbed _ hb a 0 har (by simpa using P.radius_pos)
    rw [hs] at hp
    simp only [endPair, sheetFlip_zero, add_zero] at hp
    rw [hp, hmap]

theorem tubeMap_mem_stages (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z : ℂ}
    (hz : |z.im| ≤ 2) : P.tubeMap ε k (z, 0) ∈ ⋃ i, P.stage ε i := by
  refine mem_iUnion.2 ⟨k.1.1, P.mem_stage_iff.2 ?_⟩
  rcases le_or_gt |z.im| 1 with h1 | h1
  · exact Or.inr ⟨k, h, rfl, z, h1, rfl⟩
  · exact Or.inl (P.exists_kept_of_tubeMap hε hεr h h1.le hz)

/-- The foot of a tube at a hole. -/
theorem exists_tubeMap_eq_foot (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples)
    (b : Bool) {a : ℂ} (ha : ‖a‖ = 2 * ε) :
    ∃ z : ℂ, |z.im| = 1 ∧
      P.tubeMap ε k (z, 0) = P.toFun k.1.1 (k.1.2 + endShift P.halfLength b + a, 0) := by
  obtain ⟨θ, hθ⟩ := exists_polarPoint_eq (sheetFlip b a)
  rw [PlumbedDiscs.norm_sheetFlip, ha, show (2 : ℝ) * ε = ε * (1 + 1) by ring] at hθ
  obtain ⟨hb, hs⟩ := P.mem_pairs k h b
  have hp := P.plumbed _ hb a 0 (by rw [ha]; linarith [P.radius_pos]) (by simpa using P.radius_pos)
  rw [hs] at hp
  simp only [endPair, sheetFlip_zero, add_zero] at hp
  cases b
  · refine ⟨((θ - 1 / 2 : ℝ) : ℂ) - I, by simp, ?_⟩
    rw [tubeMap, PairTube.tubeModel_of_lt_neg ε P.halfLength
      (p := (((θ - 1 / 2 : ℝ) : ℂ) - I, 0)) (by norm_num), hp]
    congr 1
    refine Prod.ext (by simp [endShift, sub_eq_add_neg]) ?_
    simpa [sheetFlip, show (1 : ℝ) + 1 = 2 by norm_num] using hθ
  · refine ⟨(θ : ℂ) + I, by simp, ?_⟩
    rw [tubeMap, PairTube.tubeModel_of_three_quarters_lt ε P.halfLength
      (p := ((θ : ℂ) + I, 0)) (by norm_num), hp]
    congr 1
    refine Prod.ext (by simp [endShift]) ?_
    simpa [sheetFlip, show (1 : ℝ) + 1 = 2 by norm_num] using hθ

/-- Near a kept point off the holes and the rim the stages are the disc. -/
theorem eventually_mem_stages_iff (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius) {i : ι} {x : ℂ}
    (hx : ‖x‖ < 1) (hh : ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
      2 * ε < ‖x - (k.1.2 + endShift P.halfLength b)‖) :
    ∀ᶠ q in 𝓝 (x, (0 : ℂ)), P.toFun i q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0 := by
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0), ‖q.1‖ < 1 :=
    (continuous_fst.norm.tendsto' _ _ rfl).eventually_lt_const hx
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0), ‖q.2‖ < ε :=
    (continuous_snd.norm.tendsto' _ _ norm_zero).eventually_lt_const hε
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (x, 0), ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
      2 * ε < ‖q.1 - (k.1.2 + endShift P.halfLength b)‖ := by
    refine (P.couples.eventually_all).2 fun k hk => ?_
    by_cases hi : k.1.1 = i
    · simp only [hi, forall_const, eventually_all]
      exact fun b => ((continuous_fst.sub continuous_const).norm.tendsto' _ _ rfl).eventually_const_lt
        (hh k hk hi b)
    · exact .of_forall fun _ h => absurd h hi
  filter_upwards [h1, h2, h3] with ⟨y, v⟩ hy hv hk
  dsimp only at hy hv hk ⊢
  refine ⟨fun hq => ?_, fun hv0 => mem_iUnion.2 ⟨i, P.mem_stage_iff.2 (Or.inl
    ⟨y, ⟨hy.le, fun k h hi b => (hk k h hi b).le⟩, by rw [hv0]⟩)⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨x', hx', he⟩ | ⟨k, h, -, z, hz, he⟩ := P.mem_stage_iff.1 hj
  · obtain ⟨-, -, h0⟩ | ⟨pq, hpq, ⟨hi, -, h4, -⟩ | ⟨-, hi, h4, -⟩⟩ := PlumbedDiscs.eq_cases
      (mem_closedBall_zero_iff.2 hx'.1) (mem_closedBall_zero_iff.2 hy.le)
      (by simpa using P.radius_pos) (show ‖v‖ < P.radius by linarith) he
    · exact h0.symm
    · obtain ⟨k, hk', b, rfl⟩ := P.exists_couple pq hpq
      exfalso
      have h5 := hx'.2 k hk' hi b
      simp [h4, endPair, PlumbedDiscs.norm_sheetFlip] at h5
      linarith
    · obtain ⟨k, hk', b, rfl⟩ := P.exists_couple pq hpq
      exfalso
      have h5 := hk k hk' hi b
      simp [h4, endPair, sheetFlip_zero] at h5
      linarith
  · exfalso
    rcases P.eq_cases_of_tubeCore hε hεr h (hz.trans one_le_two)
        (mem_closedBall_zero_iff.2 hy.le) (show ‖v‖ < P.radius by linarith) he
      with ⟨-, -, h4⟩ | ⟨b, h4, h5, -⟩
    · rw [h4, norm_tubeFibre hε] at hv
      nlinarith [sq_nonneg z.im]
    · have h6 := hk k h h4.symm b
      rw [h5] at h6
      have : z.im ^ 2 ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im]
      nlinarith

/-- Near the core of a tube the stages are the tube. -/
theorem eventually_tubeMap_mem_stages_iff [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε)
    (hεr : 16 * ε ≤ P.radius) (h : k ∈ P.couples) {z₀ : ℂ} (hz₀ : |z₀.im| ≤ 1) :
    ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), P.tubeMap ε k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0 := by
  obtain ⟨η, hη, -, hinj⟩ := P.exists_band_tubeMap hε hεr h
  have hT := (PairTube.contDiff_tubeModel ε P.halfLength).continuous
  have hT0 := PairTube.tubeModel_zero ε P.halfLength z₀
  have hpos : 0 < ‖(PairTube.tubeModel ε P.halfLength (z₀, 0)).2‖ := by
    rw [hT0, norm_tubeFibre hε]; positivity
  have hlt : ∀ t : ℝ, t < 1 → |z₀.im| ≤ t →
      ‖(PairTube.tubeModel ε P.halfLength (z₀, 0)).2‖ < 2 * ε := fun t ht htz => by
    rw [hT0, norm_tubeFibre hε]
    have : z₀.im ^ 2 < 1 := by nlinarith [sq_abs z₀.im, abs_nonneg z₀.im]
    nlinarith
  have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (z₀, 0),
      ‖(PairTube.tubeModel ε P.halfLength q).1‖ < P.halfLength + P.radius ∧
      |(PairTube.tubeModel ε P.halfLength q).1.im| < P.radius ∧
      ‖(PairTube.tubeModel ε P.halfLength q).2‖ < P.radius ∧
      0 < ‖(PairTube.tubeModel ε P.halfLength q).2‖ := by
    refine (((hT.fst.norm.tendsto' _ _ rfl).eventually_lt_const ?_).and
      (((continuous_abs.comp (continuous_im.comp hT.fst)).tendsto' _ _ rfl).eventually_lt_const ?_
      |>.and (((hT.snd.norm.tendsto' _ _ rfl).eventually_lt_const ?_).and
        ((hT.snd.norm.tendsto' _ _ rfl).eventually_const_lt hpos))))
    · rw [hT0]; exact P.norm_ofReal_mul_step_lt z₀.im
    · simp [hT0, P.radius_pos]
    · rw [hT0]; exact P.norm_tubeFibre_lt hε hεr (hz₀.trans one_le_two) _
  have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (z₀, 0),
      |q.1.im| < 2 ∧ ‖q.2‖ < η ∧ |q.2.im| < P.radius ∧ |q.2.re| < P.halfLength :=
    (((continuous_abs.comp (continuous_im.comp continuous_fst)).tendsto' _ _ rfl).eventually_lt_const
      (show |z₀.im| < 2 by linarith)).and
    (((continuous_snd.norm.tendsto' _ _ norm_zero).eventually_lt_const hη).and
    ((((continuous_abs.comp (continuous_im.comp continuous_snd)).tendsto' _ _
      (by simp)).eventually_lt_const P.radius_pos).and
    (((continuous_abs.comp (continuous_re.comp continuous_snd)).tendsto' _ _
      (by simp)).eventually_lt_const P.halfLength_pos)))
  have e3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (z₀, 0),
      (|z₀.im| < 1 → ‖(PairTube.tubeModel ε P.halfLength q).2‖ < 2 * ε) ∧
        (|z₀.im| = 1 → 3 / 4 < |q.1.im|) := by
    refine Eventually.and ?_ ?_
    · by_cases hc : |z₀.im| < 1
      · simp only [hc, forall_const]
        exact (hT.snd.norm.tendsto' _ _ rfl).eventually_lt_const (hlt _ hc le_rfl)
      · exact .of_forall fun _ h' => absurd h' hc
    · by_cases hc : |z₀.im| = 1
      · simp only [hc, forall_const]
        exact ((continuous_abs.comp (continuous_im.comp continuous_fst)).tendsto' _ _
          rfl).eventually_const_lt (show 3 / 4 < |z₀.im| by rw [hc]; norm_num)
      · exact .of_forall fun _ h' => absurd h' hc
  filter_upwards [e1, e2, e3] with q ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2⟩
  refine ⟨fun hq => ?_, fun hq0 => ?_⟩
  swap
  · obtain ⟨z, w⟩ := q
    obtain rfl : w = 0 := hq0
    exact P.tubeMap_mem_stages hε hεr h b1.le
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  have hmap : P.tubeMap ε k q = P.toFun k.2.1
      (k.2.2 + (PairTube.tubeModel ε P.halfLength q).1,
        (PairTube.tubeModel ε P.halfLength q).2) := by
    rw [tubeMap]
    congr 1
    exact Prod.ext rfl (zero_add _)
  rw [hmap] at hj hq
  obtain ⟨x', hx', he⟩ | ⟨k', h', -, z, hz, he⟩ := P.mem_stage_iff.1 hj
  · rcases P.eq_cases_of_segment h a1 a2 a3 (mem_closedBall_zero_iff.2 hx'.1)
        (by simpa using P.radius_pos) he.symm with ⟨-, -, h0⟩ | ⟨b, h1, h2, h3, -⟩
    · rw [← h0, norm_zero] at a4
      exact absurd a4 (lt_irrefl 0)
    · rw [sheetFlip_zero, add_zero] at h3
      rcases hz₀.lt_or_eq with hc | hc
      · have h5 := hx'.2 k h h1.symm b
        rw [h2, add_sub_cancel_left, PlumbedDiscs.norm_sheetFlip] at h5
        linarith [c1 hc]
      · obtain ⟨b4, b5⟩ := abs_lt.1 b4
        rcases lt_abs.1 (c2 hc) with hh | hh
        · rw [PairTube.tubeModel_of_three_quarters_lt ε P.halfLength hh] at h3
          cases b <;> simp [endShift, Complex.ext_iff] at h3 ⊢
          · linarith [h3.1]
          · exact h3
        · rw [PairTube.tubeModel_of_lt_neg ε P.halfLength (show q.1.im < -(3 / 4) by linarith)] at h3
          cases b <;> simp [endShift, Complex.ext_iff] at h3 ⊢
          · exact h3
          · linarith [h3.1]
  · rw [P.tubeMap_zero z] at he
    rcases P.eq_cases_of_segment h a1 a2 a3
        (P.add_mem_closedBall_snd h' (P.norm_ofReal_mul_step_lt z.im))
        (P.norm_tubeFibre_lt hε hεr (hz.trans one_le_two) _) he.symm
      with ⟨h1, h2, h3⟩ | ⟨b, h1, h2, -⟩
    · obtain rfl : k' = k := by
        by_contra hne
        have h5 := (P.rows k' h' k h).2.1 h1 hne
        have h6 := congrArg Complex.im h2
        simp only [add_im, ofReal_im, add_zero] at h6
        rw [sub_im, h6, add_sub_cancel_left] at h5
        linarith [P.radius_pos]
      have hd := abs_lt.1 b1
      refine ((hinj q ⟨⟨by linarith [hd.1], by linarith [hd.2]⟩, b2⟩ (z, 0)
        ⟨⟨by linarith [(abs_le.1 hz).1], by linarith [(abs_le.1 hz).2]⟩, by simpa using hη⟩).1
          ?_).1
      rw [hmap, P.tubeMap_zero z, h3, h2]
    · exfalso
      have h5 := (P.rows k h k' h').2.2 h1.symm
      have h6 := congrArg Complex.im h2
      simp only [add_im, ofReal_im, im_endShift, add_zero] at h6
      have h7 : |(sheetFlip b (PairTube.tubeModel ε P.halfLength q).2).im| < P.radius :=
        (abs_im_le_norm _).trans_lt (by rwa [PlumbedDiscs.norm_sheetFlip])
      rw [sub_im, lt_abs] at h5
      rw [abs_lt] at h7
      rcases h5 with h5 | h5 <;> linarith [P.radius_pos]

/-- **The stages are flat off their rims.** -/
theorem isFlatAt_stages [T2Space M] [IsManifold J ∞ M] (hε : 0 < ε) (hεr : 16 * ε ≤ P.radius)
    {i : ι} {y : M} (hy : y ∈ P.stage ε i) (hr : y ∉ P.rim i) :
    IsFlatAt (⋃ j, P.stage ε j) y := by
  have htube : ∀ k ∈ P.couples, ∀ z : ℂ, |z.im| ≤ 1 →
      IsFlatAt (⋃ j, P.stage ε j) (P.tubeMap ε k (z, 0)) := fun k h z hz => by
    have hd := P.mk_zero_mem_tubeDomain hε hεr h (hz.trans one_le_two)
    exact isFlatAt_of_eventually P.isOpen_tubeDomain P.contMDiffOn_tubeMap hd
      (P.bijective_mfderiv_tubeMap hd) (P.tubeMap_mem_interior hd)
      (P.eventually_tubeMap_mem_stages_iff hε hεr h hz)
  obtain ⟨x, hx, rfl⟩ | ⟨k, h, -, z, hz, rfl⟩ := P.mem_stage_iff.1 hy
  · have hx1 : ‖x‖ < 1 := hx.1.lt_of_ne fun he =>
      hr ⟨x, mem_sphere_zero_iff_norm.2 he, rfl⟩
    by_cases hh : ∀ k ∈ P.couples, k.1.1 = i → ∀ b,
        2 * ε < ‖x - (k.1.2 + endShift P.halfLength b)‖
    · exact isFlatAt_of_eventually (isOpen_ball.prod isOpen_ball) (P.contMDiffOn i)
        (P.mk_zero_mem_domain hx.1) (P.bijective_mfderiv i _ (P.mk_zero_mem_domain hx.1))
        (P.mem_interior i _ (P.mk_zero_mem_domain hx.1))
        (P.eventually_mem_stages_iff hε hεr hx1 hh)
    · push Not at hh
      obtain ⟨k, h, rfl, b, hb⟩ := hh
      obtain ⟨z, hz, he⟩ := P.exists_tubeMap_eq_foot hε hεr h b
        (le_antisymm hb (hx.2 k h rfl b))
      rw [add_sub_cancel] at he
      exact he ▸ htube k h z hz.le
  · exact htube k h z hz

end PairedDiscs

end DiscEmbedding
