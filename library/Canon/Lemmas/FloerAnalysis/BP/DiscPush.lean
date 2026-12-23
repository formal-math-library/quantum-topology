/-
Paths pushed radially to the rim of a disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.LogHomotopy
import Canon.Lemmas.Jordan.Arc

/-!
# Paths pushed to the rim of a disc

In a disc whose centre is the only point that a map sends to a set which is to be avoided, paths
which miss the centre are pushed radially to the rim.  A path which ends at the centre is pushed
to one which stays off the open disc, runs round on the rim and goes in along a fixed radius: the
winding of its last part is absorbed by its end.

## Main definitions and results

* `FloerAnalysis.BP.pushMap χ a R t`: the radial push.
* `FloerAnalysis.BP.isAvoidingHomotopic_push`: paths off the centre.
* `FloerAnalysis.BP.exists_push_into_centre`: paths into the centre.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Real

namespace FloerAnalysis.BP

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {χ : ℂ → S} {a : ℂ} {R : ℝ}

open Classical in
/-- At time `t` the radii in the disc `χ` of centre `a` are the combinations, with weight `t`, of
the old ones and `R`; the points outside rest. -/
def pushMap (χ : ℂ → S) (a : ℂ) (R t : ℝ) (x : S) : S :=
  if x ∈ χ '' closedBall a R then
    χ (a + (((1 - t) * ‖invFunOn χ (closedBall a R) x - a‖ + t * R) /
      ‖invFunOn χ (closedBall a R) x - a‖) • (invFunOn χ (closedBall a R) x - a))
  else x

omit [TopologicalSpace S] in
/-- The push in the disc. -/
theorem pushMap_apply (hinj : InjOn χ (closedBall a R)) {t : ℝ} {v : ℂ} (hv : ‖v‖ ≤ R) :
    pushMap χ a R t (χ (a + v)) = χ (a + (((1 - t) * ‖v‖ + t * R) / ‖v‖) • v) := by
  have hm : a + v ∈ closedBall a R := by simpa [dist_eq_norm] using hv
  rw [pushMap, if_pos (mem_image_of_mem χ hm), hinj.leftInvOn_invFunOn hm, add_sub_cancel_left]

omit [TopologicalSpace S] in
/-- Outside the open disc the push is the identity. -/
theorem pushMap_of_notMem (hinj : InjOn χ (closedBall a R)) (hR : 0 < R) {t : ℝ} {x : S}
    (hx : x ∉ χ '' ball a R) : pushMap χ a R t x = x := by
  by_cases hm : x ∈ χ '' closedBall a R
  · obtain ⟨z, hz, rfl⟩ := hm
    have hn : ‖z - a‖ = R := by
      rcases (mem_closedBall.1 hz).lt_or_eq with h | h
      · exact absurd (mem_image_of_mem χ (mem_ball.2 h)) hx
      · rwa [← dist_eq_norm]
    conv_lhs => rw [← add_sub_cancel a z]
    rw [pushMap_apply hinj hn.le, hn, show (1 - t) * R + t * R = R by ring, div_self hR.ne',
      one_smul, add_sub_cancel]
  · exact if_neg hm

omit [TopologicalSpace S] in
/-- At time zero nothing moves. -/
theorem pushMap_zero (hinj : InjOn χ (closedBall a R)) {x : S} :
    pushMap χ a R 0 x = x := by
  by_cases hm : x ∈ χ '' closedBall a R
  · obtain ⟨z, hz, rfl⟩ := hm
    conv_lhs => rw [← add_sub_cancel a z]
    rw [pushMap_apply hinj (by rwa [← dist_eq_norm])]
    by_cases hzero : ‖z - a‖ = 0
    · rw [norm_eq_zero] at hzero
      simp [sub_eq_zero.1 hzero]
    · simp [div_self hzero]
  · exact if_neg hm

omit [TopologicalSpace S] in
/-- A point other than the centre is pushed to itself outside the closed disc, or to a point of
the disc other than the centre, which at time one is on the rim. -/
theorem pushMap_cases (hinj : InjOn χ (closedBall a R)) (hR : 0 < R) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : S} (hx : x ≠ χ a) :
    (x ∉ χ '' closedBall a R ∧ pushMap χ a R t x = x) ∨
      ∃ z ∈ closedBall a R, z ≠ a ∧ pushMap χ a R t x = χ z ∧ (t = 1 → z ∈ sphere a R) := by
  by_cases hm : x ∈ χ '' closedBall a R
  · obtain ⟨z, hz, rfl⟩ := hm
    have hv : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hx (h ▸ rfl))
    have hle : ‖z - a‖ ≤ R := by rwa [← dist_eq_norm]
    have hn : ‖(((1 - t) * ‖z - a‖ + t * R) / ‖z - a‖) • (z - a)‖ =
        (1 - t) * ‖z - a‖ + t * R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by nlinarith [ht.1, ht.2]) hv.le),
        div_mul_cancel₀ _ hv.ne']
    refine Or.inr ⟨_, ?_, ?_, by conv_lhs => rw [← add_sub_cancel a z, pushMap_apply hinj hle],
      fun h1 => ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
      nlinarith [ht.1, ht.2]
    · intro h
      rw [add_eq_left.1 h, norm_zero] at hn
      nlinarith [ht.1, ht.2]
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, hn, h1]
      ring
  · exact Or.inl ⟨hm, if_neg hm⟩

variable [T2Space S]

/-- The push is continuous in the time and the point, away from the centre. -/
theorem continuousOn_pushMap (hχ : ContinuousOn χ (closedBall a R))
    (hinj : InjOn χ (closedBall a R)) (hR : 0 < R) (ho : IsOpen (χ '' ball a R)) :
    ContinuousOn (fun p : ℝ × S => pushMap χ a R p.1 p.2) (Icc 0 1 ×ˢ {χ a}ᶜ) := by
  have hcl : IsClosed (χ '' closedBall a R) :=
    ((isCompact_closedBall a R).image_of_continuousOn hχ).isClosed
  set P := Icc (0 : ℝ) 1 ×ˢ ({χ a}ᶜ : Set S)
  have hu : P = (P ∩ {p | p.2 ∈ χ '' closedBall a R}) ∪ (P ∩ {p | p.2 ∉ χ '' ball a R}) := by
    rw [← inter_union_distrib_left, inter_eq_left.2 fun p _ => ?_]
    exact (em (p.2 ∈ χ '' ball a R)).imp (fun h => image_mono ball_subset_closedBall h) id
  have h1 : ContinuousOn (fun p : ℝ × S => pushMap χ a R p.1 p.2)
      (P ∩ {p | p.2 ∈ χ '' closedBall a R}) := by
    have hinv : ContinuousOn (fun p : ℝ × S => invFunOn χ (closedBall a R) p.2 - a)
        (P ∩ {p | p.2 ∈ χ '' closedBall a R}) :=
      ((Jordan.continuousOn_invFunOn (isCompact_closedBall a R) hχ hinj).comp
        continuous_snd.continuousOn fun p hp => hp.2).sub continuousOn_const
    have hne : ∀ p ∈ P ∩ {p | p.2 ∈ χ '' closedBall a R},
        ‖invFunOn χ (closedBall a R) p.2 - a‖ ≠ 0 := fun p hp => by
      obtain ⟨z, hz, hzp⟩ := hp.2
      rw [← hzp, hinj.leftInvOn_invFunOn hz, norm_ne_zero_iff, sub_ne_zero]
      exact fun h => hp.1.2 (hzp ▸ h ▸ rfl)
    have hin : ContinuousOn (fun p : ℝ × S => a + (((1 - p.1) *
        ‖invFunOn χ (closedBall a R) p.2 - a‖ + p.1 * R) /
        ‖invFunOn χ (closedBall a R) p.2 - a‖) • (invFunOn χ (closedBall a R) p.2 - a))
        (P ∩ {p | p.2 ∈ χ '' closedBall a R}) :=
      continuousOn_const.add ((((continuous_const.sub continuous_fst).continuousOn.mul hinv.norm).add
        (continuous_fst.continuousOn.mul continuousOn_const)).div hinv.norm hne |>.smul hinv)
    refine (hχ.comp hin fun p hp => ?_).congr fun p hp => if_pos hp.2
    have h0 : 0 < ‖invFunOn χ (closedBall a R) p.2 - a‖ :=
      (norm_nonneg _).lt_of_ne' (hne p hp)
    obtain ⟨z, hz, hzp⟩ := hp.2
    have hle : ‖invFunOn χ (closedBall a R) p.2 - a‖ ≤ R := by
      rw [← hzp, hinj.leftInvOn_invFunOn hz, ← dist_eq_norm]
      exact hz
    have h01 : 0 ≤ (1 - p.1) * ‖invFunOn χ (closedBall a R) p.2 - a‖ + p.1 * R := by
      nlinarith [hp.1.1.1, hp.1.1.2]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg h01 h0.le), div_mul_cancel₀ _ h0.ne']
    nlinarith [hp.1.1.1, hp.1.1.2]
  have h2 : ContinuousOn (fun p : ℝ × S => pushMap χ a R p.1 p.2)
      (P ∩ {p | p.2 ∉ χ '' ball a R}) :=
    continuous_snd.continuousOn.congr fun p hp => pushMap_of_notMem hinj hR hp.2
  intro p hp
  have hp' := hu.le hp
  rw [hu, continuousWithinAt_union]
  constructor
  · by_cases hm : p.2 ∈ χ '' closedBall a R
    · exact h1 p ⟨hp, hm⟩
    · exact continuousWithinAt_of_notMem_closure fun h' => hm
        (closure_minimal inter_subset_right (hcl.preimage continuous_snd) h')
  · by_cases hm : p.2 ∈ χ '' ball a R
    · exact continuousWithinAt_of_notMem_closure fun h' =>
        closure_minimal inter_subset_right (ho.isClosed_compl.preimage continuous_snd) h' hm
    · exact h2 p ⟨hp, hm⟩

variable {c : S → X} {A B : Set X}

/-- **Paths off the centre** are pushed out of the open disc. -/
theorem isAvoidingHomotopic_push (hχ : ContinuousOn χ (closedBall a R))
    (hinj : InjOn χ (closedBall a R)) (hR : 0 < R) (ho : IsOpen (χ '' ball a R))
    (hc : Continuous c) (hcA : ∀ x, c x ∈ A)
    (hcB : ∀ z ∈ closedBall a R, z ≠ a → c (χ z) ∉ B) {σ : ℝ → S}
    (hσ : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 ∉ χ '' ball a R) (h1 : σ 1 ∉ χ '' ball a R)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, σ s ≠ χ a) (hσB : ∀ s ∈ Ioo (0 : ℝ) 1, c (σ s) ∉ B) :
    IsAvoidingHomotopic A B (fun s => c (pushMap χ a R 1 (σ s))) (c ∘ σ) := by
  refine ⟨fun p => c (pushMap χ a R (1 - p.2) (σ p.1)), hc.comp_continuousOn
    ((continuousOn_pushMap hχ hinj hR ho).comp ((continuous_const.sub
      continuous_snd).continuousOn.prodMk (hσ.comp continuous_fst.continuousOn fun _ hp => hp.1))
      fun p hp => ⟨⟨sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩, hne _ hp.1⟩),
    fun s _ => ⟨by simp, by simp [pushMap_zero hinj]⟩,
    fun t _ => ⟨by simp [pushMap_of_notMem hinj hR h0], by simp [pushMap_of_notMem hinj hR h1]⟩,
    fun p _ => hcA _, fun s hs t ht => ?_⟩
  rcases pushMap_cases hinj hR (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    (hne s (Ioo_subset_Icc_self hs)) with ⟨-, h⟩ | ⟨z, hz, hza, h, -⟩
  · dsimp only
    rw [h]
    exact hσB s hs
  · dsimp only
    rw [h]
    exact hcB z hz hza

/-- **Paths into the centre.**  A path which ends at the centre is homotopic to one whose first
part is made of points of the path outside the open disc and of points of the rim and whose last
part is the radius in the direction of minus one. -/
theorem exists_push_into_centre (hχ : ContinuousOn χ (closedBall a R))
    (hinj : InjOn χ (closedBall a R)) (hR : 0 < R) (ho : IsOpen (χ '' ball a R))
    (hc : Continuous c) (hcA : ∀ x, c x ∈ A)
    (hcB : ∀ z ∈ closedBall a R, z ≠ a → c (χ z) ∉ B) {σ : ℝ → S}
    (hσ : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 ∉ χ '' ball a R) (h1 : σ 1 = χ a)
    (hne : ∀ s ∈ Ico (0 : ℝ) 1, σ s ≠ χ a) (hσB : ∀ s ∈ Ioo (0 : ℝ) 1, c (σ s) ∉ B) :
    ∃ σ' : ℝ → S, ContinuousOn σ' (Icc 0 1) ∧ σ' 0 = σ 0 ∧
      IsAvoidingHomotopic A B (c ∘ σ') (c ∘ σ) ∧ ∃ m ∈ Ioo (0 : ℝ) 1,
        (∀ s ∈ Icc 0 m, (σ' s ∈ σ '' Icc 0 1 ∧ σ' s ∉ χ '' closedBall a R) ∨
          σ' s ∈ χ '' sphere a R) ∧
        ∀ s ∈ Icc m 1, σ' s = χ (a - (R * (1 - s) / (1 - m) : ℝ)) := by
  classical
  -- the last part of the path is in the disc
  obtain ⟨s₂, ⟨hs₂0, hs₂1⟩, hball⟩ : ∃ s₂ ∈ Ioo (0 : ℝ) 1,
      ∀ s ∈ Icc s₂ 1, σ s ∈ χ '' ball a R := by
    have hev : σ ⁻¹' (χ '' ball a R) ∈ 𝓝[Icc 0 1] 1 :=
      hσ 1 (right_mem_Icc.2 zero_le_one) (ho.mem_nhds (h1 ▸ mem_image_of_mem χ (mem_ball_self hR)))
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨max (1 / 2) (1 - δ / 2), ⟨by positivity, max_lt (by norm_num) (by linarith)⟩,
      fun s hs => hδsub ⟨?_, ⟨?_, hs.2⟩⟩⟩
    · rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), hs.1, hs.2]
    · linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2), hs.1]
  set τ : ℝ → ℂ := fun s => invFunOn χ (closedBall a R) (σ s) - a with hτdef
  have hτ : ∀ s ∈ Icc s₂ 1, ‖τ s‖ < R ∧ χ (a + τ s) = σ s := fun s hs => by
    obtain ⟨z, hz, hzs⟩ := hball s hs
    have : invFunOn χ (closedBall a R) (σ s) = z :=
      hzs ▸ hinj.leftInvOn_invFunOn (ball_subset_closedBall hz)
    simp only [hτdef, this, add_sub_cancel, hzs, and_true]
    rwa [← dist_eq_norm]
  have hτc : ContinuousOn τ (Icc s₂ 1) :=
    ((Jordan.continuousOn_invFunOn (isCompact_closedBall a R) hχ hinj).comp
      (hσ.mono (Icc_subset_Icc_left hs₂0.le))
      fun s hs => image_mono ball_subset_closedBall (hball s hs)).sub continuousOn_const
  have hτne : ∀ s ∈ Ico s₂ 1, τ s ≠ 0 := fun s hs h => hne s ⟨hs₂0.le.trans hs.1, hs.2⟩ (by
    rw [← (hτ s (Ico_subset_Icc_self hs)).2, h, add_zero])
  set s₁ := (s₂ + 1) / 2 with hs₁
  have hs₁' : s₂ < s₁ ∧ s₁ < 1 := ⟨by linarith, by linarith⟩
  obtain ⟨L, hL, hLe⟩ := exists_log (convex_Ioo s₂ 1) isOpen_Ioo hs₁'
    (hτc.mono Ioo_subset_Icc_self) fun s hs => hτne s (Ioo_subset_Ico_self hs)
  set m := (s₁ + 1) / 2 with hm
  have hm' : s₁ < m ∧ m < 1 := ⟨by linarith, by linarith⟩
  -- the homotopy in the disc
  set Θ : ℝ → ℝ := fun s =>
    (L s₁).im + (π - (L s₁).im) * min 1 ((s - s₁) / (m - s₁)) with hΘ
  set rad : ℝ → ℝ := fun s => R * min 1 ((1 - s) / (1 - m)) with hrad
  set W : ℝ × ℝ → ℂ := fun p => if 1 ≤ p.1 then 0 else
    (((1 - p.2) * ‖τ p.1‖ + p.2 * rad p.1 : ℝ) : ℂ) *
      Complex.exp (((1 - p.2) * (L p.1).im + p.2 * Θ p.1 : ℝ) * Complex.I) with hW
  have hrad0 : ∀ s < (1 : ℝ), 0 < rad s := fun s hs =>
    mul_pos hR (lt_min one_pos (div_pos (by linarith) (by linarith)))
  have hradle : ∀ s, rad s ≤ R := fun s => mul_le_of_le_one_right hR.le (min_le_left _ _)
  have hWnorm : ∀ p ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1,
      ‖W p‖ = if 1 ≤ p.1 then 0 else (1 - p.2) * ‖τ p.1‖ + p.2 * rad p.1 := fun p hp => by
    simp only [hW]
    split_ifs with h
    · exact norm_zero
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      exact Real.norm_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hp.2.2) (norm_nonneg _))
        (mul_nonneg hp.2.1 (hrad0 _ (not_le.1 h)).le))
  have hWle : ∀ p ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1, ‖W p‖ ≤ R := fun p hp => by
    rw [hWnorm p hp]
    split_ifs
    · exact hR.le
    · nlinarith [(hτ p.1 ⟨hs₁'.1.le.trans hp.1.1, hp.1.2⟩).1, hradle p.1, hp.2.1, hp.2.2]
  have hWc : ContinuousOn W (Icc s₁ 1 ×ˢ Icc 0 1) := by
    rintro ⟨s, t⟩ hp
    rcases hp.1.2.lt_or_eq with hlt | rfl
    · have hev : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝[Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1] (s, t) :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds hlt)
      have hev' : Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p : ℝ × ℝ | p.1 < 1} ∈
          𝓝[Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1] (s, t) := inter_mem self_mem_nhdsWithin hev
      have hτ' : ContinuousOn (fun p : ℝ × ℝ => ‖τ p.1‖)
          (Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p | p.1 < 1}) :=
        (hτc.comp continuous_fst.continuousOn fun p hp =>
          ⟨hs₁'.1.le.trans hp.1.1.1, hp.1.1.2⟩).norm
      have hL' : ContinuousOn (fun p : ℝ × ℝ => (L p.1).im)
          (Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p | p.1 < 1}) :=
        Complex.continuous_im.comp_continuousOn
          (hL.comp continuous_fst.continuousOn fun p hp => ⟨hs₁'.1.trans_le hp.1.1.1, hp.2⟩)
      have hf : ContinuousOn (fun p : ℝ × ℝ =>
          (((1 - p.2) * ‖τ p.1‖ + p.2 * rad p.1 : ℝ) : ℂ) *
            Complex.exp (((1 - p.2) * (L p.1).im + p.2 * Θ p.1 : ℝ) * Complex.I))
          (Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 ∩ {p | p.1 < 1}) := ((Complex.continuous_ofReal.comp_continuousOn
        (((continuous_const.sub continuous_snd).continuousOn.mul hτ').add
          ((continuous_snd.mul (continuous_const.mul (continuous_const.min
            ((continuous_const.sub continuous_fst).div_const _)))).continuousOn))).mul
        (Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn
          (((continuous_const.sub continuous_snd).continuousOn.mul hL').add
            ((continuous_snd.mul (continuous_const.add (continuous_const.mul (continuous_const.min
              ((continuous_fst.sub continuous_const).div_const _))))).continuousOn))).mul
          continuousOn_const)))
      exact (((hf (s, t) ⟨hp, hlt⟩).mono_of_mem_nhdsWithin hev').congr_of_eventuallyEq
        (eventually_of_mem hev fun p hp => if_neg (not_le.2 hp)) (if_neg (not_le.2 hlt)))
    · show Tendsto W _ (𝓝 (W (1, t)))
      rw [show W (1, t) = 0 by simp [hW]]
      have hlim : Tendsto (fun p : ℝ × ℝ => max ‖τ p.1‖ (R * ((1 - p.1) / (1 - m))))
          (𝓝[Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1] (1, t)) (𝓝 0) := by
        have hτ1 : τ 1 = 0 := by
          simp [hτdef, h1, hinj.leftInvOn_invFunOn (mem_closedBall_self hR.le)]
        have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => max ‖τ p.1‖ (R * ((1 - p.1) / (1 - m))))
            (Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1) (1, t) :=
          ((ContinuousWithinAt.comp (x := ((1 : ℝ), t)) (f := Prod.fst)
            (hτc 1 ⟨hs₂1.le, le_rfl⟩) continuous_fst.continuousWithinAt
            fun p (hp : p ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1) =>
              ⟨hs₁'.1.le.trans hp.1.1, hp.1.2⟩).norm).max
            (by fun_prop : Continuous fun p : ℝ × ℝ =>
              R * ((1 - p.1) / (1 - m))).continuousWithinAt
        simpa [ContinuousWithinAt, hτ1] using h2
      refine squeeze_zero_norm' (eventually_of_mem self_mem_nhdsWithin fun p hp => ?_) hlim
      rw [hWnorm p hp]
      split_ifs
      · exact le_max_of_le_left (norm_nonneg _)
      · have : rad p.1 ≤ R * ((1 - p.1) / (1 - m)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le
        nlinarith [le_max_left ‖τ p.1‖ (R * ((1 - p.1) / (1 - m))),
          le_max_right ‖τ p.1‖ (R * ((1 - p.1) / (1 - m))), hp.2.1, hp.2.2]
  have hWne : ∀ p ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1, p.1 < 1 → W p ≠ 0 := fun p hp hlt h => by
    have hpos : 0 < (1 - p.2) * ‖τ p.1‖ + p.2 * rad p.1 := by
      have ht : 0 < ‖τ p.1‖ := norm_pos_iff.2 (hτne _ ⟨hs₁'.1.le.trans hp.1.1, hlt⟩)
      rcases hp.2.2.lt_or_eq with ht1 | ht1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht1) ht)
          (mul_nonneg hp.2.1 (hrad0 _ hlt).le)
      · rw [ht1, sub_self, zero_mul, zero_add, one_mul]
        exact hrad0 _ hlt
    have := hWnorm p hp
    rw [h, norm_zero, if_neg (not_le.2 hlt)] at this
    exact hpos.ne this
  have hW0 : ∀ s ∈ Icc s₁ 1, χ (a + W (s, 0)) = σ s := fun s hs => by
    rcases hs.2.lt_or_eq with hlt | rfl
    · have hI : s ∈ Ioo s₂ 1 := ⟨hs₁'.1.trans_le hs.1, hlt⟩
      have hexp : W (s, 0) = τ s := by
        have h3 := Complex.exp_eq_exp_re_mul_sin_add_cos (L s)
        simp only [hW, if_neg (not_le.2 hlt), sub_zero, zero_mul, add_zero, one_mul]
        rw [← hLe s hI, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add,
          Complex.re_add_im]
      rw [hexp]
      exact (hτ s (Ioo_subset_Icc_self hI)).2
    · simp [hW, h1]
  have hjoin : ∀ t ∈ Icc (0 : ℝ) 1, pushMap χ a R t (σ s₁) = χ (a + W (s₁, t)) := fun t _ => by
    have hI : s₁ ∈ Ioo s₂ 1 := hs₁'
    have hv := hτ s₁ (Ioo_subset_Icc_self hI)
    rw [← hv.2, pushMap_apply hinj hv.1.le]
    congr 2
    have hr : rad s₁ = R := by
      rw [hrad]
      simp only
      rw [min_eq_left, mul_one]
      rw [le_div_iff₀ (by linarith [hm'.2])]
      linarith [hm'.1]
    simp only [hW, if_neg (not_le.2 hI.2), hr, hΘ, sub_self, zero_div,
      min_eq_right zero_le_one, mul_zero, add_zero]
    rw [show (1 - t) * (L s₁).im + t * (L s₁).im = (L s₁).im by ring, Complex.real_smul,
      Complex.ofReal_div, div_mul_eq_mul_div, mul_div_assoc]
    congr 1
    rw [← hLe s₁ hI, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub,
      show (L s₁) - ((L s₁).re : ℂ) = ((L s₁).im : ℂ) * Complex.I by
        linear_combination (Complex.re_add_im (L s₁)).symm]
  -- the glued homotopy
  set H : ℝ × ℝ → S := fun p =>
    if p.1 ≤ s₁ then pushMap χ a R p.2 (σ p.1) else χ (a + W p) with hH
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro ⟨s, t⟩ ⟨⟨-, ht⟩, hf⟩
      obtain rfl : s = s₁ := frontier_le_subset_eq continuous_fst continuous_const hf
      exact hjoin t ht
    · refine (continuousOn_pushMap hχ hinj hR ho).comp (continuous_snd.continuousOn.prodMk
        (hσ.comp continuous_fst.continuousOn fun p hp => hp.1.1)) fun p hp => ⟨hp.1.2, hne _ ?_⟩
      exact ⟨hp.1.1.1, lt_of_le_of_lt (closure_minimal (fun q hq => hq)
        (isClosed_le continuous_fst continuous_const) hp.2) hs₁'.2⟩
    · have hsub : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ closure {p | ¬p.1 ≤ s₁},
          p ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
        ⟨⟨closure_minimal (fun q hq => (not_le.1 hq).le)
          (isClosed_le continuous_const continuous_fst) hp.2, hp.1.1.2⟩, hp.1.2⟩
      exact hχ.comp (continuousOn_const.add (hWc.mono hsub)) fun p hp => by
        simpa [dist_eq_norm] using hWle p (hsub p hp)
  have hH0 : H ∘ (fun s => (s, (0 : ℝ))) = fun s => if s ≤ s₁ then σ s else χ (a + W (s, 0)) := by
    funext s
    simp [hH, pushMap_zero hinj]
  have hHoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c (H (s, t)) ∉ B := by
    intro s hs t ht
    by_cases hle : s ≤ s₁
    · rw [show H (s, t) = _ from if_pos hle]
      rcases pushMap_cases hinj hR ht (hne s ⟨hs.1.le, hs.2⟩) with ⟨-, h⟩ | ⟨z, hz, hza, h, -⟩
      · rw [h]; exact hσB s hs
      · rw [h]; exact hcB z hz hza
    · have hmem : ((s, t) : ℝ × ℝ) ∈ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 :=
        ⟨⟨(not_le.1 hle).le, hs.2.le⟩, ht⟩
      rw [show H (s, t) = _ from if_neg hle]
      exact hcB _ (by simpa [dist_eq_norm] using hWle _ hmem) fun h =>
        hWne _ hmem hs.2 (add_eq_left.1 h)
  have hend0 : ∀ t, H (0, t) = σ 0 := fun t => by
    simp [hH, (hs₂0.trans hs₁'.1).le, pushMap_of_notMem hinj hR h0]
  have hend1 : ∀ t, H (1, t) = σ 1 := fun t => by simp [hH, not_le.2 hs₁'.2, hW, h1]
  refine ⟨fun s => H (s, 1), hHc.comp (continuous_id.prodMk continuous_const).continuousOn
    fun s hs => ⟨hs, right_mem_Icc.2 zero_le_one⟩, hend0 1,
    ⟨fun p => c (H (p.1, 1 - p.2)), hc.comp_continuousOn (hHc.comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩),
      fun s hs => ⟨by simp, ?_⟩, fun t _ => by simp [hend0, hend1],
      fun p _ => hcA _, fun s hs t ht => hHoff s hs _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩,
    m, ⟨by linarith [hs₁'.1, hm'.1], hm'.2⟩, fun s hs => ?_, fun s hs => ?_⟩
  · have := congrFun hH0 s
    simp only [comp_apply] at this
    simp only [comp_apply, sub_self, this]
    split_ifs with h
    · rfl
    · rw [hW0 s ⟨(not_le.1 h).le, hs.2⟩]
  · dsimp only
    by_cases hle : s ≤ s₁
    · rw [show H (s, 1) = _ from if_pos hle]
      rcases pushMap_cases hinj hR (right_mem_Icc.2 zero_le_one)
        (hne s ⟨hs.1, hle.trans_lt hs₁'.2⟩) with ⟨hout, h⟩ | ⟨z, -, -, h, hsph⟩
      · rw [h]
        exact Or.inl ⟨mem_image_of_mem σ ⟨hs.1, hs.2.trans hm'.2.le⟩, hout⟩
      · rw [h]
        exact Or.inr (mem_image_of_mem χ (hsph rfl))
    · rw [show H (s, 1) = _ from if_neg hle]
      have hlt : s < 1 := hs.2.trans_lt hm'.2
      have hr : rad s = R := by
        simp only [hrad]
        rw [min_eq_left, mul_one]
        rw [le_div_iff₀ (by linarith [hm'.2])]
        linarith [hs.2]
      refine Or.inr ⟨a + W (s, 1), ?_, rfl⟩
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left,
        hWnorm (s, 1) ⟨⟨(not_le.1 hle).le, hlt.le⟩, right_mem_Icc.2 zero_le_one⟩,
        if_neg (not_le.2 hlt)]
      simp [hr]
  · have hle : ¬s ≤ s₁ := not_le.2 (hm'.1.trans_le hs.1)
    dsimp only
    rw [show H (s, 1) = _ from if_neg hle, sub_eq_add_neg a]
    congr 2
    rcases hs.2.lt_or_eq with hlt | rfl
    · have h1' : 1 ≤ (s - s₁) / (m - s₁) := by
        rw [le_div_iff₀ (by linarith [hm'.1])]
        linarith [hs.1]
      have h2' : (1 - s) / (1 - m) ≤ 1 := by
        rw [div_le_one (by linarith [hm'.2])]
        linarith [hs.1]
      simp only [hW, if_neg (not_le.2 hlt), hrad, hΘ, min_eq_left h1', min_eq_right h2', mul_one,
        sub_self, zero_mul, zero_add, one_mul, add_sub_cancel, Complex.exp_pi_mul_I]
      push_cast
      ring
    · simp [hW]

end FloerAnalysis.BP

end
