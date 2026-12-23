/-
A disc does not raise the action.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.LogNorm
import Canon.Lemmas.ContactCurves.ConormalDGA.MaximumPrinciple

/-!
# Action of punctured discs

The level of a disc in the symplectisation is subharmonic with vanishing normal derivative on the
boundary, and grows at each end as the length of its chord times `log |z - x| / π`; so the length
of the positive chord is at least the sum of the lengths of the negative ones.

* `ContactCurves.ConormalDGA.sum_length_le`: the action inequality.
* `ContactCurves.ConormalDGA.arity_mul_le`: the number of negative punctures is bounded.
-/

open Set Filter
open scoped RealInnerProductSpace Topology
open Complex (I)

noncomputable section

namespace ContactCurves.ConormalDGA

open KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)

/-- The level with a harmonic term for the punctures and a strictly subharmonic one added. -/
def barrier (k : Fin D.arity → ℝ) (ε : ℝ) (z : ℂ) : ℝ :=
  level D z + ε * Real.log (1 + z.re ^ 2 + z.im ^ 2) -
    ∑ i, k i / 2 * Real.log ((z.re - D.puncture i) ^ 2 + z.im ^ 2)

/-- The squared distance to a puncture is positive. -/
theorem dist_puncture_pos {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (i : Fin D.arity) :
    0 < (z.re - D.puncture i) ^ 2 + z.im ^ 2 := by
  rcases eq_or_ne z.im 0 with e | e
  · have : z.re - D.puncture i ≠ 0 := fun h =>
      hz.2 i (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using e))
    positivity
  · positivity

/-- The barrier is continuous on the domain. -/
theorem continuousOn_barrier (k : Fin D.arity → ℝ) (ε : ℝ) :
    ContinuousOn (barrier D k ε) (puncturedHalf D.puncture) := by
  refine ((ContinuousOn.log (D.contDiffOn.continuousOn.snd.norm)
    fun z hz => norm_ne_zero_iff.2 (D.fibre_ne_zero z hz)).add (continuousOn_const.mul
      (ContinuousOn.log (by fun_prop) fun z _ => by positivity))).sub
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (ContinuousOn.log (by fun_prop) fun z hz => (dist_puncture_pos D hz i).ne'))

/-- The barrier has no maximum: its Laplacian is positive and its normal derivative on the
boundary vanishes. -/
theorem not_isMaxOn_barrier (k : Fin D.arity → ℝ) {ε : ℝ} (hε : 0 < ε) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) :
    ¬ IsMaxOn (barrier D k ε) (puncturedHalf D.puncture) z := by
  intro hmax
  obtain ⟨a, b⟩ := z
  set X : ℝ → ℂ := fun t => ⟨t, b⟩
  set Y : ℝ → ℂ := fun t => ⟨a, t⟩
  have hb : 0 ≤ b := hz.1
  have hX : ∀ t, HasDerivAt X 1 t := fun t => by
    have e : X = fun t : ℝ => (t : ℂ) + (⟨0, b⟩ : ℂ) := funext fun t => by
      apply Complex.ext <;> simp [X]
    rw [e]
    simpa using ((hasDerivAt_id t).ofReal_comp).add_const (⟨0, b⟩ : ℂ)
  have hY : ∀ t, HasDerivAt Y I t := fun t => by
    have e : Y = fun t : ℝ => (t : ℂ) * I + (⟨a, 0⟩ : ℂ) := funext fun t => by
      apply Complex.ext <;> simp [Y]
    rw [e]
    simpa using (((hasDerivAt_id t).ofReal_comp).mul_const I).add_const (⟨a, 0⟩ : ℂ)
  have mX : ∀ S : Set ℝ, MapsTo X S upperHalf := fun S t _ => hb
  have mY : MapsTo Y (Ici b) upperHalf := fun t (ht : b ≤ t) => hb.trans ht
  have nX : ∀ᶠ t in 𝓝 a, X t ∈ puncturedHalf D.puncture :=
    (tendsto_nhdsWithin_iff.2 ⟨(hX a).continuousAt, Eventually.of_forall fun t => hb⟩).eventually
      (puncturedHalf_mem_nhdsWithin D hz)
  have nY : ∀ᶠ t in 𝓝[≥] b, Y t ∈ puncturedHalf D.puncture :=
    (tendsto_nhdsWithin_iff.2 ⟨(hY b).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => mY ht⟩).eventually
      (puncturedHalf_mem_nhdsWithin D hz)
  have p1 : ∀ c t : ℝ, 0 ≤ c → 1 + c + (t - 0) ^ 2 ≠ 0 := fun c t hc => by positivity
  have dX : ∀ t, X t ∈ puncturedHalf D.puncture → ∀ i, b ^ 2 + (t - D.puncture i) ^ 2 ≠ 0 :=
    fun t ht i => by rw [add_comm]; exact (dist_puncture_pos D ht i).ne'
  have dY : ∀ t, Y t ∈ puncturedHalf D.puncture → ∀ i,
      (a - D.puncture i) ^ 2 + (t - 0) ^ 2 ≠ 0 :=
    fun t ht i => by rw [sub_zero]; exact (dist_puncture_pos D ht i).ne'
  -- the two first derivatives
  set A : ℝ → ℝ := fun t => horizontal D I (X t) + 2 * ε * ((t - 0) / (1 + b ^ 2 + (t - 0) ^ 2)) -
    ∑ i, k i * ((t - D.puncture i) / (b ^ 2 + (t - D.puncture i) ^ 2))
  set B : ℝ → ℝ := fun t => -horizontal D 1 (Y t) +
    2 * ε * ((t - 0) / (1 + a ^ 2 + (t - 0) ^ 2)) -
    ∑ i, k i * ((t - 0) / ((a - D.puncture i) ^ 2 + (t - 0) ^ 2))
  have gX : ∀ t, X t ∈ puncturedHalf D.puncture → ∀ S : Set ℝ,
      HasDerivWithinAt (fun r => barrier D k ε (X r)) (A t) S t := fun t ht S => by
    have h := ((hasDerivWithinAt_level D ((hX t).hasDerivWithinAt) (mX S) ht).add
      ((hasDerivAt_log_shifted 0 (1 + b ^ 2) (p1 _ t (sq_nonneg b))).hasDerivWithinAt.const_mul
        ε)).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (hasDerivAt_log_shifted (D.puncture i) (b ^ 2) (dX t ht i)).hasDerivWithinAt.const_mul
          (k i / 2))
    refine (h.congr_deriv ?_).congr (fun r _ => ?_) ?_
    · rw [radial_one D ht]
      simp only [A]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    all_goals simp [barrier, X, add_comm, add_left_comm]
  have gY : ∀ t ∈ Ici b, Y t ∈ puncturedHalf D.puncture →
      HasDerivWithinAt (fun r => barrier D k ε (Y r)) (B t) (Ici b) t := fun t _ ht => by
    have h := ((hasDerivWithinAt_level D ((hY t).hasDerivWithinAt) mY ht).add
      ((hasDerivAt_log_shifted 0 (1 + a ^ 2) (p1 _ t (sq_nonneg a))).hasDerivWithinAt.const_mul
        ε)).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        (hasDerivAt_log_shifted 0 ((a - D.puncture i) ^ 2) (dY t ht i)).hasDerivWithinAt.const_mul
          (k i / 2))
    refine (h.congr_deriv ?_).congr (fun r _ => ?_) ?_
    · rw [radial_I D ht]
      simp only [B]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    all_goals simp [barrier, Y, sub_zero]
  have hA' := ((hasDerivWithinAt_horizontal D I (hX a).hasDerivWithinAt (mX (Ici a)) hz).add
    ((hasDerivAt_logDeriv_shifted 0 (1 + b ^ 2) (p1 _ a (sq_nonneg b))).hasDerivWithinAt.const_mul
      (2 * ε))).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_logDeriv_shifted (D.puncture i) (b ^ 2) (dX a hz i)).hasDerivWithinAt.const_mul
        (k i))
  have hB' := (((hasDerivWithinAt_horizontal D 1 (hY b).hasDerivWithinAt mY hz).neg).add
    ((hasDerivAt_logDeriv_shifted 0 (1 + a ^ 2) (p1 _ b (sq_nonneg a))).hasDerivWithinAt.const_mul
      (2 * ε))).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hasDerivAt_logDeriv_shifted 0 ((a - D.puncture i) ^ 2) (dY b hz i)).hasDerivWithinAt.const_mul
        (k i))
  have hmaxX : IsLocalMax (fun r => barrier D k ε (X r)) a := nX.mono fun t ht => hmax ht
  have hmaxY : ∀ᶠ t in 𝓝[≥] b, barrier D k ε (Y t) ≤ barrier D k ε (Y b) :=
    nY.mono fun t ht => hmax ht
  have hA0 : A a = 0 :=
    hmaxX.hasDerivAt_eq_zero (hasDerivWithinAt_univ.1 (gX a hz Set.univ))
  have hB0 : B b = 0 := by
    rcases hb.eq_or_lt with rfl | hb'
    · have e : Y 0 = ((a : ℝ) : ℂ) := Complex.ext (by simp [Y]) (by simp [Y])
      simp [B, e, horizontal_one_eq_zero D (r := a) (e ▸ hz)]
    · have mY' : MapsTo Y (Ici (0 : ℝ)) upperHalf := fun t ht => ht
      have h := ((hasDerivWithinAt_level D ((hY b).hasDerivWithinAt) mY' hz).add
        ((hasDerivAt_log_shifted 0 (1 + a ^ 2) (p1 _ b (sq_nonneg a))).hasDerivWithinAt.const_mul
          ε)).sub (HasDerivWithinAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
          (hasDerivAt_log_shifted 0 ((a - D.puncture i) ^ 2) (dY b hz i)).hasDerivWithinAt.const_mul
            (k i / 2))
      have hmax' : IsLocalMax (fun r => barrier D k ε (Y r)) b :=
        ((tendsto_nhdsWithin_iff.2 ⟨(hY b).continuousAt.tendsto,
          (lt_mem_nhds hb').mono fun t ht => ht.le⟩).eventually
          (puncturedHalf_mem_nhdsWithin D hz)).mono fun t ht => hmax ht
      have h' : HasDerivAt (fun r => barrier D k ε (Y r)) (B b) b := by
        refine (((h.congr_deriv ?_).congr (fun r _ => ?_) ?_).hasDerivAt (Ici_mem_nhds hb'))
        · rw [radial_I D hz]
          simp only [B]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun i _ => by ring
        all_goals simp [barrier, Y, sub_zero]
      exact hmax'.hasDerivAt_eq_zero h'
  have ha := second_deriv_nonpos
    ((nX.filter_mono nhdsWithin_le_nhds).mono fun t ht => gX t ht (Ici a)) hA0 hA'
    (hmaxX.filter_mono nhdsWithin_le_nhds)
  have hb' := second_deriv_nonpos
    ((nY.and self_mem_nhdsWithin).mono fun t ht => gY t ht.2 ht.1) hB0 hB' hmaxY
  have hΔ := laplacian_nonneg D hz
  have hε' : 0 < 2 * ε * ((1 + b ^ 2 - (a - 0) ^ 2) / (1 + b ^ 2 + (a - 0) ^ 2) ^ 2) +
      2 * ε * ((1 + a ^ 2 - (b - 0) ^ 2) / (1 + a ^ 2 + (b - 0) ^ 2) ^ 2) := by
    rw [sub_zero, sub_zero, show 1 + a ^ 2 + b ^ 2 = 1 + b ^ 2 + a ^ 2 by ring, ← mul_add,
      ← add_div, show 1 + b ^ 2 - a ^ 2 + (1 + a ^ 2 - b ^ 2) = 2 by ring]
    positivity
  have hsum : ∑ i, k i * ((b ^ 2 - (a - D.puncture i) ^ 2) /
        (b ^ 2 + (a - D.puncture i) ^ 2) ^ 2) +
      ∑ i, k i * (((a - D.puncture i) ^ 2 - (b - 0) ^ 2) /
        ((a - D.puncture i) ^ 2 + (b - 0) ^ 2) ^ 2) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sub_zero, add_comm ((a - D.puncture i) ^ 2), ← mul_add, ← add_div]
    simp
  simp only [X, Y] at ha hb' hΔ
  linarith

/-- Near a puncture the barrier tends to minus infinity when the weight of that puncture is less
than the length of its chord. -/
theorem eventually_barrier_lt {k : Fin D.arity → ℝ} (ε : ℝ) (i : Fin D.arity)
    (hk : k i < (D.negative i).length / Real.pi) (M : ℝ) :
    ∀ᶠ z in 𝓝 (D.puncture i : ℂ), z ∈ puncturedHalf D.puncture → barrier D k ε z < M := by
  classical
  obtain ⟨M₀, R, hR⟩ := exists_level_le D (D.asymptotic_negative i)
  set l := (D.negative i).length / Real.pi
  set x := (D.puncture i : ℂ)
  set rest : ℂ → ℝ := fun z => ε * Real.log (1 + z.re ^ 2 + z.im ^ 2) -
    ∑ j ∈ Finset.univ.erase i, k j / 2 * Real.log ((z.re - D.puncture j) ^ 2 + z.im ^ 2)
  have hc : ContinuousAt rest x := by
    refine (continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))).sub
      (tendsto_finsetSum _ fun j hj => (continuousAt_const.mul
        (ContinuousAt.log (by fun_prop) ?_)))
    have : D.puncture i - D.puncture j ≠ 0 :=
      sub_ne_zero.2 fun e => (Finset.ne_of_mem_erase hj) (D.puncture_strictMono.injective e).symm
    simp only [x, Complex.ofReal_re, Complex.ofReal_im]
    positivity
  have hlog : Tendsto (fun z => Real.log ‖z - x‖) (𝓝[≠] x) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE x)
  have hrest : ∀ᶠ z in 𝓝[≠] x, rest z < rest x + 1 :=
    (hc.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
  have hsmall : ∀ᶠ z in 𝓝[≠] x, z ∈ puncturedHalf D.puncture → barrier D k ε z < M := by
    filter_upwards [hlog.eventually (eventually_le_atBot (-R)),
      hlog.eventually (eventually_lt_atBot ((M - M₀ - rest x - 1) / (l - k i))), hrest,
      self_mem_nhdsWithin] with z h1 h2 h3 hne hz
    have hbound := hR z hz hne (by linarith)
    rw [lt_div_iff₀ (by linarith)] at h2
    have e : Real.log ((z.re - D.puncture i) ^ 2 + z.im ^ 2) = 2 * Real.log ‖z - x‖ := by
      rw [← Real.log_rpow (norm_pos_iff.2 (sub_ne_zero.2 hne)), Real.rpow_two, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [x, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring_nf
    rw [barrier, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), e]
    simp only [rest] at h3 h2
    nlinarith
  rw [eventually_nhdsWithin_iff] at hsmall
  filter_upwards [hsmall] with z hz hzmem
  exact hz (hzmem.2 i) hzmem

/-- Far out the barrier tends to minus infinity when the weights outweigh the positive chord. -/
theorem eventually_barrier_lt_cocompact {k : Fin D.arity → ℝ} (hk0 : ∀ i, 0 ≤ k i) {ε : ℝ}
    (hε : 0 < ε) (hk : D.positive.length / Real.pi + 2 * ε < ∑ i, k i) (M : ℝ) :
    ∀ᶠ z in cocompact ℂ, z ∈ puncturedHalf D.puncture → barrier D k ε z < M := by
  obtain ⟨M₀, R, hR⟩ := exists_level_le D D.asymptotic_positive
  set L := D.positive.length / Real.pi
  set C := M₀ + ε * Real.log 2 + (∑ i, k i) * Real.log 2
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop R),
    (Real.tendsto_log_atTop.comp hn).eventually
      (eventually_gt_atTop ((C - M) / (∑ i, k i - L - 2 * ε))),
    hn.eventually (eventually_all.2 fun i => eventually_ge_atTop (2 * |D.puncture i|))]
    with z h1 h2 h3 h4 hz
  simp only [Function.comp_apply] at h2 h3
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hlev := hR z hz (by simpa using hz0) (by simpa using h2)
  simp only [Complex.ofReal_zero, sub_zero] at hlev
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have he : Real.log (1 + z.re ^ 2 + z.im ^ 2) ≤ Real.log 2 + 2 * Real.log ‖z‖ := by
    rw [add_assoc, hsq]
    calc Real.log (1 + ‖z‖ ^ 2) ≤ Real.log (2 * ‖z‖ ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by
          rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
          norm_num
  have hi : ∀ i, k i * (Real.log ‖z‖ - Real.log 2) ≤
      k i / 2 * Real.log ((z.re - D.puncture i) ^ 2 + z.im ^ 2) := fun i => by
    have hd : ‖z‖ / 2 ≤ ‖z - D.puncture i‖ := by
      have := norm_sub_norm_le z (D.puncture i : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith [h4 i]
    have e : (z.re - D.puncture i) ^ 2 + z.im ^ 2 = ‖z - D.puncture i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    rw [e, Real.log_pow, Nat.cast_ofNat]
    have := Real.log_le_log (by positivity) hd
    rw [Real.log_div (by linarith) two_ne_zero] at this
    nlinarith [hk0 i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
  rw [← Finset.sum_mul] at hsum
  rw [div_lt_iff₀ (by linarith)] at h3
  rw [barrier]
  simp only [C] at h3
  nlinarith

/-- A disc does not raise the action: the lengths of the negative chords sum to at most the length
of the positive one, for every cylindrical structure. -/
theorem sum_length_le : ∑ i, (D.negative i).length ≤ D.positive.length := by
  by_contra h
  push Not at h
  have hπ := Real.pi_pos
  set S := ∑ i, (D.negative i).length with hS
  set L := D.positive.length
  have hL : 0 < L := D.positive.length_pos
  set θ := (L / S + 1) / 2 with hθ'
  have hθ : 0 < θ ∧ θ < 1 ∧ L < θ * S := by
    have hS0 : 0 < S := hL.trans h
    have h1 : L / S < 1 := (div_lt_one hS0).2 h
    refine ⟨by positivity, by linarith, ?_⟩
    rw [hθ', div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hS0.ne']
    linarith
  set k : Fin D.arity → ℝ := fun i => θ * ((D.negative i).length / Real.pi)
  have hksum : ∑ i, k i = θ * S / Real.pi := by
    simp only [k, hS, Finset.mul_sum, Finset.sum_div, mul_div_assoc]
  set ε := (θ * S - L) / (4 * Real.pi)
  have hε : 0 < ε := div_pos (by linarith [hθ.2.2]) (by positivity)
  have hk : L / Real.pi + 2 * ε < ∑ i, k i := by
    rw [hksum, ← sub_pos]
    have e : θ * S / Real.pi - (L / Real.pi + 2 * ε) = 2 * ε := by
      simp only [ε]
      field_simp
      ring
    linarith
  set M := barrier D k ε I
  have hI : I ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i e => by simpa using congrArg Complex.im e⟩
  obtain ⟨Q, hQc, hQ⟩ := Filter.hasBasis_cocompact.eventually_iff.1
    (eventually_barrier_lt_cocompact D (fun i => mul_nonneg hθ.1.le
      (div_nonneg (D.negative i).length_pos.le hπ.le)) hε hk M)
  choose U hU using fun i => eventually_nhds_iff.1 (eventually_barrier_lt D (k := k) ε i
    (mul_lt_of_lt_one_left (div_pos (D.negative i).length_pos hπ) hθ.2.1) M)
  have hsub : upperHalf ∩ Q ∩ (⋃ i, U i)ᶜ ⊆ puncturedHalf D.puncture :=
    fun z hz => ⟨hz.1.1, fun i e => hz.2 (mem_iUnion.2 ⟨i, e ▸ (hU i).2.2⟩)⟩
  have hcpt : IsCompact (upperHalf ∩ Q ∩ (⋃ i, U i)ᶜ) :=
    (hQc.inter_left (isClosed_le continuous_const Complex.continuous_im)).inter_right
      (isOpen_iUnion fun i => (hU i).2.1).isClosed_compl
  have hmem : ∀ z ∈ puncturedHalf D.puncture, M ≤ barrier D k ε z →
      z ∈ upperHalf ∩ Q ∩ (⋃ i, U i)ᶜ := fun z hz hM => by
    refine ⟨⟨hz.1, by_contra fun hq => absurd (hQ hq hz) hM.not_gt⟩, fun hu => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact absurd ((hU i).1 z hi hz) hM.not_gt
  obtain ⟨z, hz, hmax⟩ := hcpt.exists_isMaxOn ⟨I, hmem I hI le_rfl⟩
    ((continuousOn_barrier D k ε).mono hsub)
  refine not_isMaxOn_barrier D k hε (hsub hz) fun w hw => ?_
  rcases le_or_gt M (barrier D k ε w) with hM | hM
  · exact hmax (hmem w hw hM)
  · exact hM.le.trans (hmax (hmem I hI le_rfl))

/-- The number of negative punctures times a lower bound on the lengths of their chords is at most
the length of the positive chord. -/
theorem arity_mul_le {m : ℝ} (h : ∀ i, m ≤ (D.negative i).length) :
    D.arity * m ≤ D.positive.length := by
  refine le_trans ?_ (sum_length_le D)
  simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => (D.negative i).length) m fun i _ => h i

end ContactCurves.ConormalDGA

end
