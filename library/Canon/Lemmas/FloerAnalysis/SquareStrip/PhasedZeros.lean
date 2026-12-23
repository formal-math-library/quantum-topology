/-
Frames for the normal zero whose turns have a given phase.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.CollarEnds
import Canon.Lemmas.FloerAnalysis.SquareStrip.ZeroFrames

/-!
# The phase of a zero

Late on the strip the normal zero is a full turn. We choose frames in which it is one near the
edges, and in which the full turn has the phase that belongs to the frames of collars. These frames
depend on a parameter.

## Main result

* `FloerAnalysis.Orientation.exists_phasedZero`: the frames.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} [NeZero d]

private theorem contDiff_phase : ContDiff ℝ ∞ middleStep := by
  first
  | exact contDiff_middleStep
  | exact ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).mul contDiff_id).add ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul (contDiff_const.sub contDiff_id))
  | (unfold middleStep; fun_prop)

private theorem phase_of_le {s : ℝ} (hs : s ≤ 1 / 8) : middleStep s = 0 := by
  first
  | exact middleStep_of_le (by linarith)
  | rw [middleStep, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_mul, add_zero]
  | rw [middleStep, Real.smoothTransition.zero_of_nonpos (by linarith)]

private theorem phase_of_ge {s : ℝ} (hs : 7 / 8 ≤ s) : middleStep s = 1 := by
  first
  | exact middleStep_of_ge (by linarith)
  | rw [middleStep, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul, add_sub_cancel]
  | rw [middleStep, Real.smoothTransition.one_of_one_le (by linarith)]

private theorem contDiff_turn (n : ℤ) : ContDiff ℝ ∞ fun s : ℝ => zeroRotation d n s := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun k => ?_
  simp only [TR.endRotation_apply]
  have h : ContDiff ℝ ∞ fun s : ℝ => (s : ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

/-- The turn after the sum of two times. -/
private theorem zeroTurn_add (n : ℤ) (s t : ℝ) :
    zeroRotation d n (s + t) = zeroRotation d n s * zeroRotation d n t := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  change zeroRotation d n (s + t) v k = zeroRotation d n s (zeroRotation d n t v) k
  simp only [TR.endRotation_apply]
  push_cast
  rw [mul_add, Complex.exp_add, mul_assoc]

/-- The turn in the other direction. -/
private theorem endRotation_eq_zeroTurn_neg (t : ℝ) :
    (TR.endRotation (shiftEnd 1 0) t : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      zeroRotation d 1 (-t) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  have h : shiftEnd (-1) 0 k = -shiftEnd 1 0 k := by
    by_cases hk : k = 0 <;> simp [shiftEnd, hk, Pi.single_apply, Function.update_apply]
  simp only [TR.endRotation_apply, h]
  push_cast
  ring_nf

private theorem isUnit_zeroTurn (n : ℤ) (s : ℝ) : IsUnit (zeroRotation d n s) :=
  isUnit_iff_exists.2 ⟨zeroRotation d n (-s),
    by rw [← zeroTurn_add, add_neg_cancel]; exact TR.endRotation_zero _,
    by rw [← zeroTurn_add, neg_add_cancel]; exact TR.endRotation_zero _⟩

/-- Paths with another parameter. -/
private theorem IsFramePath.reparam {k : ℕ} {W : ℝ → ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)}
    {l m : ℝ → ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (h : IsFramePath W l m) {c : ℝ → ℝ}
    (hc : Continuous c) (hm : MapsTo c (Icc 0 1) (Icc 0 1)) :
    IsFramePath (fun z => W (c z)) (fun z => l (c z)) fun z => m (c z) where
  isSupContinuousC1 := h.isSupContinuousC1.comp hc.continuousOn hm
  contDiffOn _ hz := h.contDiffOn _ (hm hz)
  isUnit _ hz := h.isUnit _ (hm hz)
  commute _ hz := h.commute _ (hm hz)
  mem_realVectors _ hz := h.mem_realVectors _ (hm hz)
  left _ hz := h.left _ (hm hz)
  right _ hz := h.right _ (hm hz)
  isUnit_end _ hz := h.isUnit_end _ (hm hz)

private theorem strip_eq_prod_univ : (strip : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ univ := by
  ext p
  simp [strip]

/-- Where a map does not depend on the time, its derivative does not either. -/
private theorem fderiv_eq_of_rest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × ℝ × ℝ → E} {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ z s, ∀ t ∈ U, ∀ t' ∈ U, H (z, s, t) = H (z, s, t')) {z s t t' : ℝ} (ht : t ∈ U)
    (ht' : t' ∈ U) : fderiv ℝ H (z, s, t) = fderiv ℝ H (z, s, t') := by
  have h1 : H =ᶠ[𝓝 (z, s, t)] fun q => H (q + (0, 0, t' - t)) := by
    have c2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
    have c3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 + (t' - t) := by fun_prop
    have h2 : (fun q : ℝ × ℝ × ℝ => q.2.2) ⁻¹' U ∈ 𝓝 (z, s, t) := (hU.preimage c2).mem_nhds ht
    have h3 : (fun q : ℝ × ℝ × ℝ => q.2.2 + (t' - t)) ⁻¹' U ∈ 𝓝 (z, s, t) :=
      (hU.preimage c3).mem_nhds (by
        change t + (t' - t) ∈ U
        rwa [add_sub_cancel])
    filter_upwards [h2, h3] with q hq hq'
    obtain ⟨x, y, r⟩ := q
    have e : ((x, y, r) : ℝ × ℝ × ℝ) + (0, 0, t' - t) = (x, y, r + (t' - t)) := by simp
    rw [e]
    exact h x y r hq (r + (t' - t)) hq'
  have e : ((z, s, t) : ℝ × ℝ × ℝ) + (0, 0, t' - t) = (z, s, t') := by simp
  rw [h1.fderiv_eq, fderiv_comp_add_right, e]

/-- Fields that rest early and late depend on the parameter uniformly. -/
private theorem isSupContinuous_of_rest {k : ℕ}
    {F : ℝ × ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (hF : Continuous F)
    {G : ℝ → ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (hG : ∀ z, ∀ p ∈ strip, G z p = F (z, p))
    {a b : ℝ} (hab : a ≤ b) (ha : ∀ z s t, t ≤ a → F (z, s, t) = F (z, s, a))
    (hb : ∀ z s t, b ≤ t → F (z, s, t) = F (z, s, b)) : IsSupContinuous G (Icc 0 1) := by
  have hc : ∀ t, ∃ t' ∈ Icc a b, ∀ z s, F (z, s, t) = F (z, s, t') := fun t => by
    rcases le_total t a with h1 | h1
    · exact ⟨a, left_mem_Icc.2 hab, fun z s => ha z s t h1⟩
    · rcases le_total b t with h2 | h2
      · exact ⟨b, right_mem_Icc.2 hab, fun z s => hb z s t h2⟩
      · exact ⟨t, ⟨h1, h2⟩, fun _ _ => rfl⟩
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc a b) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      dist z w < δ → ∀ p ∈ strip, ‖G z p - G w p‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
    refine ⟨δ, hδ, fun z hz w hw hzw p hp => ?_⟩
    rw [hG z p hp, hG w p hp]
    rw [strip_eq_prod_univ] at hp
    obtain ⟨s, t⟩ := p
    obtain ⟨t', ht', he⟩ := hc t
    rw [he z, he w, ← dist_eq_norm]
    refine h _ ⟨hz, hp.1, ht'⟩ _ ⟨hw, hp.1, ht'⟩ ?_
    rw [Prod.dist_eq]
    exact max_lt hzw (by simpa using hδ)
  have h' : ∀ w ∈ Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1] w,
      ∀ p ∈ strip, ‖G z p - G w p‖ < ε := fun w hw ε hε => by
    obtain ⟨δ, hδ, h⟩ := h ε hε
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds w hδ)] with z hz hzw p hp
    exact h z hz w hw hzw p hp
  unfold IsSupContinuous
  first
  | exact fun w hw ε hε => (h' w hw ε hε).mono fun z hz p hp => (hz p hp).le
  | exact fun w hw => Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
      (h' w hw ε hε).mono fun z hz p hp => by
        rw [dist_comm, dist_eq_norm]
        exact hz p hp
  | exact fun w hw ε hε => (h ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun z hz hzw p hp => hδ.2 z hz w hw hzw p hp⟩
  | exact fun w hw ε hε => (h ε hε).imp fun δ hδ =>
      ⟨hδ.1, fun z hz hzw p hp => (hδ.2 z hz w hw hzw p hp).le⟩
  | exact h'

/-- The same with derivatives. -/
private theorem isSupContinuousC1_of_rest {k : ℕ}
    {H : ℝ × ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} (hH : ContDiff ℝ ∞ H) {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ z s, ∀ t ∈ Iio a, ∀ t' ∈ Iio a, H (z, s, t) = H (z, s, t'))
    (hb : ∀ z s, ∀ t ∈ Ioi b, ∀ t' ∈ Ioi b, H (z, s, t) = H (z, s, t')) :
    IsSupContinuous (fun z p => H (z, p)) (Icc 0 1) ∧ ∀ v : ℝ × ℝ,
      IsSupContinuous (fun z p => fderivWithin ℝ (fun q => H (z, q)) strip p v) (Icc 0 1) := by
  have ha' : ∀ t, t ≤ a - 1 → t ∈ Iio a := fun t ht => by
    rw [mem_Iio]
    linarith
  have hb' : ∀ t, b + 1 ≤ t → t ∈ Ioi b := fun t ht => by
    rw [mem_Ioi]
    linarith
  have hab' : a - 1 ≤ b + 1 := by linarith
  have hu : UniqueDiffOn ℝ (strip : Set (ℝ × ℝ)) := by
    rw [strip_eq_prod_univ]
    exact (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  refine ⟨isSupContinuous_of_rest (F := H) hH.continuous (fun _ _ _ => rfl) hab'
    (fun z s t ht => ha z s t (ha' t ht) _ (ha' _ le_rfl))
    fun z s t ht => hb z s t (hb' t ht) _ (hb' _ le_rfl), fun v => ?_⟩
  refine isSupContinuous_of_rest
    (F := fun q => fderiv ℝ H q (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) v))
    ((hH.continuous_fderiv (by simp)).clm_apply continuous_const) (fun z p hp => ?_) hab'
    (fun z s t ht => DFunLike.congr_fun
      (fderiv_eq_of_rest isOpen_Iio ha (ha' t ht) (ha' _ le_rfl)) _)
    fun z s t ht => DFunLike.congr_fun
      (fderiv_eq_of_rest isOpen_Ioi hb (hb' t ht) (hb' _ le_rfl)) _
  have h1 : HasFDerivAt H (fderiv ℝ H (z, p)) (z, p) :=
    (hH.differentiable (by simp) (z, p)).hasFDerivAt
  have h2 := (h1.comp p (hasFDerivAt_prodMk_right z p)).hasFDerivWithinAt.fderivWithin (hu p hp)
  exact DFunLike.congr_fun h2 v

/-- Fields that rest late have a limit. -/
private theorem endLimit_of_rest {k : ℕ} {A : ℝ × ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)}
    {a : ℝ → (Fin k → ℂ) →L[ℝ] (Fin k → ℂ)} {e : ℤˣ} (ha : ContDiff ℝ ∞ a) (R : ℝ)
    (h : ∀ s t, R ≤ ((e : ℤ) : ℝ) * t → A (s, t) = a s) : EndLimit A a e := by
  have he : ∀ p : ℝ × ℝ, (Transverse.endMap e p).1 = p.1 ∧
      ((e : ℤ) : ℝ) * (Transverse.endMap e p).2 = p.2 := fun p => by
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [Transverse.endMap, Transverse.timeFlip]
  have hA : ∀ p : ℝ × ℝ, R ≤ p.2 → A (Transverse.endMap e p) = a p.1 := fun p hp =>
    (h (Transverse.endMap e p).1 (Transverse.endMap e p).2 (by rwa [(he p).2])).trans
      (congrArg a (he p).1)
  have hs : ∀ p : ℝ × ℝ, p ∈ halfStrip (R + 1) → p.1 ∈ Icc (0 : ℝ) 1 ∧ R + 1 ≤ p.2 := by
    first
    | exact fun p hp => hp
    | exact fun p hp => by simpa [halfStrip, and_assoc] using hp
  have hm : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ∞ := fun n => by exact mod_cast le_top
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 := ha.comp contDiff_fst
  have hU : IsOpen {q : ℝ × ℝ | R < q.2} := isOpen_lt continuous_const continuous_snd
  have hpU : ∀ p : ℝ × ℝ, p ∈ halfStrip (R + 1) → p ∈ {q : ℝ × ℝ | R < q.2} := fun p hp =>
    show R < p.2 by linarith [(hs p hp).2]
  have hEq : EqOn (A ∘ Transverse.endMap e) (fun q : ℝ × ℝ => a q.1) {q : ℝ × ℝ | R < q.2} :=
    fun q hq => hA q (le_of_lt hq)
  have hsm : ContDiffOn ℝ ∞ (A ∘ Transverse.endMap e) (halfStrip (R + 1)) :=
    hG.contDiffOn.congr fun p hp => hEq (hpU p hp)
  have hD : ∀ n : ℕ, ∃ C : ℝ, ∀ p ∈ halfStrip (R + 1),
      ‖iteratedFDeriv ℝ n (A ∘ Transverse.endMap e) p‖ ≤ C := fun n => by
    have h1 : ∀ p : ℝ × ℝ, iteratedFDeriv ℝ n (fun q : ℝ × ℝ => a q.1) p =
        (iteratedFDeriv ℝ n a p.1).compContinuousLinearMap
          fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ := fun p =>
      (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right ha p (hm n)
    have hc : Continuous fun s : ℝ => iteratedFDeriv ℝ n (fun q : ℝ × ℝ => a q.1) (s, 0) :=
      (hG.continuous_iteratedFDeriv (hm n)).comp (continuous_id.prodMk continuous_const)
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨C, fun p hp => ?_⟩
    have h2 : iteratedFDeriv ℝ n (A ∘ Transverse.endMap e) p =
        iteratedFDeriv ℝ n (fun q : ℝ × ℝ => a q.1) p :=
      (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hU (hpU p hp)).symm.trans
        ((iteratedFDerivWithin_congr (𝕜 := ℝ) hEq (hpU p hp) n).trans
          (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) n hU (hpU p hp)))
    have h3 : iteratedFDeriv ℝ n (fun q : ℝ × ℝ => a q.1) p =
        iteratedFDeriv ℝ n (fun q : ℝ × ℝ => a q.1) (p.1, 0) := (h1 p).trans (h1 (p.1, 0)).symm
    rw [h2, h3]
    exact hC p.1 (hs p hp).1
  have hW : ∀ S : Set (ℝ × ℝ), UniqueDiffOn ℝ S → halfStrip (R + 1) ⊆ S → ∀ n : ℕ, ∃ C : ℝ,
      ∀ p ∈ halfStrip (R + 1),
        ‖iteratedFDerivWithin ℝ n (A ∘ Transverse.endMap e) S p‖ ≤ C := fun S hS hRS n => by
    obtain ⟨C, hC⟩ := hD n
    refine ⟨C, fun p hp => ?_⟩
    have h1 : ContDiffAt ℝ ∞ (A ∘ Transverse.endMap e) p :=
      hG.contDiffAt.congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (hU.mem_nhds (hpU p hp)))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (h1.of_le (hm n)) (hRS hp)]
    exact hC p hp
  have hu : UniqueDiffOn ℝ (halfStrip (R + 1) : Set (ℝ × ℝ)) := by
    have h1 : (halfStrip (R + 1) : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ Ici (R + 1) := by
      first
      | rfl
      | (ext p; simp [halfStrip, and_assoc])
    rw [h1]
    exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Ici _)
  have hH := hW _ hu Subset.rfl
  refine ⟨ha.contDiffOn, R + 1, 1, 0, one_pos, ?_, fun p hp => le_of_eq ?_⟩
  · first
    | exact ⟨hsm, hH⟩
    | exact hH
    | exact ⟨hsm, hD⟩
    | exact hD
    | exact ⟨hsm, hW strip (by
        rw [strip_eq_prod_univ]
        exact (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) fun p hp => by
          rw [strip_eq_prod_univ]
          exact ⟨(hs p hp).1, mem_univ _⟩⟩
    | (unfold HasBoundedDerivs
       exact hH)
  · rw [hA p (by linarith [(hs p hp).2]), sub_self, norm_zero, zero_mul]

/-- Turns with a given phase at the right end. -/
private theorem isFramePath_phase (n : ℤ) (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ z ∈ Icc (0 : ℝ) 1, f (z, 0) = 0 ∧ f (z, 1) = 0) :
    IsFramePath (d := d)
      (fun z p => zeroRotation d n (Real.smoothTransition (p.2 - c) * f (z, p.1)))
      (fun _ _ => 1) fun z s => zeroRotation d n (f (z, s)) where
  isSupContinuousC1 := by
    have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        zeroRotation d n (Real.smoothTransition (q.2.2 - c) * f (q.1, q.2.1)) :=
      (contDiff_turn n).comp ((Real.smoothTransition.contDiff.comp
        ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).mul
          (hf.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
    have key := isSupContinuousC1_of_rest hH (show c ≤ c + 1 by linarith)
      (fun z s t ht t' ht' => by
        dsimp only
        rw [Real.smoothTransition.zero_of_nonpos (show t - c ≤ 0 by linarith [mem_Iio.1 ht]),
          Real.smoothTransition.zero_of_nonpos (show t' - c ≤ 0 by linarith [mem_Iio.1 ht'])])
      fun z s t ht t' ht' => by
        dsimp only
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t - c by linarith [mem_Ioi.1 ht]),
          Real.smoothTransition.one_of_one_le (show 1 ≤ t' - c by linarith [mem_Ioi.1 ht'])]
    first
    | exact key
    | exact ⟨key.1, key.2⟩
  contDiffOn z _ := ((contDiff_turn n).comp ((Real.smoothTransition.contDiff.comp
    (contDiff_snd.sub contDiff_const)).mul
      (hf.comp (contDiff_const.prodMk contDiff_fst)))).contDiffOn
  isUnit _ _ _ _ := isUnit_zeroTurn n _
  commute _ _ _ _ := ContinuousLinearMap.ext fun v => funext fun k => by
    simp [Gauge.mulI, TR.endRotation_apply, mul_left_comm]
  mem_realVectors z hz := by
    intro p hp hp1 v hv
    have h : f (z, p.1) = 0 := by
      rcases hp1 with h | h <;> simp [h, hf0 z hz]
    simpa [h, TR.endRotation_zero] using hv
  left z hz := endLimit_of_rest contDiff_const (-c) fun s t ht => by
    have ht' : -c ≤ -t := by simpa using ht
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (show t - c ≤ 0 by linarith), zero_mul]
    exact TR.endRotation_zero _
  right z hz := endLimit_of_rest ((contDiff_turn n).comp
      (hf.comp (contDiff_const.prodMk contDiff_id))) (c + 1) fun s t ht => by
    have ht' : c + 1 ≤ t := by simpa using ht
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t - c by linarith), one_mul]
  isUnit_end _ _ := fun _ _ => ⟨isUnit_one, isUnit_zeroTurn n _⟩

private theorem contDiff_edgePhase (ℓ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => edgePhase ℓ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => edgeFactor ℓ (q.1, 1 - q.2) :=
    (contDiff_edgeFactor ℓ).comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
  exact (((contDiff_edgeFactor ℓ).mul contDiff_snd).sub (h1.mul (contDiff_const.sub
    contDiff_snd))).add (contDiff_const.sub contDiff_snd)

/-- **Frames for the zero.** They are one near the zero, and near the edges the zero is one in these
frames. The phase at the right end is that of `middleStep`, changed by `f`. -/
theorem exists_phasedZero {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : 8 * ℓ < 1) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, f (z, s) ∈ Icc (-1 : ℝ) 1)
    (hf0 : ∀ z ∈ Icc (0 : ℝ) 1, ∀ s, s ≤ ℓ ∨ 1 - ℓ ≤ s → f (z, s) = 0) (hf2 : ∀ s, f (0, s) = 0) :
    ∃ W N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsFramePath W (turnedCollar (fun _ _ => 1) 0) (turnedCollar (fun _ _ => 1) 1) ∧
      (∀ p ∈ strip, W 0 p = 1) ∧ N 0 = W 1 ∧
      IsFramePath N (fun _ _ => 1) (fun z s => zeroRotation d 1 (s - middleStep s + f (z, s))) ∧
      ∀ z ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip,
        (p.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) → p.2 ≤ 1 / 8 → N z p = 1) ∧
        (p.1 ≤ ℓ ∨ 1 - ℓ ≤ p.1 → N z p = normalField d (1 / 2, 0) p) := by
  obtain ⟨A, hA, hA0, hA1, hA2⟩ := exists_zeroFrame (d := d) hℓ hℓ1
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hB := isFramePath_phase (d := d) 1 (1 / 8) (f := fun q => edgePhase ℓ q.1 q.2 - q.2)
    ((contDiff_edgePhase ℓ).sub contDiff_snd) fun z _ => by
        simp [edgePhase, edgeFactor_of_ge hℓ (show 2 * ℓ ≤ 1 by linarith)]
  have hC := (isFramePath_phase (d := d) 1 (1 / 8) (f := fun q => q.1 * (q.2 - middleStep q.2))
    (contDiff_fst.mul (contDiff_snd.sub (contDiff_phase.comp contDiff_snd))) fun z _ => by
        rw [phase_of_le (by norm_num), phase_of_ge (by norm_num)]
        simp).reparam (c := fun z => min (2 * z) 1) (by fun_prop) fun z hz =>
          ⟨le_min (by linarith [hz.1]) zero_le_one, min_le_right _ _⟩
  dsimp only at hB hC
  have hW := (hA.mul hB).mul hC
  have hF := isFramePath_phase (d := d) 1 (1 / 8) hf fun z hz =>
    ⟨hf0 z hz 0 (.inl hℓ.le), hf0 z hz 1 (.inr (by linarith))⟩
  have hN := (hW.reparam (c := fun _ => 1) continuous_const fun _ _ => h1).mul hF
  have hR (s : ℝ) : TR.endRotation (shiftEnd (-1) 0) s = zeroRotation d 1 s := rfl
  have hR0 : zeroRotation d 1 0 = 1 := TR.endRotation_zero _
  refine ⟨_, _, hW.congr (fun σ _ s _ => ?_) fun σ _ s _ => ?_, fun p hp => ?_, funext fun p => ?_,
    hN.congr (fun z _ s _ => ?_) fun z _ s _ => ?_,
    fun z hz p hp => ⟨fun hp1 hp2 => ?_, fun hp1 => ?_⟩⟩
  · simp only [turnedCollar, mul_one]
    apply zeroRotation_zero
  · rw [turnedCollar, mul_one, endRotation_eq_zeroTurn_neg, hR, ← zeroTurn_add, ← zeroTurn_add]
    have h2 : -((min (2 * σ) 1 : ℝ) * (middleStep s - s)) =
        s - edgePhase ℓ σ s + (edgePhase ℓ σ s - s) +
          (min (2 * σ) 1 : ℝ) * (s - middleStep s) := by ring
    exact congrArg (zeroRotation d 1) h2
  · have h2 : edgePhase ℓ 0 p.1 - p.1 = 0 := by
      simp only [edgePhase, edgeFactor]
      ring
    simp [hA0 p hp, h2, hR0, min_eq_left (zero_le_one' ℝ)]
  · simp [hf2, hR0]
  · simp
  · rw [hR, ← zeroTurn_add, ← zeroTurn_add, ← zeroTurn_add]
    have h2 : s - middleStep s + f (z, s) = s - edgePhase ℓ 1 s + (edgePhase ℓ 1 s - s) +
        (min (2 * 1) 1 : ℝ) * (s - middleStep s) + f (z, s) := by
      rw [min_eq_right (by norm_num)]
      ring
    exact congrArg (zeroRotation d 1) h2
  · have h2 : Real.smoothTransition (p.2 - 1 / 8) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hA1 1 p hp ⟨by linarith [hp1.1], by linarith [hp1.2]⟩]
    simp only [h2, zero_mul, hR0, one_mul]
  · have h2 : edgePhase ℓ 1 p.1 = middleStep p.1 := by
      rcases hp1 with h | h
      · rw [edgePhase, edgeFactor_of_le hℓ h, edgeFactor_of_ge hℓ (by linarith),
          phase_of_le (by linarith)]
        ring
      · rw [edgePhase, edgeFactor_of_le hℓ (show 1 - p.1 ≤ ℓ by linarith),
          edgeFactor_of_ge hℓ (by linarith), phase_of_ge (by linarith)]
        ring
    rw [hA2 p hp hp1, h2, hf0 z hz p.1 hp1, mul_assoc, mul_assoc, ← zeroTurn_add,
      ← zeroTurn_add]
    have h3 (x y : ℝ) :
        x * (y - p.1) + (x * ((min (2 * 1) 1 : ℝ) * (p.1 - y)) + x * 0) = 0 := by
      rw [min_eq_right (by norm_num)]
      ring
    rw [h3, hR0, mul_one]

end FloerAnalysis.Orientation
