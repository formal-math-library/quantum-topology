/-
The positions in the arms of the ball centre.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Basic
import Canon.Lemmas.Knot.PretzelCover.Stereographic

/-!
# The positions in the arms of the ball centre

With `η = w / (1 + l)` the square of the distance of a position from the origin grows strictly in
`l` at fixed `η`, and the distance and the coordinate of the disc give `η` back.  So an arm maps
the half space of its invariant coordinates homeomorphically onto an open part of the cone over its
disc, the arms do not meet, and near the rays the positions are those with `l > 1`.

## Main definitions

* `CassonGordon.ballGrowth`: the square of the distance.
* `CassonGordon.ballArmCoord`: the coordinate in the disc.
* `CassonGordon.ballArmInv`: the distance and `η` from a position.

## Main results

* `CassonGordon.ballArmPos_mem`, `ballArmPos_injective_iff`, `isOpenEmbedding_ballArmPos`.
* `CassonGordon.exists_isOpen_centreRay_subset`.
-/

open Set Function Filter Topology
open Knot.PretzelCover
open scoped ContDiff ComplexConjugate

noncomputable section

namespace CassonGordon

/-- A map after which a differentiable map has injective differential has injective differential. -/
theorem injective_fderiv_of_comp {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : E → F} {g : F → P} {q : E → P} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (h : g ∘ f =ᶠ[𝓝 x] q) (hq : Injective (fderiv ℝ q x)) :
    Injective (fderiv ℝ f x) := by
  rw [← h.fderiv_eq, fderiv_comp x hg hf, ContinuousLinearMap.coe_comp] at hq
  exact hq.of_comp

/-- The square of the distance of a position, in `l` and `b = |η|²`. -/
def ballGrowth (l b : ℝ) : ℝ :=
  (1 + l) ^ 2 * b + l / (1 + l) * ballCutoff ((1 + l) ^ 2 * b)

/-- Adding a part of the cutoff keeps the order. -/
theorem strictMono_add_mul_ballCutoff {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    StrictMono fun a => a + q * ballCutoff a := by
  refine strictMono_of_deriv_pos fun a => ?_
  have hd : HasDerivAt (fun a => a + q * ballCutoff a) (1 + q * deriv ballCutoff a) a :=
    (hasDerivAt_id a).add (((isBallCutoff_ballCutoff.contDiff.differentiable (by simp)) a)
      |>.hasDerivAt.const_mul q)
  rw [hd.deriv]
  have h := abs_lt.1 (isBallCutoff_ballCutoff.abs_deriv_lt a)
  rcases hq.1.eq_or_lt with rfl | hq0
  · simp
  · nlinarith [hq.2]

/-- The factor of the cutoff is between zero and one. -/
theorem div_one_add_mem {l : ℝ} (hl : 0 ≤ l) : l / (1 + l) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

/-- The growth is smooth. -/
theorem contDiffAt_ballGrowth {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ballGrowth p.1 p.2) p := by
  have h0 : (1 : ℝ) + p.1 ≠ 0 := by linarith
  have ha : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (1 + p.1) ^ 2 * p.2) p :=
    (((contDiffAt_const.add contDiffAt_fst).pow 2).mul contDiffAt_snd)
  exact ha.add ((contDiffAt_fst.div (contDiffAt_const.add contDiffAt_fst) h0).mul
    (isBallCutoff_ballCutoff.contDiff.contDiffAt.comp p ha))

/-- Its derivative in `l`. -/
theorem hasDerivAt_ballGrowth {l : ℝ} (hl : 0 ≤ l) (b : ℝ) :
    HasDerivAt (fun l => ballGrowth l b)
      (2 * (1 + l) * b * (1 + l / (1 + l) * deriv ballCutoff ((1 + l) ^ 2 * b)) +
        ballCutoff ((1 + l) ^ 2 * b) / (1 + l) ^ 2) l := by
  have h0 : (1 : ℝ) + l ≠ 0 := by linarith
  have ha : HasDerivAt (fun l : ℝ => (1 + l) ^ 2 * b) (2 * (1 + l) * b) l :=
    ((((hasDerivAt_id l).const_add 1).pow 2).mul_const b).congr_deriv (by simp)
  have hq : HasDerivAt (fun l : ℝ => l / (1 + l)) (1 / (1 + l) ^ 2) l :=
    ((hasDerivAt_id l).div ((hasDerivAt_id l).const_add 1) h0).congr_deriv (by simp)
  have hc : HasDerivAt (fun l : ℝ => ballCutoff ((1 + l) ^ 2 * b))
      (deriv ballCutoff ((1 + l) ^ 2 * b) * (2 * (1 + l) * b)) l :=
    ((isBallCutoff_ballCutoff.contDiff.differentiable (by simp)) _).hasDerivAt.comp l ha
  refine (ha.add (hq.mul hc)).congr_deriv ?_
  ring

/-- The derivative is positive. -/
theorem deriv_ballGrowth_pos {l b : ℝ} (hl : 0 ≤ l) (hb : 0 ≤ b) :
    0 < deriv (fun l => ballGrowth l b) l := by
  rw [(hasDerivAt_ballGrowth hl b).deriv]
  rcases hb.eq_or_lt with rfl | hb
  · rw [mul_zero, mul_zero, zero_mul, zero_add, isBallCutoff_ballCutoff.apply_zero]
    positivity
  · have hq := div_one_add_mem hl
    have h := abs_lt.1 (isBallCutoff_ballCutoff.abs_deriv_lt ((1 + l) ^ 2 * b))
    have h1 : 0 < 1 + l / (1 + l) * deriv ballCutoff ((1 + l) ^ 2 * b) := by
      rcases hq.1.eq_or_lt with e | e
      · rw [← e]; simp
      · nlinarith [hq.2]
    have h2 : 0 ≤ ballCutoff ((1 + l) ^ 2 * b) := (isBallCutoff_ballCutoff.mem_Icc _).1
    positivity

/-- It is continuous. -/
theorem continuousOn_ballGrowth (b : ℝ) : ContinuousOn (fun l => ballGrowth l b) (Ici 0) :=
  fun _ hl => (hasDerivAt_ballGrowth hl b).continuousAt.continuousWithinAt

/-- **The growth is strict.** -/
theorem strictMonoOn_ballGrowth {b : ℝ} (hb : 0 ≤ b) :
    StrictMonoOn (fun l => ballGrowth l b) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_ballGrowth b) fun _ hl =>
    deriv_ballGrowth_pos (interior_subset hl) hb

/-! ### One position -/

/-- The coordinate in the disc of a position. -/
def ballArmCoord (q : ℝ × ℂ) : ℂ := (((1 + q.1) * ballArmSize q)⁻¹ : ℝ) * q.2

/-- The position. -/
theorem ballArmPos_eq (σ : ℝ) (i : Fin 3) (q : ℝ × ℂ) :
    ballArmPos σ i q = ballArmSize q • disc σ i (ballArmCoord q) := rfl

/-- The square under the root is at least that of the length of the second entry. -/
theorem norm_sq_le_add {q : ℝ × ℂ} (hq : 0 ≤ q.1) :
    ‖q.2‖ ^ 2 ≤ ‖q.2‖ ^ 2 + q.1 / (1 + q.1) * ballCutoff (‖q.2‖ ^ 2) :=
  le_add_of_nonneg_right (mul_nonneg (div_one_add_mem hq).1
    (isBallCutoff_ballCutoff.mem_Icc _).1)

/-- The square under the root is positive. -/
theorem add_ballCutoff_pos {q : ℝ × ℂ} (hq : 0 < q.1) :
    0 < ‖q.2‖ ^ 2 + q.1 / (1 + q.1) * ballCutoff (‖q.2‖ ^ 2) := by
  rcases eq_or_ne q.2 0 with h | h
  · rw [h, norm_zero, zero_pow two_ne_zero, zero_add, isBallCutoff_ballCutoff.apply_zero, mul_one]
    positivity
  · exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h) 2) (norm_sq_le_add hq.le)

/-- The distance is positive. -/
theorem ballArmSize_pos {q : ℝ × ℂ} (hq : 0 < q.1) : 0 < ballArmSize q :=
  Real.sqrt_pos.2 (add_ballCutoff_pos hq)

/-- Its square. -/
theorem sq_ballArmSize {q : ℝ × ℂ} (hq : 0 ≤ q.1) :
    ballArmSize q ^ 2 = ‖q.2‖ ^ 2 + q.1 / (1 + q.1) * ballCutoff (‖q.2‖ ^ 2) :=
  Real.sq_sqrt ((sq_nonneg _).trans (norm_sq_le_add hq))

/-- Its square is the growth. -/
theorem sq_ballArmSize_eq_ballGrowth {q : ℝ × ℂ} (hq : 0 ≤ q.1) :
    ballArmSize q ^ 2 = ballGrowth q.1 (‖q.2‖ ^ 2 / (1 + q.1) ^ 2) := by
  rw [sq_ballArmSize hq, ballGrowth,
    mul_div_cancel₀ _ (pow_ne_zero 2 (show (1 : ℝ) + q.1 ≠ 0 by linarith))]

/-- The distance times the coordinate is `η`. -/
theorem ballArmSize_mul_ballArmCoord {q : ℝ × ℂ} (hq : 0 < q.1) :
    (ballArmSize q : ℂ) * ballArmCoord q = ((1 + q.1)⁻¹ : ℝ) * q.2 := by
  rw [ballArmCoord, ← mul_assoc, ← Complex.ofReal_mul, mul_inv, mul_left_comm,
    mul_inv_cancel₀ (ballArmSize_pos hq).ne', mul_one]

/-- The coordinate is in the open disc. -/
theorem norm_ballArmCoord_lt_one {q : ℝ × ℂ} (hq : 0 < q.1) : ‖ballArmCoord q‖ < 1 := by
  have hS := ballArmSize_pos hq
  have h1 : (1 : ℝ) < 1 + q.1 := by linarith
  rw [ballArmCoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity), mul_one]
  have h2 : ‖q.2‖ ≤ ballArmSize q :=
    (Real.le_sqrt (norm_nonneg _) (add_ballCutoff_pos hq).le).2 (norm_sq_le_add hq.le)
  exact h2.trans_lt (lt_mul_of_one_lt_left hS h1)

variable {σ : ℝ}

/-- The length of a multiple of a point of the sphere. -/
theorem sq_norm_smul_sphereTwo (S : ℝ) {p : ℂ × ℝ} (hp : p ∈ sphereTwo) :
    ‖(S • p).1‖ ^ 2 + (S • p).2 ^ 2 = S ^ 2 := by
  have h : ‖p.1‖ ^ 2 + p.2 ^ 2 = 1 := hp
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow, sq_abs,
    mul_pow, ← mul_add, h, mul_one]

/-- A multiple of a point of the sphere is on a ray when the point is the centre of that disc and
the factor at least one. -/
theorem smul_mem_centreRay_iff (σ : ℝ) {i : Fin 3} {R : ℝ} (hR : 0 < R) {p : ℂ × ℝ}
    (hp : p ∈ sphereTwo) : R • p ∈ centreRay i ↔ p = disc σ i 0 ∧ 1 ≤ R := by
  rw [disc_zero σ i]
  constructor
  · rintro ⟨t, ht, e⟩
    have h1 : ‖((t : ℂ) * (bandDirection i : ℂ), (0 : ℝ)).1‖ ^ 2 +
        ((t : ℂ) * (bandDirection i : ℂ), (0 : ℝ)).2 ^ 2 = R ^ 2 := by
      have e' : ((t : ℂ) * (bandDirection i : ℂ), (0 : ℝ)) = R • p := e
      rw [e', sq_norm_smul_sphereTwo R hp]
    simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h1
    have hRt : t = R := (pow_left_inj₀ (zero_le_one.trans ht) hR.le two_ne_zero).1 h1
    subst hRt
    refine ⟨smul_right_injective (ℂ × ℝ) hR.ne' (Eq.trans e.symm ?_), ht⟩
    simp [Complex.real_smul]
  · rintro ⟨rfl, hR1⟩
    exact ⟨R, hR1, by simp [Complex.real_smul]⟩

/-- A point of the cone over a disc is in the domain if it is not on the ray of its centre. -/
theorem smul_disc_mem_ballDomain (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {S : ℝ} (hS : 0 < S)
    {z : ℂ} (hz : ‖z‖ < 1) (h0 : z = 0 → S < 1) : S • disc σ i z ∈ ballDomain := by
  intro j hj
  obtain ⟨e, hS1⟩ := (smul_mem_centreRay_iff σ hS (disc_mem_sphereTwo hσ hσ1 i hz.le)).1 hj
  rcases eq_or_ne i j with rfl | hij
  · exact absurd (h0 (disc_injective hσ hσ1 i hz.le (by simp) e)) (not_lt.2 hS1)
  · have h := discRadius_eq_one_of_lt hσ hσ1 hij (disc_mem_sphereTwo hσ hσ1 i hz.le)
      ((discRadius_disc hσ hσ1 i hz.le).trans_lt hz)
    rw [e, discRadius_disc hσ hσ1 j (by simp), norm_zero] at h
    exact zero_ne_one h

/-- **The positions are in the domain.** -/
theorem ballArmPos_mem (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ} (hq : 0 < q.1) :
    ballArmPos σ i q ∈ ballDomain := by
  refine smul_disc_mem_ballDomain hσ hσ1 i (ballArmSize_pos hq) (norm_ballArmCoord_lt_one hq)
    fun h => (sq_lt_one_iff₀ (ballArmSize_pos hq).le).1 ?_
  have h2 : q.2 = 0 := by
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h
    exact h.resolve_left (inv_ne_zero
      (mul_pos (by linarith : (0 : ℝ) < 1 + q.1) (ballArmSize_pos hq)).ne')
  rw [sq_ballArmSize hq.le, h2, norm_zero, zero_pow two_ne_zero, zero_add,
    isBallCutoff_ballCutoff.apply_zero, mul_one, div_lt_one (by linarith)]
  linarith

/-- The square of the length of a position. -/
theorem sq_norm_ballArmPos (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ} (hq : 0 < q.1) :
    ‖(ballArmPos σ i q).1‖ ^ 2 + (ballArmPos σ i q).2 ^ 2 = ballArmSize q ^ 2 :=
  sq_norm_smul_sphereTwo _ (disc_mem_sphereTwo hσ hσ1 i (norm_ballArmCoord_lt_one hq).le)

/-- **The positions determine the arm and the invariant coordinates.** -/
theorem ballArmPos_injective_iff (hσ : 0 < σ) (hσ1 : σ < 1) {i j : Fin 3} {q q' : ℝ × ℂ}
    (hq : 0 < q.1) (hq' : 0 < q'.1) :
    ballArmPos σ i q = ballArmPos σ j q' ↔ i = j ∧ q = q' := by
  refine ⟨fun e => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  have hS : ballArmSize q = ballArmSize q' :=
    (pow_left_inj₀ (ballArmSize_pos hq).le (ballArmSize_pos hq').le two_ne_zero).1
      (by rw [← sq_norm_ballArmPos hσ hσ1 i hq, e, sq_norm_ballArmPos hσ hσ1 j hq'])
  have hz := norm_ballArmCoord_lt_one hq
  have hz' := norm_ballArmCoord_lt_one hq'
  rw [ballArmPos_eq, ballArmPos_eq, ← hS] at e
  have ed := smul_right_injective (ℂ × ℝ) (ballArmSize_pos hq).ne' e
  obtain rfl : i = j := by
    by_contra hij
    have h := discRadius_eq_one_of_lt hσ hσ1 hij (disc_mem_sphereTwo hσ hσ1 i hz.le)
      ((discRadius_disc hσ hσ1 i hz.le).trans_lt hz)
    rw [ed, discRadius_disc hσ hσ1 j hz'.le] at h
    exact hz'.ne h
  have ec := disc_injective hσ hσ1 i hz.le hz'.le ed
  have hη : (((1 + q.1)⁻¹ : ℝ) : ℂ) * q.2 = (((1 + q'.1)⁻¹ : ℝ) : ℂ) * q'.2 := by
    rw [← ballArmSize_mul_ballArmCoord hq, ← ballArmSize_mul_ballArmCoord hq', hS, ec]
  have hb : ‖q.2‖ ^ 2 / (1 + q.1) ^ 2 = ‖q'.2‖ ^ 2 / (1 + q'.1) ^ 2 := by
    have h := congrArg (fun z => ‖z‖ ^ 2) hη
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow] at h
    rw [div_eq_inv_mul, div_eq_inv_mul, h]
  have hl : q.1 = q'.1 := by
    refine (strictMonoOn_ballGrowth (div_nonneg (sq_nonneg ‖q.2‖) (sq_nonneg (1 + q.1)))).injOn
      hq.le hq'.le ?_
    show ballGrowth q.1 _ = ballGrowth q'.1 _
    rw [← sq_ballArmSize_eq_ballGrowth hq.le, hS, sq_ballArmSize_eq_ballGrowth hq'.le, hb]
  rw [hl] at hη
  exact ⟨rfl, Prod.ext hl (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
    (inv_ne_zero (show (1 : ℝ) + q'.1 ≠ 0 by linarith))) hη)⟩

/-- **A point of the cone is a position with `l > 1`** when the growth at one is smaller. -/
theorem exists_ballArmPos_eq (i : Fin 3) {S : ℝ} (hS : 0 < S) {z : ℂ} (hz : z = 0 → S < 1)
    (h1 : ballGrowth 1 (S ^ 2 * ‖z‖ ^ 2) < S ^ 2) :
    ∃ q : ℝ × ℂ, 1 < q.1 ∧ ballArmPos σ i q = S • disc σ i z := by
  set b := S ^ 2 * ‖z‖ ^ 2
  obtain ⟨T, hT1, hT⟩ : ∃ T, 1 ≤ T ∧ S ^ 2 ≤ ballGrowth T b := by
    rcases eq_or_ne z 0 with rfl | hz0
    · have hS1 : 0 < 1 - S ^ 2 := sub_pos.2 ((sq_lt_one_iff₀ hS.le).2 (hz rfl))
      refine ⟨1 + S ^ 2 / (1 - S ^ 2), le_add_of_nonneg_right (by positivity), ?_⟩
      have hb : b = 0 := by simp [b]
      rw [hb, ballGrowth, mul_zero, zero_add, isBallCutoff_ballCutoff.apply_zero, mul_one,
        le_div_iff₀ (by positivity)]
      field_simp
      nlinarith [hS1, sq_nonneg S]
    · have hz1 := norm_pos_iff.2 hz0
      refine ⟨1 + ‖z‖⁻¹, le_add_of_nonneg_right (by positivity), ?_⟩
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (div_one_add_mem
        (by positivity)).1 (isBallCutoff_ballCutoff.mem_Icc _).1))
      have h2 : 1 ≤ (1 + (1 + ‖z‖⁻¹)) * ‖z‖ := by
        rw [add_mul, add_mul, inv_mul_cancel₀ hz1.ne']
        linarith
      calc S ^ 2 = S ^ 2 * 1 := (mul_one _).symm
        _ ≤ S ^ 2 * ((1 + (1 + ‖z‖⁻¹)) * ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h2) (sq_nonneg S)
        _ = _ := by simp only [b]; ring
  obtain ⟨l, hl, e⟩ := intermediate_value_Icc hT1
    ((continuousOn_ballGrowth b).mono fun x hx => zero_le_one.trans hx.1) ⟨h1.le, hT⟩
  have hl1 : 1 < l := hl.1.lt_of_ne fun h => h1.ne (by rw [← e, h])
  have hl0 : 0 < l := zero_lt_one.trans hl1
  have hl2 : (1 : ℝ) + l ≠ 0 := by linarith
  refine ⟨(l, (((1 + l) * S : ℝ) : ℂ) * z), hl1, ?_⟩
  have hsize : ballArmSize (l, (((1 + l) * S : ℝ) : ℂ) * z) = S := by
    refine (pow_left_inj₀ (ballArmSize_pos (q := (l, _)) hl0).le hS.le two_ne_zero).1 ?_
    rw [sq_ballArmSize_eq_ballGrowth (q := (l, _)) hl0.le]
    show ballGrowth l (‖(((1 + l) * S : ℝ) : ℂ) * z‖ ^ 2 / (1 + l) ^ 2) = _
    rw [← e]
    refine congrArg (ballGrowth l) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [b]
    field_simp
  have hne : (((1 + l) * S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (mul_ne_zero hl2 hS.ne')
  rw [ballArmPos_eq, ballArmCoord, hsize, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hne,
    one_mul]

/-! ### Differentials -/

/-- The distance squared and `η` from a position. -/
def ballArmInv (σ : ℝ) (i : Fin 3) (X : ℂ × ℝ) : ℝ × ℂ :=
  (‖X.1‖ ^ 2 + X.2 ^ 2,
    (√(‖X.1‖ ^ 2 + X.2 ^ 2) * (Complex.log (X.1 * conj (bandDirection i : ℂ))).im : ℝ) +
      (X.2 / σ : ℝ) * Complex.I)

/-- The distance squared and `η` from the invariant coordinates. -/
def ballArmData (q : ℝ × ℂ) : ℝ × ℂ :=
  (ballGrowth q.1 (‖q.2‖ ^ 2 / (1 + q.1) ^ 2), ((1 + q.1)⁻¹ : ℝ) * q.2)

/-- The distance and `η` are those of the position. -/
theorem ballArmInv_ballArmPos (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ} (hq : 0 < q.1) :
    ballArmInv σ i (ballArmPos σ i q) = ballArmData q := by
  have hS := ballArmSize_pos hq
  have hz := (norm_ballArmCoord_lt_one hq).le
  refine Prod.ext ((sq_norm_ballArmPos hσ hσ1 i hq).trans
    (sq_ballArmSize_eq_ballGrowth hq.le)) ?_
  show _ = (((1 + q.1)⁻¹ : ℝ) : ℂ) * q.2
  rw [← ballArmSize_mul_ballArmCoord hq]
  simp only [ballArmInv]
  rw [sq_norm_ballArmPos hσ hσ1 i hq, Real.sqrt_sq hS.le, Complex.log_im, ballArmPos_eq,
    Prod.smul_fst, Prod.smul_snd, Complex.real_smul, mul_assoc, Complex.arg_real_mul _ hS,
    show Complex.arg ((disc σ i (ballArmCoord q)).1 * conj (bandDirection i : ℂ)) =
      (ballArmCoord q).re from congrArg Complex.re (discCoord_disc hσ hσ1 i hz)]
  refine Complex.ext ?_ ?_
  · simp
  · simp [disc]
    field_simp

/-- A position is off the cut of the argument. -/
theorem ballArmPos_mem_slitPlane (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ}
    (hq : 0 < q.1) :
    (ballArmPos σ i q).1 * conj (bandDirection i : ℂ) ∈ Complex.slitPlane := by
  have hz := (norm_ballArmCoord_lt_one hq).le
  rw [Complex.mem_slitPlane_iff_arg, ballArmPos_eq, Prod.smul_fst, Complex.real_smul, mul_assoc,
    Complex.arg_real_mul _ (ballArmSize_pos hq),
    show Complex.arg ((disc σ i (ballArmCoord q)).1 * conj (bandDirection i : ℂ)) =
      (ballArmCoord q).re from congrArg Complex.re (discCoord_disc hσ hσ1 i hz)]
  refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (ballArmSize_pos hq).ne')
    (mul_ne_zero (fst_disc_ne_zero hσ hσ1 i hz) (by simp))⟩
  intro h
  linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans hz)).2, Real.pi_gt_three]

/-- The inverse data are smooth at a position. -/
theorem contDiffAt_ballArmInv (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (ballArmInv σ i) (ballArmPos σ i q) := by
  have hsq : ContDiffAt ℝ ∞ (fun X : ℂ × ℝ => ‖X.1‖ ^ 2 + X.2 ^ 2) (ballArmPos σ i q) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst |>.add (contDiff_snd.pow 2)).contDiffAt
  have hne : ‖(ballArmPos σ i q).1‖ ^ 2 + (ballArmPos σ i q).2 ^ 2 ≠ 0 := by
    rw [sq_norm_ballArmPos hσ hσ1 i hq]
    exact pow_ne_zero 2 (ballArmSize_pos hq).ne'
  have hlog : ContDiffAt ℝ ∞ (fun X : ℂ × ℝ =>
      Complex.log (X.1 * conj (bandDirection i : ℂ))) (ballArmPos σ i q) :=
    ContDiffAt.comp (g := Complex.log) (ballArmPos σ i q)
      ((Complex.contDiffAt_log (ballArmPos_mem_slitPlane hσ hσ1 i hq)).restrict_scalars ℝ)
      (contDiffAt_fst.mul contDiffAt_const)
  exact hsq.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((hsq.sqrt hne).mul (Complex.imCLM.contDiff.contDiffAt.comp _ hlog))).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.div_const σ)).mul
        contDiffAt_const))

/-- The data are smooth. -/
theorem contDiffAt_ballArmData {q : ℝ × ℂ} (hq : 0 ≤ q.1) : ContDiffAt ℝ ∞ ballArmData q := by
  have h0 : (1 : ℝ) + q.1 ≠ 0 := by linarith
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1, ‖q.2‖ ^ 2 / (1 + q.1) ^ 2)) q :=
    contDiffAt_fst.prodMk ((((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt).div
      ((contDiffAt_const.add contDiffAt_fst).pow 2) (pow_ne_zero 2 h0))
  exact (ContDiffAt.comp (g := fun p : ℝ × ℝ => ballGrowth p.1 p.2) q
    (contDiffAt_ballGrowth (p := (q.1, _)) hq) hb).prodMk
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((contDiffAt_const.add contDiffAt_fst).inv h0)).mul contDiffAt_snd)

/-- Their differential is injective. -/
theorem injective_fderiv_ballArmData {q : ℝ × ℂ} (hq : 0 < q.1) :
    Injective (fderiv ℝ ballArmData q) := by
  set l₀ := q.1 with hl₀
  set η₀ : ℂ := ((1 + q.1)⁻¹ : ℝ) * q.2 with hη₀
  let M : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ((1 + p.1)⁻¹ : ℝ) * p.2)
  let T : ℝ × ℂ → ℝ × ℂ := fun p => (ballGrowth p.1 (‖p.2‖ ^ 2), p.2)
  have h0 : (1 : ℝ) + q.1 ≠ 0 := by linarith
  have hev : T ∘ M =ᶠ[𝓝 q] ballArmData := by
    filter_upwards with p
    refine Prod.ext (congrArg (ballGrowth p.1) ?_) rfl
    show ‖(((1 + p.1)⁻¹ : ℝ) : ℂ) * p.2‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
  have hMd : DifferentiableAt ℝ M q :=
    ((contDiffAt_fst (n := ∞)).prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((contDiffAt_const.add contDiffAt_fst).inv h0)).mul contDiffAt_snd)).differentiableAt
        (by simp)
  have hg : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => ballGrowth p.1 (‖p.2‖ ^ 2)) (M q) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => ballGrowth p.1 p.2) (M q)
      (contDiffAt_ballGrowth (p := (q.1, _)) hq.le)
      (contDiffAt_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt)
  have hTd : DifferentiableAt ℝ T (M q) :=
    (hg.prodMk contDiffAt_snd).differentiableAt (by simp)
  have hM : Injective (fderiv ℝ M q) := by
    refine injective_fderiv_of_comp (g := fun p : ℝ × ℂ => (p.1, ((1 + p.1 : ℝ) : ℂ) * p.2))
      (q := id) ?_ hMd ?_ ?_
    · exact ((contDiffAt_fst (n := ∞)).prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_const.add contDiffAt_fst)).mul contDiffAt_snd)).differentiableAt (by simp)
    · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with p hp
      refine Prod.ext rfl ?_
      show ((1 + p.1 : ℝ) : ℂ) * ((((1 + p.1)⁻¹ : ℝ) : ℂ) * p.2) = p.2
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith : (1 : ℝ) + p.1 ≠ 0),
        Complex.ofReal_one, one_mul]
    · rw [fderiv_id]
      exact injective_id
  have hT : Injective (fderiv ℝ T (M q)) := by
    have hgd := (hg.differentiableAt (by simp)).hasFDerivAt
    have hTf : HasFDerivAt T ((fderiv ℝ (fun p : ℝ × ℂ => ballGrowth p.1 (‖p.2‖ ^ 2)) (M q)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (M q) := hgd.prodMk hasFDerivAt_snd
    have hline : HasDerivAt (fun t : ℝ => (t, η₀)) ((1 : ℝ), (0 : ℂ)) l₀ :=
      (hasDerivAt_id l₀).prodMk (hasDerivAt_const l₀ η₀)
    have hd1 : HasDerivAt (fun t : ℝ => ballGrowth t (‖η₀‖ ^ 2))
        (fderiv ℝ (fun p : ℝ × ℂ => ballGrowth p.1 (‖p.2‖ ^ 2)) (M q) (1, 0)) l₀ :=
      HasFDerivAt.comp_hasDerivAt l₀ (l := fun p : ℝ × ℂ => ballGrowth p.1 (‖p.2‖ ^ 2))
        (f := fun t : ℝ => (t, η₀)) hgd hline
    have hpos := deriv_ballGrowth_pos hq.le (sq_nonneg ‖η₀‖)
    rw [hd1.deriv] at hpos
    rw [hTf.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    have h2 : h.2 = 0 := congrArg Prod.snd hh
    have h1 : fderiv ℝ (fun p : ℝ × ℂ => ballGrowth p.1 (‖p.2‖ ^ 2)) (M q) h = 0 :=
      congrArg Prod.fst hh
    rw [show h = h.1 • ((1 : ℝ), (0 : ℂ)) from Prod.ext (by simp) (by simp [h2]), map_smul,
      smul_eq_mul, mul_eq_zero] at h1
    exact Prod.ext (h1.resolve_right hpos.ne') h2
  rw [← hev.fderiv_eq, fderiv_comp q hTd hMd, ContinuousLinearMap.coe_comp]
  exact hT.comp hM

/-- **The positions are smooth.** -/
theorem contDiffAt_ballArmPos (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (ballArmPos σ i) q := by
  have h0 : (1 : ℝ) + q.1 ≠ 0 := by linarith
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖ ^ 2) q :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have hs : ContDiffAt ℝ ∞ ballArmSize q :=
    (hn.add ((contDiffAt_fst.div (contDiffAt_const.add contDiffAt_fst) h0).mul
      (isBallCutoff_ballCutoff.contDiff.contDiffAt.comp q hn))).sqrt (add_ballCutoff_pos hq).ne'
  have hc : ContDiffAt ℝ ∞ ballArmCoord q :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp q (((contDiffAt_const.add contDiffAt_fst).mul
      hs).inv (mul_ne_zero h0 (ballArmSize_pos hq).ne'))).mul contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (disc σ i) (ballArmCoord q) := by
    have him : ContDiffAt ℝ ∞ (fun w : ℂ => σ * w.im) (ballArmCoord q) :=
      contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt
    have hpos : (0 : ℝ) < 1 - (σ * (ballArmCoord q).im) ^ 2 :=
      sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2
        (abs_mul_im_lt_one hσ hσ1 (norm_ballArmCoord_lt_one hq).le))
    have hexp : ContDiffAt ℝ ∞ (fun w : ℂ => (Circle.exp (bandAngle i + w.re) : ℂ))
        (ballArmCoord q) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
        (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt)).mul contDiffAt_const).cexp
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiffAt_const.sub (him.pow 2)).sqrt hpos.ne')).mul hexp).prodMk him
  exact hs.smul (hd.comp q hc)

/-- Their differential is injective. -/
theorem injective_fderiv_ballArmPos (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) {q : ℝ × ℂ}
    (hq : 0 < q.1) : Injective (fderiv ℝ (ballArmPos σ i) q) :=
  injective_fderiv_of_comp ((contDiffAt_ballArmInv hσ hσ1 i hq).differentiableAt (by simp))
    ((contDiffAt_ballArmPos hσ hσ1 i hq).differentiableAt (by simp))
    (by
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hq)] with p hp
      exact ballArmInv_ballArmPos hσ hσ1 i hp)
    (injective_fderiv_ballArmData hq)

/-- **An arm embeds its half space openly.** -/
theorem isOpenEmbedding_ballArmPos (hσ : 0 < σ) (hσ1 : σ < 1) (i : Fin 3) :
    IsOpenEmbedding fun q : (Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℂ)) =>
      (⟨ballArmPos σ i q, ballArmPos_mem hσ hσ1 i q.2.1⟩ : ballDomain) := by
  have ho : IsOpen (Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℂ)) := isOpen_Ioi.prod isOpen_univ
  have hcont : Continuous fun q : (Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℂ)) =>
      (⟨ballArmPos σ i q, ballArmPos_mem hσ hσ1 i q.2.1⟩ : ballDomain) :=
    (continuous_iff_continuousAt.2 fun q => ContinuousAt.comp'
      (contDiffAt_ballArmPos hσ hσ1 i q.2.1).continuousAt
      continuous_subtype_val.continuousAt).subtype_mk _
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont (fun q q' e => Subtype.ext
    ((ballArmPos_injective_iff hσ hσ1 q.2.1 q'.2.1).1 (congrArg Subtype.val e)).2) fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := hU
  have himage : IsOpen (ballArmPos σ i '' (V ∩ Ioi (0 : ℝ) ×ˢ univ)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    have hq0 : 0 < q.1 := hq.2.1
    have hd := (contDiffAt_ballArmPos hσ hσ1 i hq0).hasStrictFDerivAt (by simp)
    have hsurj : (fderiv ℝ (ballArmPos σ i) q).range = ⊤ :=
      LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ (ballArmPos σ i) q).toLinearMap) (by
          simp [Module.finrank_prod, Complex.finrank_real_complex])).1
        (injective_fderiv_ballArmPos hσ hσ1 i hq0))
    rw [← hd.map_nhds_eq_of_surj hsurj]
    exact image_mem_map ((hV.inter ho).mem_nhds hq)
  refine ⟨_, himage, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq.2⟩, hq.1, Subtype.ext e⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, ⟨hq, q.2⟩, rfl⟩

/-- **Near the rays the positions are those with `l > 1`.** -/
theorem exists_isOpen_centreRay_subset (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ V : Set (ℂ × ℝ), IsOpen V ∧ (∀ X, X ∉ ballDomain → X ∈ V) ∧
      V ∩ ballDomain ⊆ ⋃ i, ballArmPos σ i '' {q | 1 < q.1} := by
  set U : Set (ℂ × ℝ) := {X | 0 < ‖X.1‖ ^ 2 + X.2 ^ 2} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  let S : ℂ × ℝ → ℝ := fun X => √(‖X.1‖ ^ 2 + X.2 ^ 2)
  have hS : ∀ X ∈ U, 0 < S X := fun X hX => Real.sqrt_pos.2 hX
  have hsph : ∀ X ∈ U, (S X)⁻¹ • X ∈ sphereTwo := fun X hX => by
    show ‖((S X)⁻¹ • X).1‖ ^ 2 + ((S X)⁻¹ • X).2 ^ 2 = 1
    have h : S X ^ 2 = ‖X.1‖ ^ 2 + X.2 ^ 2 := Real.sq_sqrt (le_of_lt hX)
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow, sq_abs,
      mul_pow, ← mul_add, ← h, ← mul_pow, inv_mul_cancel₀ (hS X hX).ne', one_pow]
  let N : U → sphereTwo := fun X => ⟨(S X)⁻¹ • (X : ℂ × ℝ), hsph X X.2⟩
  have hSc : Continuous fun X : U => S X := by fun_prop
  have hN : Continuous N :=
    ((hSc.inv₀ fun X : U => (hS X X.2).ne').smul continuous_subtype_val).subtype_mk _
  let W : Fin 3 → Set U := fun i =>
    {X | ballGrowth 1 (S X ^ 2 * discRadius σ i ((N X : sphereTwo) : ℂ × ℝ) ^ 2) < S X ^ 2}
  have hW : ∀ i, IsOpen (W i) := fun i => by
    refine isOpen_lt ?_ (by fun_prop)
    have hg : Continuous fun b : ℝ => ballGrowth 1 b :=
      continuous_iff_continuousAt.2 fun b => ContinuousAt.comp'
        (g := fun p : ℝ × ℝ => ballGrowth p.1 p.2)
        (contDiffAt_ballGrowth (p := (1, b)) zero_le_one).continuousAt
        (continuous_const.prodMk continuous_id).continuousAt
    exact hg.comp ((hSc.pow 2).mul (((continuous_discRadius hσ hσ1 i).comp hN).pow 2))
  refine ⟨Subtype.val '' (⋃ i, W i), hU.isOpenMap_subtype_val _ (isOpen_iUnion hW), fun X hX => ?_,
    ?_⟩
  · simp only [ballDomain, Set.mem_ofPred_eq, not_forall, not_not] at hX
    obtain ⟨i, t, ht, rfl⟩ := hX
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have e : ((t : ℂ) * (bandDirection i : ℂ), (0 : ℝ)) = t • disc σ i 0 := by
      rw [disc_zero]
      simp [Complex.real_smul]
    have hd := disc_mem_sphereTwo hσ hσ1 i (w := 0) (by simp)
    have hsq := sq_norm_smul_sphereTwo t hd
    have key : ∀ X : U, (X : ℂ × ℝ) = t • disc σ i 0 → X ∈ W i := fun X hX => by
      have hSt : S X = t := by
        show √_ = t
        rw [hX, hsq, Real.sqrt_sq ht0.le]
      show ballGrowth 1 (S X ^ 2 * discRadius σ i ((S X)⁻¹ • (X : ℂ × ℝ)) ^ 2) < S X ^ 2
      rw [hSt, hX, inv_smul_smul₀ ht0.ne', discRadius_disc hσ hσ1 i (by simp), norm_zero,
        zero_pow two_ne_zero, mul_zero, ballGrowth, mul_zero, zero_add,
        isBallCutoff_ballCutoff.apply_zero, mul_one]
      have h1 : (1 : ℝ) ≤ t := ht
      norm_num
      nlinarith
    have hXU : t • disc σ i 0 ∈ U := by
      rw [hUdef, Set.mem_ofPred_eq, hsq]
      positivity
    exact ⟨⟨_, hXU⟩, mem_iUnion.2 ⟨i, key _ rfl⟩, e.symm⟩
  · rintro _ ⟨⟨X, hX, rfl⟩, hdom⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hX
    have hS0 := hS X X.2
    have hρ : discRadius σ i (N X : sphereTwo) < 1 := by
      refine lt_of_le_of_ne (discRadius_le_one _ _ _) fun h => ?_
      have hi' : ballGrowth 1 (S X ^ 2 * discRadius σ i (N X : sphereTwo) ^ 2) < S X ^ 2 := hi
      rw [h, one_pow, mul_one, ballGrowth] at hi'
      have h2 := mul_nonneg (div_one_add_mem (l := 1) zero_le_one).1
        (isBallCutoff_ballCutoff.mem_Icc ((1 + 1) ^ 2 * S X ^ 2)).1
      nlinarith [sq_nonneg (S X)]
    set z := discCoord σ i (N X : sphereTwo)
    have hz : ‖z‖ = discRadius σ i (N X : sphereTwo) := norm_discCoord hσ hσ1 (N X).2 hρ
    have hXe : S X • disc σ i z = (X : ℂ × ℝ) := by
      rw [disc_discCoord hσ (N X).2]
      exact smul_inv_smul₀ hS0.ne' _
    have hlt : ballGrowth 1 (S X ^ 2 * ‖z‖ ^ 2) < S X ^ 2 := by rw [hz]; exact hi
    obtain ⟨q, hq, e⟩ := exists_ballArmPos_eq (σ := σ) i hS0 (z := z) (fun h0 => by
      by_contra hle
      exact hdom i (hXe ▸ (smul_mem_centreRay_iff σ hS0 (disc_mem_sphereTwo hσ hσ1 i
        (by simp [h0]))).2 ⟨by rw [h0], not_lt.1 hle⟩)) hlt
    exact mem_iUnion.2 ⟨i, q, hq, e.trans hXe⟩

end CassonGordon

end
