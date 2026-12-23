/-
The pushed face in the quadrant chart.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.FaceCoords

/-!
# The face in the chart

In the disc about a row the pushed face of the twisted child has, in the chart of the pair, the
imaginary coordinates of the face and the real coordinates over them.

## Main results

* `DiscEmbedding.CapModel.faceBox_eq`, `DiscEmbedding.CapModel.faceBand_snd`: the face by its
  radii and angles.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.rowPlumbing_thicken_face`: its places in the chart.
-/

open Set Metric Complex
open scoped Manifold

noncomputable section

namespace DiscEmbedding

open StageHandle

namespace CapModel

variable {n : ℤ}

theorem pushRadius_nonneg {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : 0 ≤ pushRadius s r := by
  unfold pushRadius
  positivity

/-- A push keeps the phase. -/
theorem pushBall_phase (s : ℝ) {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ = 1) :
    pushBall s ((r : ℂ) * z) = (pushRadius s r : ℂ) * z := by
  rw [pushBall, norm_mul, norm_real, Real.norm_of_nonneg hr, hz, mul_one, pushRadius, real_smul]
  push_cast
  ring

/-- The top of the square on the circle. -/
theorem round_one {V : ℝ} (hV : |V| ≤ 1) :
    round (1, V) = I * exp ((-Real.arctan V : ℝ) * I) := by
  obtain ⟨k, hk, h⟩ := exists_round_eq_smul (1, V)
  have hn := norm_round ((1 : ℝ), V)
  have h0 : 0 < Real.sqrt (1 + V ^ 2) := by positivity
  have hnorm : ‖(⟨V, 1⟩ : ℂ)‖ = Real.sqrt (1 + V ^ 2) := by
    rw [norm_def, normSq_apply]
    ring_nf
  rw [h, norm_smul, Real.norm_of_nonneg hk, hnorm,
    show ‖((1 : ℝ), V)‖ = 1 by simp [Prod.norm_def, hV]] at hn
  have hk' : k = 1 / Real.sqrt (1 + V ^ 2) := by
    rw [eq_div_iff h0.ne']
    exact hn
  rw [h, hk']
  apply Complex.ext <;>
    simp only [mul_re, mul_im, I_re, I_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.sin_neg,
      Real.cos_neg, smul_re, smul_im, Real.sin_arctan, Real.cos_arctan, smul_eq_mul] <;>
    ring

theorem boxRadius_sq (Y : ℝ) :
    boxRadius Y ^ 2 = orbitSq (Y * (1 - boxWidth ^ 2), (boxWidth : ℂ)) :=
  Real.sq_sqrt (orbitSq_bounds _).1

theorem boxRadius_sq_sub (Y : ℝ) :
    boxRadius Y ^ 2 - Y * (1 - boxWidth ^ 2) = boxRadius (-Y) ^ 2 := by
  rw [boxRadius_sq, boxRadius_sq]
  simp only [orbitSq, neg_mul, neg_sq]
  ring

/-- **The face in the box by its radii and angles.** -/
theorem faceBox_eq (hn : n = 1 ∨ n = -1) (Y : ℝ) {v : ℝ × ℝ} (hv : |v.2| ≤ 1) :
    faceBox n Y v =
      ((boxRadius Y : ℂ) * exp (((Real.arctan (4 * v.1) + n * Real.arctan
          ((1 - boxWeight Y) * boxRadius (-Y) * Real.sin (Real.arctan v.2) /
            (boxWeight Y * boxRadius Y +
              (1 - boxWeight Y) * boxRadius (-Y) * Real.cos (Real.arctan v.2))) : ℝ) : ℂ) * I),
        -((boxRadius (-Y) : ℂ) * exp (((n * Real.arctan (4 * v.1) - Real.arctan v.2 + Real.arctan
          ((1 - boxWeight Y) * boxRadius (-Y) * Real.sin (Real.arctan v.2) /
            (boxWeight Y * boxRadius Y +
              (1 - boxWeight Y) * boxRadius (-Y) * Real.cos (Real.arctan v.2))) : ℝ) : ℂ) * I))) := by
  obtain ⟨hμ0, hμ1⟩ := boxWeight_mem Y
  set μ := boxWeight Y with hμ
  set P := boxRadius Y with hP
  set Q := boxRadius (-Y) with hQ
  have hP0 : 0 < P := boxRadius_pos Y
  have hQ0 : 0 < Q := boxRadius_pos (-Y)
  have hPQ : P * Q = boxWidth := boxRadius_mul_neg Y
  set ψ := Real.arctan v.2 with hψ
  have hc : 0 < Real.cos ψ := Real.cos_arctan_pos _
  set φ := Real.arctan (4 * v.1)
  set Z := μ * P + (1 - μ) * Q * Real.cos ψ with hZ
  set S := (1 - μ) * Q * Real.sin ψ
  set L := Real.arctan (S / Z) with hL
  have hn2 : (n : ℝ) * n = 1 := by rcases hn with rfl | rfl <;> norm_num
  have hnv : |(n : ℝ) * v.2| ≤ 1 := by rcases hn with rfl | rfl <;> simpa using hv
  have hZ0 : 0 < Z := by
    rcases hμ0.eq_or_lt with e | e
    · simp only [hZ, ← e]
      nlinarith [mul_pos hQ0 hc]
    · nlinarith [mul_pos e hP0, mul_nonneg (mul_nonneg (sub_nonneg.2 hμ1) hQ0.le) hc.le]
  have hnψ : Real.arctan ((n : ℝ) * v.2) = n * ψ := by
    rcases hn with rfl | rfl <;> simp [hψ, Real.arctan_neg]
  have hsn : Real.sin (n * ψ) = n * Real.sin ψ ∧ Real.cos (n * ψ) = Real.cos ψ := by
    rcases hn with rfl | rfl <;> simp
  -- the fibre
  have hf : boxFibre (1, (n : ℝ) * v.2) =
      ((P * Q : ℝ) : ℂ) * exp ((-(n * ψ) : ℝ) * I) := by
    rw [boxFibre, round_one hnv, hnψ, hPQ, real_smul, ← mul_assoc (-I), neg_mul, I_mul_I, neg_neg,
      one_mul]
  have hfn : ‖boxFibre (1, (n : ℝ) * v.2)‖ = boxWidth := by
    rw [norm_boxFibre, show ‖((1 : ℝ), (n : ℝ) * v.2)‖ = 1 by
      rw [Prod.norm_def, norm_one, Real.norm_eq_abs]; exact max_eq_left hnv, mul_one]
  set w := boxFibre (1, (n : ℝ) * v.2) with hw
  have hsq : orbitSq (boxOrbit Y (1, (n : ℝ) * v.2)) = P ^ 2 := by
    rw [hP, boxRadius_sq]
    simp only [orbitSq, boxOrbit, hfn, ← hw, norm_real, Real.norm_of_nonneg boxWidth_pos.le]
  have hsq' : orbitSq (boxOrbit Y (1, (n : ℝ) * v.2)) -
      (boxOrbit Y (1, (n : ℝ) * v.2)).1 = Q ^ 2 := by
    rw [hsq]
    simp only [boxOrbit, hfn, ← hw]
    exact boxRadius_sq_sub Y
  have hwre : w.re = P * Q * Real.cos ψ ∧ w.im = -(P * Q * (n * Real.sin ψ)) := by
    rw [hf]
    constructor <;>
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        Real.sin_neg, Real.cos_neg, hsn.1, hsn.2] <;> ring
  set N := Real.sqrt (Z ^ 2 + S ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hnorm : Real.sqrt (orbitNorm μ (1 - μ) (boxOrbit Y (1, (n : ℝ) * v.2))) = N := by
    rw [orbitNorm, hsq', hsq, show (boxOrbit Y (1, (n : ℝ) * v.2)).2.re = w.re from rfl, hwre.1,
      hN]
    congr 1
    simp only [Z, S]
    linear_combination ((1 - μ) ^ 2 * Q ^ 2) * (Real.sin_sq_add_cos_sq ψ).symm
  have hcs : Real.cos L = Z / N ∧ Real.sin L = S / N := by
    have h1 : Real.sqrt (1 + (S / Z) ^ 2) = N / Z := by
      rw [show 1 + (S / Z) ^ 2 = (Z ^ 2 + S ^ 2) / Z ^ 2 by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_sq hZ0.le]
    constructor
    · rw [hL, Real.cos_arctan, h1, one_div_div]
    · rw [hL, Real.sin_arctan, h1]
      field_simp
  have hp1 : (boxPoint Y (1, (n : ℝ) * v.2)).1 = (P : ℂ) * exp ((-(n * L) : ℝ) * I) := by
    simp only [boxPoint, orbitLift, hnorm, ← hμ, hsq, real_smul]
    rw [show (boxOrbit Y (1, (n : ℝ) * v.2)).2 = w from rfl]
    apply Complex.ext <;>
      simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, hwre.1, hwre.2, Real.sin_neg, Real.cos_neg]
    · rcases hn with rfl | rfl <;>
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, hcs.1, Z] <;>
        field_simp <;> ring
    · rcases hn with rfl | rfl <;>
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg, Real.sin_neg, hcs.2, S] <;>
        field_simp <;> ring
  have hp2 : (boxPoint Y (1, (n : ℝ) * v.2)).2 = (Q : ℂ) * exp ((n * ψ - n * L : ℝ) * I) := by
    simp only [boxPoint, orbitLift, hnorm, ← hμ, hsq', real_smul]
    rw [show (boxOrbit Y (1, (n : ℝ) * v.2)).2 = w from rfl]
    have h2 := Real.sin_sq_add_cos_sq ψ
    apply Complex.ext <;>
      simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, conj_re, conj_im,
        exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, hwre.1, hwre.2, Real.cos_sub, Real.sin_sub,
        hsn.1, hsn.2]
    · rcases hn with rfl | rfl <;>
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg, Real.cos_neg,
          Real.sin_neg, hcs.1, hcs.2, Z, S] <;>
        field_simp <;> linear_combination ((1 - μ) * Q ^ 2) * h2.symm
    · rcases hn with rfl | rfl <;>
        simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, neg_neg, Real.cos_neg,
          Real.sin_neg, hcs.1, hcs.2, Z, S] <;>
        field_simp <;> ring
  have hconj : ∀ r t : ℝ, (starRingEnd ℂ) ((r : ℂ) * exp ((t : ℂ) * I)) =
      (r : ℂ) * exp (((-t : ℝ) : ℂ) * I) := fun r t => by
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
    push_cast
    ring_nf
  have hmul : ∀ r s t : ℝ, exp ((s : ℂ) * I) * ((r : ℂ) * exp ((t : ℂ) * I)) =
      (r : ℂ) * exp (((s + t : ℝ) : ℂ) * I) := fun r s t => by
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  have hr : ∀ r {s t : ℝ}, s = t →
      (r : ℂ) * exp ((s : ℂ) * I) = (r : ℂ) * exp ((t : ℂ) * I) := fun r _ _ e => by rw [e]
  rw [faceBox, hp1, hp2, hmul, hmul, boxTurn, hconj]
  rcases hn with rfl | rfl
  · simp only [if_true, hconj]
    refine Prod.ext (hr _ ?_) (congrArg Neg.neg (hr _ ?_)) <;> push_cast <;> ring
  · simp only [show ((-1 : ℤ) = 1) = False by norm_num, if_false]
    refine Prod.ext (hr _ ?_) (congrArg Neg.neg (hr _ ?_)) <;> push_cast <;> ring

/-- **The fibre of the face on the band.** -/
theorem faceBand_snd (n : ℤ) (l : ℝ) {v : ℝ × ℝ} (hv : |v.2| ≤ 1) :
    (faceBand n l v).2 = (bandScale l : ℂ) * exp (((Real.pi -
      Real.pi * Real.smoothTransition (l + 1 / 2) -
      ((1 - 2 * Real.smoothTransition (l + 1 / 2)) * n * -Real.arctan (4 * v.1) +
        Real.arctan v.2) : ℝ) : ℂ) * I) := by
  simp only [faceBand, bandMap, bandTurn, round_one hv, real_smul]
  congr 1
  have hI : ∀ z : ℂ, I * exp z = exp ((Real.pi : ℂ) / 2 * I + z) := fun z => by
    rw [exp_add, exp_pi_div_two_mul_I]
  rw [hI, ← exp_add]
  congr 1
  push_cast
  ring

theorem bandLevel_of_pos {a : ℝ} (h : Real.arctan 4 < a) (hπ : a ≤ Real.pi) :
    bandLevel a ∈ Ioc (-3 : ℝ) 0 := by
  have h4 := arctan_four_pos
  have hd : 0 < Real.pi - Real.arctan 4 := by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  rw [bandLevel, if_pos (h4.trans h)]
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith

theorem bandLevel_of_neg {a : ℝ} (h : a < -Real.arctan 4) (hπ : -Real.pi ≤ a) :
    bandLevel a ∈ Ico (0 : ℝ) 3 := by
  have h4 := arctan_four_pos
  have hd : 0 < Real.pi - Real.arctan 4 := by linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  rw [bandLevel, if_neg (by linarith)]
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

theorem bandPlace_le {l φ : ℝ} (h : -3 ≤ l) (h' : l ≤ 0) : bandPlace l φ ≤ 2 * l / 3 := by
  have := mul_le_mul_of_nonneg_left (radial_le_straight (φ := φ) h h')
    (sub_nonneg.2 (bandShift_mem l).2)
  simp only [bandPlace]
  linarith

/-- Along the band the turn of the row follows the half turn of the fibres. -/
theorem turnPhase_rowCoord {t L e l φ : ℝ} (ht : 0 < t) (he : 0 < e) (h6 : 6 * e ≤ t)
    (hL : 16 * t ≤ L) (hl : l ∈ Icc (-3 : ℝ) 3) :
    turnPhase (rowCoord t L e (bandPoint l φ).re / t) =
      exp ((-(Real.pi * Real.smoothTransition (l + 1 / 2)) : ℝ) * I) := by
  have hm := (strictMono_rowCoord he h6 hL).monotone
  have hmid : |l| ≤ 1 / 2 → (bandPoint l φ).re = 2 * l / 3 := fun h => by
    obtain ⟨l1, l2⟩ := abs_le.1 h
    have hs : ∀ {x : ℝ}, -(1 / 2) ≤ x → bandShift x = 1 := fun hx =>
      Real.smoothTransition.one_of_one_le (by linarith)
    simp only [bandPoint]
    split_ifs with h0
    · rw [bandPlace, hs l1]; ring
    · rw [bandPlace, hs (by linarith)]; ring
  rcases le_or_gt |l| (1 / 2) with h | h
  · obtain ⟨l1, l2⟩ := abs_le.1 h
    rw [hmid h, rowCoord_middle (abs_le.2 ⟨by linarith, by linarith⟩), turnPhase, cornerTurn]
    congr 4
    field_simp
    ring_nf
  · rcases lt_abs.1 h with h1 | h1
    · have hx : 1 / 3 ≤ (bandPoint l φ).re := by
        simp only [bandPoint, if_neg (not_le.2 (show 0 < l by linarith))]
        linarith [bandPlace_le (φ := φ) (show -3 ≤ -l by linarith [hl.2]) (by linarith)]
      have := hm hx
      rw [rowCoord_middle (y := 1 / 3) (by norm_num)] at this
      rw [turnPhase_of_ge ((le_div_iff₀ ht).2 (by linarith)),
        Real.smoothTransition.one_of_one_le (by linarith), mul_one, ofReal_neg, neg_mul, exp_neg,
        exp_pi_mul_I]
      norm_num
    · have hx : (bandPoint l φ).re ≤ -(1 / 3) := by
        simp only [bandPoint, if_pos (show l ≤ 0 by linarith)]
        linarith [bandPlace_le (φ := φ) hl.1 (by linarith)]
      have := hm hx
      rw [rowCoord_middle (y := -(1 / 3)) (by norm_num)] at this
      rw [turnPhase_of_le ((div_le_iff₀ ht).2 (by linarith)),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp

theorem sqrt_sq_sub_sin {r α : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ Real.cos α) :
    Real.sqrt (r ^ 2 - (r * Real.sin α) ^ 2) = r * Real.cos α := by
  rw [show r ^ 2 - (r * Real.sin α) ^ 2 = (r * Real.cos α) ^ 2 by
    linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq α).symm, Real.sqrt_sq (by positivity)]

end CapModel

open CapModel

namespace PlumbedDiscs.CornerPlan

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)} {e s a : ℝ} {b : ℂ}

theorem rowSense_signValue (b r : Bool) :
    ((rowSense b r : ℤ) : ℝ) = -(signValue b * if r then 1 else -1) := by
  cases b <;> cases r <;> simp [rowSense, signValue]

/-- **The pushed face in the chart.** -/
theorem rowPlumbing_thicken_face (he : 0 < e) (h6 : 6 * e ≤ P.scale) (h : pq ∈ C.pairs) (r : Bool)
    (hs : s ∈ Ico (0 : ℝ) 1) (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : ‖b‖ ≤ 1)
    (h1 : 0 ≤ Real.cos (faceAngles (rowSense (C.sign pq) r) a
      (faceSquare (rowSense (C.sign pq) r) (loopPoint a) b)).1)
    (h2 : 0 ≤ Real.cos (faceAngles (rowSense (C.sign pq) r) a
      (faceSquare (rowSense (C.sign pq) r) (loopPoint a) b)).2) :
    P.rowPlumbing pq e r (thicken s (kinkPlace (rowSense (C.sign pq) r)
        (kinkCore (rowSense (C.sign pq) r) (loopPoint a, b)))) =
      P.quadrant pq (loopFront P.scale P.len e s a (faceFibre (rowSense (C.sign pq) r) s a
          (faceSquare (rowSense (C.sign pq) r) (loopPoint a) b)),
        chartFibre r (e • faceFibre (rowSense (C.sign pq) r) s a
          (faceSquare (rowSense (C.sign pq) r) (loopPoint a) b))) := by
  have hnr := rowSense_signValue (C.sign pq) r
  set n := rowSense (C.sign pq) r with hndef
  have hn : n = 1 ∨ n = -1 := rowSense_eq _ _
  obtain ⟨-, hv⟩ := abs_faceSquare_le n (loopPoint a) hb
  set v := faceSquare n (loopPoint a) b
  obtain ⟨ht, htr, hlen⟩ := P.scale_pos
  have h4 := arctan_four_pos
  rcases le_or_gt |a| (Real.arctan 4) with hbox | hband
  · -- in the box
    rw [kinkPlace_face_box hn hbox hb]
    obtain ⟨a1, a2⟩ := abs_le.1 hbox
    set Y := a / Real.arctan 4
    have hY : |Y| ≤ 1 := by
      rw [abs_div, abs_of_pos h4]
      exact div_le_one_of_le₀ hbox h4.le
    set α₁ := (faceAngles n a v).1 with hα₁
    set α₂ := (faceAngles n a v).2 with hα₂
    have hk : loopBends a = (1, 1) := by
      rw [loopBends, if_neg (not_lt.2 a1), if_neg (not_lt.2 a2)]
    have hrad : loopRadii s a =
        (pushRadius s (boxRadius Y), pushRadius s (boxRadius (-Y))) := by
      rw [loopRadii, if_pos hbox]
    have hface : faceBox n Y v = ((boxRadius Y : ℂ) * exp (((-α₁ : ℝ) : ℂ) * I),
        -((boxRadius (-Y) : ℂ) * exp (((-α₂ : ℝ) : ℂ) * I))) := by
      rw [faceBox_eq hn Y hv, hα₁, hα₂]
      simp only [faceAngles, hk, loopLag, if_pos hbox]
      rw [Prod.mk.injEq]
      constructor <;> congr 4 <;> (simp only [Y]; ring_nf)
    obtain ⟨m1, m2⟩ : boxRadius Y ≤ 1 ∧ boxRadius (-Y) ≤ 1 :=
      ⟨(boxRadius_mem hY).2, (boxRadius_mem (by rwa [abs_neg])).2⟩
    have n1 : ‖(boxRadius Y : ℂ) * exp (((-α₁ : ℝ) : ℂ) * I)‖ ≤ 1 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (boxRadius_pos _).le, norm_exp_ofReal_mul_I,
        mul_one]
      exact m1
    have n2 : ‖-((boxRadius (-Y) : ℂ) * exp (((-α₂ : ℝ) : ℂ) * I))‖ ≤ 1 := by
      rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg (boxRadius_pos _).le,
        norm_exp_ofReal_mul_I, mul_one]
      exact m2
    rw [hface, thicken_boxPlace s (a := (_, _)) n1]
    set p1 := pushBall s ((boxRadius Y : ℂ) * exp (((-α₁ : ℝ) : ℂ) * I)) with hp1
    set p2 := pushBall s (-((boxRadius (-Y) : ℂ) * exp (((-α₂ : ℝ) : ℂ) * I))) with hp2
    have q1 := norm_pushBall_le_one hs n1
    have q2 := norm_pushBall_le_one hs n2
    rw [← P.quadrant_rowChart he h6 r h (mem_domain_boxPlace (a := (p1, p2)) q1 q2)]
    have e1 : p1 = (pushRadius s (boxRadius Y) : ℂ) * exp (((-α₁ : ℝ) : ℂ) * I) :=
      pushBall_phase s (boxRadius_pos _).le (norm_exp_ofReal_mul_I _)
    have e2 : p2 = -((pushRadius s (boxRadius (-Y)) : ℂ) * exp (((-α₂ : ℝ) : ℂ) * I)) := by
      rw [hp2, ← mul_neg, pushBall_phase s (boxRadius_pos _).le
        (by rw [norm_neg, norm_exp_ofReal_mul_I]), mul_neg]
    have hl : (boxPlace (p1, p2)).1.re ≤ -3 := by
      simp only [boxPlace, add_re, neg_re, re_ofNat]
      linarith [(re_le_norm p1).trans q1]
    rw [rowChart, if_pos (by linarith), P.rowFibre_left he r h6 hl, rowCoord_of_le (by linarith)]
    simp only [loopFront, if_neg (not_lt.2 a1), if_neg (not_lt.2 a2), faceFibre, hrad,
      ← hα₁, ← hα₂, neg_sq]
    rw [sqrt_sq_sub_sin (pushRadius_nonneg hs.1 (boxRadius_pos _).le) h1,
      sqrt_sq_sub_sin (pushRadius_nonneg hs.1 (boxRadius_pos _).le) h2]
    congr 2 <;> cases r <;>
      simp only [boxPlace, chartFibre, sheetFlip, e1, e2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Bool.false_eq_true, if_false, if_true, Prod.mk.injEq, Complex.ext_iff, add_re, add_im, neg_re,
        neg_im, re_ofNat, im_ofNat, conj_re, conj_im, smul_re, smul_im, mul_re, mul_im, ofReal_re,
        ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg] <;>
      constructor <;> ring
  -- on the band
  have hπ : |a| ≤ Real.pi := abs_le.2 ha
  rw [kinkPlace_face_band hn hband hπ hb]
  set l := bandLevel a with hldef
  have hl : l ∈ Icc (-3 : ℝ) 3 := by
    rcases lt_abs.1 hband with h0 | h0
    · obtain ⟨g1, g2⟩ := bandLevel_of_pos h0 ha.2
      exact ⟨g1.le, by linarith⟩
    · obtain ⟨g1, g2⟩ := bandLevel_of_neg (a := a) (by linarith) ha.1
      exact ⟨by linarith, g2.le⟩
  set φ := -Real.arctan (4 * v.1) with hφ
  have hcφ : 0 ≤ Real.cos φ := by rw [hφ, Real.cos_neg]; exact (Real.cos_arctan_pos _).le
  set S := Real.smoothTransition (l + 1 / 2) with hS
  set ω := (1 - 2 * S) * n * φ + Real.arctan v.2 with hω
  set R := pushRadius s (bandScale l) with hR
  have hR0 : 0 ≤ R := pushRadius_nonneg hs.1 (bandScale_pos hl).le
  set θ := Real.pi - Real.pi * S - ω with hθ
  have hsnd : (faceBand n l v).2 = (bandScale l : ℂ) * exp ((θ : ℂ) * I) := by
    rw [faceBand_snd n l hv]
  have hth : thicken s (faceBand n l v) = (bandPoint l φ, (R : ℂ) * exp ((θ : ℂ) * I)) := by
    simp only [thicken]
    rw [hsnd, pushBall_phase s (bandScale_pos hl).le (norm_exp_ofReal_mul_I _),
      show (faceBand n l v).1 = bandPoint l φ from rfl,
      pushDisc_of_far s (one_le_norm_bandPoint hl hcφ).1 (norm_four_sub_bandPoint hl hcφ).1]
  have hdom : (bandPoint l φ, (R : ℂ) * exp ((θ : ℂ) * I)) ∈
      closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
    rw [← hth]
    refine mapsTo_thicken hs ⟨mem_closedBall_zero_iff.2 (norm_bandPoint_le hl hcφ),
      mem_closedBall_zero_iff.2 ((norm_bandMap_snd_le hl ?_).trans (by norm_num [boxWidth]))⟩
    rw [norm_round]
    exact max_le (by simp) hv
  rw [hth, ← P.quadrant_rowChart he h6 r h hdom]
  set z : ℂ × ℂ := (bandPoint l φ, (R : ℂ) * exp ((θ : ℂ) * I)) with hz
  have hturn : turnPhase (rowCoord P.scale P.len e z.1.re / P.scale) =
      exp ((-(Real.pi * S) : ℝ) * I) := turnPhase_rowCoord ht he h6 hlen.le hl
  obtain ⟨wre, wim⟩ : (P.rowFibre e r z).re = -(e * (R * Real.cos ω)) ∧
      (P.rowFibre e r z).im = if r then e * (R * Real.sin ω) else -(e * (R * Real.sin ω)) := by
    cases r
    · have : P.rowFibre e false z = ((e * R : ℝ) : ℂ) * exp (((ω - Real.pi : ℝ) : ℂ) * I) := by
        rw [rowFibre, rowTwist, hturn]
        simp only [Bool.false_eq_true, if_false, sheetFlip, real_smul, hz, map_mul, conj_ofReal,
          ← exp_conj, conj_I]
        rw [← exp_neg, sq, ← exp_add, ofReal_mul, hθ,
          show ∀ A B C D E : ℂ, A * (B * (C * (D * E))) = B * D * (A * C * E) from
            fun A B C D E => by ring, ← exp_add, ← exp_add]
        congr 2
        push_cast
        ring
      rw [this]
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        Real.cos_sub_pi, Real.sin_sub_pi, Bool.false_eq_true, if_false]
      constructor <;> ring
    · have : P.rowFibre e true z = ((e * R : ℝ) : ℂ) * exp (((Real.pi - ω : ℝ) : ℂ) * I) := by
        rw [rowFibre, rowTwist, hturn]
        simp only [if_true, sheetFlip, real_smul, hz, one_mul]
        rw [← exp_neg, ofReal_mul, hθ,
          show ∀ A B D E : ℂ, A * (B * (D * E)) = B * D * (A * E) from
            fun A B D E => by ring, ← exp_add]
        congr 2
        push_cast
        ring
      rw [this]
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        Real.cos_pi_sub, Real.sin_pi_sub, if_true]
      constructor <;> ring
  have hn2 : (n : ℝ) * n = 1 := by rcases hn with e' | e' <;> simp [e']
  rcases lt_abs.1 hband with h0 | h0
  · -- the left half
    have hl0 : l ≤ 0 := (bandLevel_of_pos h0 ha.2).2
    have habs : -|l| = l := by rw [abs_of_nonpos hl0, neg_neg]
    have hre : z.1.re = bandPlace l φ := by simp [hz, bandPoint, hl0]
    have hre0 : z.1.re ≤ 0 := by
      rw [hre]
      linarith [bandPlace_le (φ := φ) hl.1 hl0]
    have hα : faceAngles n a v = (φ, ω) := by
      simp only [faceAngles, loopBends, loopLag, if_neg (show ¬a < -Real.arctan 4 by linarith),
        if_pos h0, if_neg (not_le.2 hband), if_pos (h4.trans h0), ← hldef, hω, hφ, hS]
      refine Prod.ext ?_ ?_ <;> simp only <;> ring
    have hrad : loopRadii s a = (bandGrowth l, R) := by
      rw [loopRadii, if_neg (not_le.2 hband), if_pos (h4.trans h0), ← hldef, habs]
    simp only [hα] at h1 h2
    simp only [loopFront, faceFibre, if_pos h0, if_neg (show ¬a < -Real.arctan 4 by linarith),
      hrad, hα, ← hldef, habs, neg_sq]
    rw [sqrt_sq_sub_sin (by linarith [one_le_bandRadius hl.1, (bandGrowth_mem hl.1 hl0).1]) h1,
      sqrt_sq_sub_sin hR0 h2, rowChart, if_pos hre0, wre, wim, neg_neg]
    congr 2
    · rw [hre]
      rfl
    · cases r <;> simp [chartFibre, hz, bandPoint, habs]
  -- the right half
  have h0' : a < -Real.arctan 4 := by linarith
  obtain ⟨hl0, -⟩ := bandLevel_of_neg h0' ha.1
  rw [← hldef] at hl0
  have habs : -|l| = -l := by rw [abs_of_nonneg hl0]
  set σ := signValue (C.sign pq) with hσ
  have hα : faceAngles n a v = (-(n * ω), n * φ) := by
    simp only [faceAngles, loopBends, loopLag, if_pos h0',
      if_neg (show ¬Real.arctan 4 < a by linarith), if_neg (not_le.2 hband),
      if_neg (show ¬0 < a by linarith), ← hldef, hω, hφ, hS]
    refine Prod.ext ?_ ?_
    · simp only
      linear_combination ((1 - 2 * S) * -Real.arctan (4 * v.1)) * hn2
    · simp only; ring
  have hrad : loopRadii s a = (R, bandGrowth (-l)) := by
    rw [loopRadii, if_neg (not_le.2 hband), if_neg (by linarith), ← hldef, habs]
  simp only [hα] at h1 h2
  simp only [loopFront, faceFibre, if_neg (show ¬Real.arctan 4 < a by linarith), if_pos h0',
    hrad, hα, ← hldef, habs, neg_sq]
  rw [sqrt_sq_sub_sin hR0 h1, sqrt_sq_sub_sin
    (by linarith [one_le_bandRadius (show -3 ≤ -l by linarith [hl.2]),
      (bandGrowth_mem (show -3 ≤ -l by linarith [hl.2]) (by linarith)).1]) h2]
  have hcω : Real.cos (-(n * ω)) = Real.cos ω ∧ Real.sin (-(n * ω)) = -(n * Real.sin ω) := by
    rcases hn with e' | e' <;> simp [e']
  have hcn : Real.cos (n * φ) = Real.cos φ ∧ Real.sin (n * φ) = n * Real.sin φ := by
    rcases hn with e' | e' <;> simp [e']
  have hre : -bandRe (-l) (bandGrowth (-l) * Real.cos (n * φ)) = z.1.re := by
    rw [hcn.1]
    simp only [hz, bandPoint]
    split_ifs with hle
    · simp [show l = 0 from le_antisymm hle hl0, bandRe, bandPlace_zero, show bandShift 0 = 1 from
        Real.smoothTransition.one_of_one_le (by norm_num)]
    · rfl
  rw [hre, hcω.1, hcω.2, hcn.2]
  rcases hl0.eq_or_lt with hle | hlt
  · -- the middle
    have hre0 : z.1.re = 0 := by simp [hz, bandPoint, ← hle, bandPlace_zero]
    rw [rowChart, if_pos hre0.le, wre, wim, hre0, rowCoord_zero, neg_neg]
    have hc : e * (R * Real.cos ω) ≤ P.scale := by
      have h3 := (abs_re_le_norm z.2).trans (mem_closedBall_zero_iff.1 hdom.2)
      have : e * (R * Real.cos ω) ≤ e * R :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hR0 (Real.cos_le_one _)) he.le
      have hR1 : R ≤ 1 := by
        have := mem_closedBall_zero_iff.1 hdom.2
        rwa [norm_mul, norm_real, Real.norm_of_nonneg hR0, norm_exp_ofReal_mul_I, mul_one] at this
      nlinarith
    refine P.quadrant_glue (by dsimp only; linarith) h ?_ ⟨by simp [middle], by simp [middle],
      rfl, ?_⟩
    · simp only [abs_mul, abs_of_pos he]
      exact (mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (norm_bandPoint_le hl hcφ))
        he.le).trans (by linarith)
    · cases r <;> simp [chartFibre, hz, bandPoint, ← hle, hnr, ← hσ, Complex.ext_iff] <;> ring_nf <;>
        simp
  · have hlt' : 0 < z.1.re := by
      simp only [hz, bandPoint, if_neg (not_le.2 hlt)]
      linarith [bandPlace_le (φ := φ) (show -3 ≤ -l by linarith [hl.2]) (by linarith)]
    rw [rowChart, if_neg (not_le.2 hlt'), wre, wim, neg_neg]
    congr 2
    cases r <;> simp [chartFibre, hz, bandPoint, habs, hnr, ← hσ, Complex.ext_iff] <;> ring_nf <;>
      simp

end PlumbedDiscs.CornerPlan

end DiscEmbedding
