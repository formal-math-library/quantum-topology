/-
Curves over the halves of the bands of a graph, glued to a family of links.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeAtlas
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.StageCurve
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Matched

/-!
# Two halves of a band as one closed curve

An angle runs from one leg of a turn to the other while the time runs from `0` to `1/2`, and near
the two ends the coordinate along the band is affine in the time.  For each position two curves
over such angles, one at each end of its band, make one periodic curve, which is smooth when the
two curves agree around the joins.  A family of curves of the nodes that stay in the thin half
pieces, are the legs near the middles of the bands and do not meet thus gives, through the maps
of the nodes, an isotopy of links.

## Main definitions

* `GraphLink.endTurn`, `GraphLink.runTurn`: the angle at a time, and the angle at a place in the
  direction of the band.
* `GraphLink.glueCurve`: the periodic curve.
* `GraphLink.IsHalfFamily`, `GraphLink.halfCurve`: the curves of the nodes, and their images.

## Main results

* `GraphLink.leg_runTurn`, `GraphLink.leg_runTurn_half`: the leg at both ends.
* `GraphLink.glueCurve_eq`: the formula on each half and around the joins.
* `GraphLink.contDiff_glueCurve`, `GraphLink.range_glueCurve`: the glued curve.
* `GraphLink.isHalfFamily_stageCurve`: the moving halves are such curves.
* `GraphLink.IsHalfFamily.exists_link`, `GraphLink.IsHalfFamily.isIsotopicMatching`: the links and
  their isotopy.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Real

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Clasper (slotRot slotRotInv slotRotInv_slotRot stdFlip)
open Clasper.Polar (polarPoint)

variable {N d : ℕ}

/-! ### The angle -/

/-- The cotangent of the angle at a time near the start. -/
def endCot (s : ℝ) : ℝ := (13 - 5 * s) / 8

/-- The tangent of half the angle less `π` at a time near the start, cut off before `3/8`. -/
def endHalfTan (s : ℝ) : ℝ :=
  Real.smoothTransition (3 / 2 - 4 * s) * -(endCot s + √(1 + endCot s ^ 2))

/-- The angle at the time `s`: it increases from one leg of a turn at `0` to the other at
`1/2`. -/
def endTurn (s : ℝ) : ℝ := π + 2 * Real.arctan (endHalfTan s - endHalfTan (1 / 2 - s))

/-- The angle at the time `s` at the place `a`, in the direction in which the band runs. -/
def runTurn (fw : Fin d → Bool) (a : Fin d × Fin 3) (s : ℝ) : ℝ :=
  if 0 < dirSign (fw a.1) * lineSign a.2 then 2 * π - endTurn s else endTurn s

theorem endTurn_half_sub (s : ℝ) : endTurn (1 / 2 - s) = 2 * π - endTurn s := by
  rw [endTurn, endTurn, sub_sub_cancel, ← neg_sub (endHalfTan s), Real.arctan_neg]
  ring

theorem endTurn_mem (s : ℝ) : endTurn s ∈ Ioo 0 (2 * π) := by
  have h1 := Real.neg_pi_div_two_lt_arctan (endHalfTan s - endHalfTan (1 / 2 - s))
  have h2 := Real.arctan_lt_pi_div_two (endHalfTan s - endHalfTan (1 / 2 - s))
  constructor <;> simp only [endTurn] <;> linarith

theorem abs_endCot_lt (s : ℝ) : |endCot s| < √(1 + endCot s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

theorem contDiff_endHalfTan : ContDiff ℝ ∞ endHalfTan := by
  have hc : ContDiff ℝ ∞ endCot := (contDiff_const.sub (contDiff_const.mul contDiff_id)).div_const _
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (hc.add ((contDiff_const.add (hc.pow 2)).sqrt fun s => by positivity)).neg

theorem contDiff_endTurn : ContDiff ℝ ∞ endTurn :=
  contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp
    (contDiff_endHalfTan.sub (contDiff_endHalfTan.comp (contDiff_const.sub contDiff_id)))))

/-- The derivative of `endHalfTan` is nonnegative, and positive before `3/8`. -/
theorem deriv_endHalfTan (s : ℝ) :
    0 ≤ deriv endHalfTan s ∧ (s < 3 / 8 → 0 < deriv endHalfTan s) := by
  set w : ℝ → ℝ := fun x => Real.smoothTransition (3 / 2 - 4 * x)
  have hw : DifferentiableAt ℝ w s := (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) s
  have hw' : deriv w s ≤ 0 := Antitone.deriv_nonpos fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  set R := √(1 + endCot s ^ 2)
  have hR : 0 < R := by positivity
  have hc : HasDerivAt endCot (-(5 / 8)) s :=
    ((((hasDerivAt_id' s).const_mul (5 : ℝ)).const_sub 13).div_const 8).congr_deriv (by ring)
  have hd : HasDerivAt endHalfTan (deriv w s * -(endCot s + R) +
      w s * -(-(5 / 8) + (endCot s * -(5 / 8)) / R)) s := by
    refine (hw.hasDerivAt.mul ((hc.add ?_).neg))
    have := ((hc.fun_pow 2).const_add 1).sqrt (show 1 + endCot s ^ 2 ≠ 0 by positivity)
    exact this.congr_deriv (by push_cast; field_simp; ring)
  have habs := abs_lt.1 (abs_endCot_lt s)
  have h1 : 0 < 5 / 8 + endCot s * (5 / 8) / R := by
    have : 5 / 8 + endCot s * (5 / 8) / R = 5 / 8 * (R + endCot s) / R := by field_simp
    rw [this]
    exact div_pos (mul_pos (by norm_num) (by linarith)) hR
  have h2 : 0 ≤ deriv w s * -(endCot s + R) := mul_nonneg_of_nonpos_of_nonpos hw' (by linarith)
  have h3 : -(-(5 / 8) + (endCot s * -(5 / 8)) / R) = 5 / 8 + endCot s * (5 / 8) / R := by ring
  rw [hd.deriv, h3]
  refine ⟨add_nonneg h2 (mul_nonneg (Real.smoothTransition.nonneg _) h1.le), fun h => ?_⟩
  exact add_pos_of_nonneg_of_pos h2
    (mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) h1)

theorem deriv_endTurn_pos (s : ℝ) : 0 < deriv endTurn s := by
  have hg : ∀ x, HasDerivAt endHalfTan (deriv endHalfTan x) x := fun x =>
    (contDiff_endHalfTan.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x).hasDerivAt
  have hz := (hg s).sub ((hg (1 / 2 - s)).comp s ((hasDerivAt_id' s).const_sub (1 / 2)))
  have hd : HasDerivAt endTurn (2 * (1 / (1 + (endHalfTan s - endHalfTan (1 / 2 - s)) ^ 2) *
      (deriv endHalfTan s - deriv endHalfTan (1 / 2 - s) * -1))) s :=
    ((hz.arctan).const_mul 2).const_add π
  rw [hd.deriv]
  obtain ⟨a, a'⟩ := deriv_endHalfTan s
  obtain ⟨b, b'⟩ := deriv_endHalfTan (1 / 2 - s)
  refine mul_pos two_pos (mul_pos (by positivity) ?_)
  rcases lt_or_ge s (3 / 8) with h | h
  · linarith [a' h]
  · linarith [b' (by linarith)]

theorem strictMono_endTurn : StrictMono endTurn :=
  strictMono_of_deriv_pos deriv_endTurn_pos

/-- Up to `1/8` the cotangent of the angle is affine. -/
theorem endTurn_eq_arctan {s : ℝ} (h : s ≤ 1 / 8) : endTurn s = Real.arctan (endCot s)⁻¹ := by
  have hc : 0 < endCot s := by rw [endCot]; linarith
  set c := endCot s with hcdef
  set R := √(1 + c ^ 2) with hRdef
  have hR : R ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hw : 1 < c + R := by nlinarith
  have e : endHalfTan s - endHalfTan (1 / 2 - s) = -(c + R) := by
    simp only [endHalfTan, ← hcdef, ← hRdef,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 / 2 - 4 * s by linarith),
      Real.smoothTransition.zero_of_nonpos (show 3 / 2 - 4 * (1 / 2 - s) ≤ 0 by linarith)]
    ring
  have hinv : Real.arctan (c + R)⁻¹ = π / 2 - Real.arctan (c + R) :=
    Real.arctan_inv_of_pos (by linarith)
  have hlt : (c + R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
  have htwo := Real.two_mul_arctan (by linarith [inv_pos.2 (show 0 < c + R by linarith)]) hlt
  have hval : 2 * (c + R)⁻¹ / (1 - (c + R)⁻¹ ^ 2) = c⁻¹ := by
    have h1 : (c + R) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    nlinarith
  rw [endTurn, e, Real.arctan_neg, ← hval, ← htwo, hinv]
  ring

theorem endTurn_zero : endTurn 0 = Real.arctan (8 / 13) := by
  rw [endTurn_eq_arctan (by norm_num), endCot]
  norm_num

theorem endTurn_half : endTurn (1 / 2) = 2 * π - Real.arctan (8 / 13) := by
  rw [← endTurn_zero, ← endTurn_half_sub, sub_zero]

theorem image_endTurn :
    endTurn '' Icc 0 (1 / 2) = Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) := by
  rw [← endTurn_zero, show 2 * π - endTurn 0 = endTurn (1 / 2) by
    rw [← endTurn_half_sub, sub_zero]]
  exact contDiff_endTurn.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    (strictMono_endTurn.monotone.monotoneOn _)

/-- Up to `1/8` the leg stands at the abscissa `13/5 - s`. -/
theorem leg_endTurn {s : ℝ} (h : s ≤ 1 / 8) :
    polarPoint (endTurn s) (8 / 5 / |Real.sin (endTurn s)|) 0 = (0, ⟨13 / 5 - s, 8 / 5⟩) := by
  have hc : 0 < endCot s := by rw [endCot]; linarith
  rw [endTurn_eq_arctan h]
  set t := (endCot s)⁻¹ with ht
  have h0 : 0 < t := inv_pos.2 hc
  have hs : 0 < Real.sin (Real.arctan t) := by rw [Real.sin_arctan]; positivity
  have hcos : Real.cos (Real.arctan t) = Real.sin (Real.arctan t) * endCot s := by
    rw [Real.sin_arctan, Real.cos_arctan, ht]; field_simp
  rw [abs_of_pos hs]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp only [polarPoint, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, hcos]
    field_simp
    rw [endCot]
    ring
  · simp only [polarPoint, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    field_simp

theorem polarPoint_two_pi_sub (φ ρ : ℝ) {x y : ℝ}
    (h : polarPoint φ ρ 0 = (0, ⟨x, y⟩)) : polarPoint (2 * π - φ) ρ 0 = (0, ⟨x, -y⟩) := by
  simp only [polarPoint, Prod.mk.injEq, Complex.ext_iff, true_and, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at h ⊢
  rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
  exact ⟨h.1, by rw [mul_neg, h.2]⟩

variable (fw : Fin d → Bool) (a : Fin d × Fin 3)

theorem runTurn_eq (s : ℝ) :
    runTurn fw a s =
      endTurn (if 0 < dirSign (fw a.1) * lineSign a.2 then 1 / 2 - s else s) := by
  unfold runTurn
  split_ifs <;> simp only [endTurn_half_sub]

theorem runTurn_half_sub (s : ℝ) : runTurn fw a (1 / 2 - s) = 2 * π - runTurn fw a s := by
  unfold runTurn
  split_ifs <;> rw [endTurn_half_sub]

theorem runTurn_mem (s : ℝ) : runTurn fw a s ∈ Ioo 0 (2 * π) := by
  rw [runTurn_eq]; exact endTurn_mem _

theorem contDiff_runTurn : ContDiff ℝ ∞ (runTurn fw a) := by
  unfold runTurn
  split_ifs
  exacts [contDiff_const.sub contDiff_endTurn, contDiff_endTurn]

theorem deriv_runTurn_ne_zero (s : ℝ) : deriv (runTurn fw a) s ≠ 0 := by
  have h := (deriv_endTurn_pos s).ne'
  unfold runTurn
  split_ifs
  · rwa [deriv_const_sub, neg_ne_zero]
  · exact h

theorem injective_runTurn : Injective (runTurn fw a) := fun s t h => by
  rw [runTurn_eq, runTurn_eq] at h
  have := strictMono_endTurn.injective h
  split_ifs at this <;> linarith

theorem image_runTurn :
    runTurn fw a '' Icc 0 (1 / 2) =
      Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) := by
  rw [← image_endTurn, funext (runTurn_eq fw a),
    ← image_image endTurn fun s => if 0 < dirSign (fw a.1) * lineSign a.2 then 1 / 2 - s else s]
  split_ifs <;> simp [image_const_sub_Icc]

theorem runTurn_mem_Icc {s : ℝ} (h : s ∈ Icc (0 : ℝ) (1 / 2)) :
    runTurn fw a s ∈ Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) :=
  image_runTurn fw a ▸ mem_image_of_mem _ h

/-- **The leg at the start of a half.** -/
theorem leg_runTurn {s : ℝ} (h : s ≤ 1 / 8) :
    polarPoint (runTurn fw a s) (8 / 5 / |Real.sin (runTurn fw a s)|) 0 =
      (0, ⟨13 / 5 - s, -(dirSign (fw a.1) * lineSign a.2 * (8 / 5))⟩) := by
  rcases dirSign_mul_lineSign_cases (fw a.1) a.2 with e | e
  · rw [runTurn, if_pos (by rw [e]; norm_num), e, one_mul, Real.sin_two_pi_sub, abs_neg]
    exact polarPoint_two_pi_sub _ _ (leg_endTurn h)
  · rw [runTurn, if_neg (by rw [e]; norm_num), e, neg_one_mul, neg_neg]
    exact leg_endTurn h

/-- **The leg at the end of a half.** -/
theorem leg_runTurn_half {s : ℝ} (h : -(1 / 8) ≤ s) :
    polarPoint (runTurn fw a (1 / 2 + s)) (8 / 5 / |Real.sin (runTurn fw a (1 / 2 + s))|) 0 =
      (0, ⟨13 / 5 + s, dirSign (fw a.1) * lineSign a.2 * (8 / 5)⟩) := by
  rw [show 1 / 2 + s = 1 / 2 - -s by ring, runTurn_half_sub, Real.sin_two_pi_sub, abs_neg,
    polarPoint_two_pi_sub _ _ (leg_runTurn fw a (s := -s) (by linarith))]
  simp

/-! ### The glued curve -/

/-- The periodic curve of the position `p`: the curve at one end of its band on the first half of
the period and the curve at the other end on the second. -/
def glueCurve {E : Type*} (Λ : SlotLayout d N) (fw : Fin d → Bool) (F : Fin d × Fin 3 → ℝ → E)
    (p : Fin N) (s : ℝ) : E :=
  if Int.fract s < 1 / 2 then F (Λ.place (p, false)) (runTurn fw (Λ.place (p, false)) (Int.fract s))
  else F (Λ.place (p, true)) (runTurn fw (Λ.place (p, true)) (Int.fract s - 1 / 2))

variable {E : Type*} (Λ : SlotLayout d N) (F : Fin d × Fin 3 → ℝ → E)

theorem periodic_glueCurve (p : Fin N) : Periodic (glueCurve Λ fw F p) 1 := fun s => by
  simp [glueCurve, Int.fract_add_one]

theorem glueCurve_add_int (p : Fin N) (n : ℤ) (s : ℝ) :
    glueCurve Λ fw F p (s + n) = glueCurve Λ fw F p s := by
  simp [glueCurve, Int.fract_add_intCast]

/-- Every time is, up to a period, in one of the two halves. -/
theorem exists_half (s : ℝ) :
    ∃ (b : Bool) (r : ℝ) (n : ℤ), r ∈ Ico 0 (1 / 2) ∧ s = cond b (1 / 2) 0 + r + n := by
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  have h := Int.fract_add_floor s
  rcases lt_or_ge (Int.fract s) (1 / 2) with hs | hs
  · exact ⟨false, Int.fract s, ⌊s⌋, ⟨h0, hs⟩, by simp [h]⟩
  · exact ⟨true, Int.fract s - 1 / 2, ⌊s⌋, ⟨by linarith, by linarith⟩, by simp [h]⟩

/-- **The formula on each half.** -/
theorem glueCurve_half (p : Fin N) (b : Bool) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) (1 / 2)) :
    glueCurve Λ fw F p (cond b (1 / 2) 0 + r) =
      F (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) r) := by
  obtain ⟨h0, h1⟩ := hr
  cases b
  · rw [cond_false, zero_add, glueCurve, Int.fract_eq_self.2 ⟨h0, by linarith⟩, if_pos h1]
  · rw [cond_true, glueCurve, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
      if_neg (by linarith), add_sub_cancel_left]

/-- **The formula around a half**, when the two curves agree around the joins. -/
theorem glueCurve_eq {τ : ℝ} (hτ : τ ≤ 1 / 2)
    (hjoin : ∀ p b, ∀ t : ℝ, |t| < τ →
      F (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
        F (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t))
    (p : Fin N) (b : Bool) {r : ℝ} (hr : r ∈ Ioo (-τ) (1 / 2 + τ)) :
    glueCurve Λ fw F p (cond b (1 / 2) 0 + r) =
      F (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) r) := by
  obtain ⟨h0, h1⟩ := hr
  rcases lt_trichotomy r 0 with h | rfl | h
  · have e := glueCurve_half fw Λ F p (!b) (r := 1 / 2 + r) ⟨by linarith, by linarith⟩
    have hj := hjoin p (!b) r (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [Bool.not_not] at hj
    rw [← hj, ← e]
    cases b
    · rw [← glueCurve_add_int fw Λ F p 1]; congr 1; simp; ring
    · congr 1; simp
  · exact glueCurve_half fw Λ F p b ⟨le_rfl, by norm_num⟩
  · rcases lt_or_ge r (1 / 2) with h' | h'
    · exact glueCurve_half fw Λ F p b ⟨h.le, h'⟩
    have e := glueCurve_half fw Λ F p (!b) (r := r - 1 / 2) ⟨by linarith, by linarith⟩
    have hj := hjoin p b (r - 1 / 2) (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [add_sub_cancel] at hj
    rw [hj, ← e]
    cases b
    · congr 1; simp
    · rw [← glueCurve_add_int fw Λ F p (-1)]; congr 1; simp; ring

/-- **The glued curves of a family are smooth.** -/
theorem contDiff_glueCurve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → Fin d × Fin 3 → ℝ → V)
    (hF : ∀ a, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 a (runTurn fw a x.2)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : τ ≤ 1 / 2)
    (hjoin : ∀ u p b, ∀ t : ℝ, |t| < τ →
      F u (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
        F u (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t))
    (p : Fin N) : ContDiff ℝ ∞ fun x : ℝ × ℝ => glueCurve Λ fw (F x.1) p x.2 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨b, r, n, ⟨h0, h1⟩, hx⟩ := exists_half x.2
  have hsh : ContDiff ℝ ∞ fun y : ℝ × ℝ => (y.1, y.2 - n - cond b (1 / 2) 0) :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).sub contDiff_const)
  refine ((hF (Λ.place (p, b))).comp hsh).contDiffAt.congr_of_eventuallyEq ?_
  have hc : Continuous fun y : ℝ × ℝ => y.2 - n - cond b (1 / 2) 0 := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (a := -τ) (b := 1 / 2 + τ) (by linarith) (by linarith))] with y hy
  refine Eq.trans ?_ (glueCurve_eq fw Λ (F y.1) hτ (hjoin y.1) p b hy)
  rw [← glueCurve_add_int fw Λ (F y.1) p n (cond b (1 / 2) 0 + _)]
  congr 1
  ring

/-- **The range of a glued curve.** -/
theorem range_glueCurve {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 1 / 2)
    (hjoin : ∀ p b, ∀ t : ℝ, |t| < τ →
      F (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
        F (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t))
    (p : Fin N) :
    range (glueCurve Λ fw F p) =
      F (Λ.place (p, false)) '' Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) ∪
        F (Λ.place (p, true)) '' Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) := by
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨b, r, n, hr, rfl⟩ := exists_half s
    rw [glueCurve_add_int, glueCurve_half fw Λ F p b hr]
    have := runTurn_mem_Icc fw (Λ.place (p, b)) (Ico_subset_Icc_self hr)
    cases b
    · exact Or.inl (mem_image_of_mem _ this)
    · exact Or.inr (mem_image_of_mem _ this)
  all_goals
    rw [← image_runTurn fw, image_image]
    rintro _ ⟨r, ⟨h0, h1⟩, rfl⟩
    exact ⟨_, glueCurve_eq fw Λ F hτ hjoin p _ ⟨by linarith, by linarith⟩⟩

/-! ### The family of links -/

/-- Curves `G u a` of the nodes, for `u` in `[0, 3]` and one for each place, over the angles of a
turn: smooth and regular, in the half piece of half height `η`, the legs near the middles of the
bands, over which they pass at the ends only, and apart at each node. -/
structure IsHalfFamily (η : ℝ) (G : ℝ → Fin d × Fin 3 → ℝ → ℝ × ℂ) : Prop where
  smooth : ∀ a,
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => G x.1 a x.2) (Icc (0 : ℝ) 3 ×ˢ Ioo 0 (2 * π))
  deriv_ne_zero : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a, ∀ φ ∈ Ioo 0 (2 * π), deriv (G u a) φ ≠ 0
  mem_halfSet : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a,
    ∀ φ ∈ Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)), G u a φ ∈ halfSet η
  eq_leg : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a, ∀ φ ∈ Ioo 0 (2 * π),
    63 / 25 ≤ 8 / 5 / |Real.sin φ| * Real.cos φ →
      G u a φ = slotRot a.2 (polarPoint φ (8 / 5 / |Real.sin φ|) 0)
  middle : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a,
    ∀ φ ∈ Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)), ∀ i,
    slotX i (G u a φ).2 = 13 / 5 →
      i = a.2 ∧ (φ = Real.arctan (8 / 13) ∨ φ = 2 * π - Real.arctan (8 / 13))
  injective : ∀ u ∈ Icc (0 : ℝ) 3, ∀ v j i,
    ∀ φ ∈ Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)),
    ∀ ψ ∈ Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)),
    G u (v, j) φ = G u (v, i) ψ → j = i ∧ φ = ψ

/-- The image of the curve at the place `a` under the map of its node. -/
def halfCurve (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c : ℝ) (β : Fin d × Fin 3 → ℝ)
    (G : ℝ → Fin d × Fin 3 → ℝ → ℝ × ℂ) (u : ℝ) (a : Fin d × Fin 3) (φ : ℝ) : V :=
  nodeMap Λ fw k c β a.1 (G u a φ)

/-- **The moving halves are such curves.** -/
theorem isHalfFamily_stageCurve {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) :
    IsHalfFamily η fun u a φ => stageCurve η (!fw a.1) u a.2 φ where
  smooth a := (contDiffOn_stageCurve η _ a.2).mono (prod_mono (subset_univ _) subset_rfl)
  deriv_ne_zero u _ a _ hφ := deriv_stageCurve_ne_zero η _ u a.2 hφ
  mem_halfSet u _ a _ hφ := stageCurve_mem_halfSet hη h1 _ u a.2 hφ
  eq_leg u _ a φ hφ h := by
    have hs : Real.sin φ ≠ 0 := fun e => by norm_num [e] at h
    have hs0 := abs_pos.2 hs
    have hc : 21 / 25 ≤ Real.cos φ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0] at h
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (Real.sin φ)]
    rw [← nodeRadius_eq_leg u hc] at h ⊢
    show slotRot a.2 (polarPoint φ _ (_ * stageHeight η u φ)) = _
    rw [stageHeight_eq_zero η h, mul_zero]
  middle u _ a φ hφ i hi := by
    rcases eq_or_ne i a.2 with rfl | hne
    · exact ⟨rfl, (slotX_stageCurve_eq_iff η _ u a.2 (arctan_range_subset hφ)).1 hi⟩
    · exact absurd hi (slotX_stageCurve_lt η _ u hne (arctan_range_subset hφ)).ne
  injective u _ v j i φ hφ ψ hψ he :=
    Prod.ext_iff.1 (injOn_stageCurve hη (!fw v) u (x₁ := (j, φ))
      ⟨mem_univ _, arctan_range_subset hφ⟩ (x₂ := (i, ψ))
      ⟨mem_univ _, arctan_range_subset hψ⟩ he)

namespace IsHalfFamily

variable {Λ fw}
variable {η k c ε : ℝ} {β : Fin d × Fin 3 → ℝ} {G : ℝ → Fin d × Fin 3 → ℝ → ℝ × ℂ}
  (hG : IsHalfFamily η G)
include hG

theorem contDiffOn_section {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (a : Fin d × Fin 3) :
    ContDiffOn ℝ ∞ (G u a) (Ioo 0 (2 * π)) :=
  (hG.smooth a).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hφ => mk_mem_prod hu hφ

/-- Near the start of a half the curve is the leg. -/
theorem apply_runTurn {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (a : Fin d × Fin 3) {s : ℝ}
    (hs : s ≤ 1 / 50) :
    G u a (runTurn fw a s) =
      slotRot a.2 (0, ⟨13 / 5 - s, -(dirSign (fw a.1) * lineSign a.2 * (8 / 5))⟩) := by
  have e := leg_runTurn fw a (s := s) (by linarith)
  have hre := congrArg (fun z : ℝ × ℂ => z.2.re) e
  simp only [polarPoint, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at hre
  rw [hG.eq_leg u hu a _ (runTurn_mem fw a s) (by rw [hre]; linarith), e]

/-- Near the end of a half the curve is the leg. -/
theorem apply_runTurn_half {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (a : Fin d × Fin 3) {s : ℝ}
    (hs : |s| ≤ 1 / 50) :
    G u a (runTurn fw a (1 / 2 + s)) =
      slotRot a.2 (0, ⟨13 / 5 + s, dirSign (fw a.1) * lineSign a.2 * (8 / 5)⟩) := by
  obtain ⟨hs, -⟩ := abs_le.1 hs
  have e := leg_runTurn_half fw a (s := s) (by linarith)
  have hre := congrArg (fun z : ℝ × ℂ => z.2.re) e
  simp only [polarPoint, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at hre
  rw [hG.eq_leg u hu a _ (runTurn_mem fw a _) (by rw [hre]; linarith), e]

/-- **The two halves of a band agree around the joins.** -/
theorem halfCurve_join (h : IsChartData Λ fw k c ε β) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (p : Fin N)
    (b : Bool) {t : ℝ} (ht : |t| < 1 / 100) :
    halfCurve Λ fw k c β G u (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) (1 / 2 + t)) =
      halfCurve Λ fw k c β G u (Λ.place (p, !b)) (runTurn fw (Λ.place (p, !b)) t) := by
  have hne : Λ.place (p, b) ≠ Λ.place (p, !b) := by simp
  obtain ⟨t1, t2⟩ := abs_lt.1 ht
  rw [halfCurve, halfCurve, hG.apply_runTurn_half hu _ (by linarith [ht]),
    hG.apply_runTurn hu _ (by linarith)]
  set σ := dirSign (fw (Λ.place (p, b)).1) * lineSign (Λ.place (p, b)).2 with hσ
  rw [h.nodeMap_flip (Λ.place (p, b)).1 (Λ.place (p, b)).2 (Λ.place (p, !b)).1
    (Λ.place (p, !b)).2 hne (by simp) (0, ⟨13 / 5 + t, σ * (8 / 5)⟩)
    (by simpa using abs_le.2 ⟨by linarith, by linarith⟩)
    (by rcases dirSign_mul_lineSign_cases (fw (Λ.place (p, b)).1) (Λ.place (p, b)).2 with e | e <;>
      norm_num [hσ, e])]
  simp only [Prod.mk.eta, Equiv.symm_apply_apply, sign_place_not Λ fw p b, ← hσ]
  congr 2
  cases bandFlip Λ fw p <;>
    exact Prod.ext (by simp [stdFlip]) (Complex.ext (by simp [stdFlip]; ring) (by simp [stdFlip]))

theorem deriv_halfCurve_ne_zero (h : IsChartData Λ fw k c ε β)
    (hdet : ∀ v, ∀ x ∈ halfSet η, 0 <
      (fderiv ℝ (fun y => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v y)) x).det)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) (a : Fin d × Fin 3) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) (1 / 2)) :
    deriv (fun s => halfCurve Λ fw k c β G u a (runTurn fw a s)) r ≠ 0 := by
  set x := G u a (runTurn fw a r)
  have hd := hdet a.1 x (hG.mem_halfSet u hu a _ (runTurn_mem_Icc fw a hr))
  have hγ : HasDerivAt (fun s => G u a (runTurn fw a s))
      (deriv (runTurn fw a) r • deriv (G u a) (runTurn fw a r)) r :=
    (((hG.contDiffOn_section hu a).differentiableOn
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
      (isOpen_Ioo.mem_nhds (runTurn_mem fw a r))).hasDerivAt.scomp r
      ((contDiff_runTurn fw a).differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) r).hasDerivAt
  have hne : deriv (runTurn fw a) r • deriv (G u a) (runTurn fw a r) ≠ 0 :=
    smul_ne_zero (deriv_runTurn_ne_zero fw a r) (hG.deriv_ne_zero u hu a _ (runTurn_mem fw a r))
  have hN : HasFDerivAt (nodeMap Λ fw k c β a.1) (fderiv ℝ (nodeMap Λ fw k c β a.1) x) x :=
    ((h.contDiff_nodeMap a.1).differentiable (by simp) x).hasFDerivAt
  rw [HasDerivAt.deriv (f := fun s => halfCurve Λ fw k c β G u a (runTurn fw a s))
    (hN.comp_hasDerivAt r hγ)]
  intro e
  refine hne ((LinearMap.equivOfDetNeZero _ hd.ne').injective ?_)
  rw [map_zero]
  show fderiv ℝ (Clasper.modelToEuclidean.symm ∘ nodeMap Λ fw k c β a.1) x _ = 0
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.comp_apply, e, map_zero]

/-- Two points of the halves that coincide are one. -/
theorem eq_of_halfCurve_eq (hinj : ∀ v w, ∀ x ∈ halfSet η, ∀ y ∈ halfSet η,
      nodeMap Λ fw k c β v x = nodeMap Λ fw k c β w y →
        HalfRelated Λ.ends (bandFlip Λ fw) v x w y)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) {p q : Fin N} {b b' : Bool} {r r' : ℝ}
    (hr : r ∈ Ico (0 : ℝ) (1 / 2)) (hr' : r' ∈ Ico (0 : ℝ) (1 / 2))
    (he : halfCurve Λ fw k c β G u (Λ.place (p, b)) (runTurn fw (Λ.place (p, b)) r) =
      halfCurve Λ fw k c β G u (Λ.place (q, b')) (runTurn fw (Λ.place (q, b')) r')) :
    p = q ∧ b = b' ∧ r = r' := by
  set a := Λ.place (p, b) with ha
  set a' := Λ.place (q, b') with ha'
  have hφ := runTurn_mem_Icc fw a (Ico_subset_Icc_self hr)
  have hψ := runTurn_mem_Icc fw a' (Ico_subset_Icc_self hr')
  rcases hinj _ _ _ (hG.mem_halfSet u hu a _ hφ) _ (hG.mem_halfSet u hu a' _ hψ) he with
    ⟨hv, hx⟩ | ⟨j, i, z, hne, hfst, hz, hx, hy⟩
  · obtain ⟨hji, hφψ⟩ := hG.injective u hu a.1 a.2 a'.2 _ hφ _ hψ
      (by rw [Prod.mk.eta, hx, hv, Prod.mk.eta])
    have haa : a = a' := Prod.ext hv hji
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Λ.place.injective haa)
    exact ⟨rfl, rfl, injective_runTurn fw a hφψ⟩
  exfalso
  -- a point over a middle is the start of both halves
  have hstart : ∀ (a : Fin d × Fin 3) (r : ℝ), r ∈ Ico (0 : ℝ) (1 / 2) → ∀ (j : Fin 3) (z : ℝ × ℂ),
      z.2.re = 13 / 5 → G u a (runTurn fw a r) = slotRot j z →
      j = a.2 ∧ z = (0, ⟨13 / 5, -(dirSign (fw a.1) * lineSign a.2 * (8 / 5))⟩) := by
    intro a r hr j z hz he
    obtain ⟨hj, hend⟩ := hG.middle u hu a _ (runTurn_mem_Icc fw a (Ico_subset_Icc_self hr)) j
      (by rw [he]; exact (slotX_slotDir_mul j z.2).trans hz)
    have hends : runTurn fw a r = runTurn fw a 0 ∨ runTurn fw a r = runTurn fw a (1 / 2) := by
      rw [runTurn_eq fw a 0, runTurn_eq fw a (1 / 2)]
      split_ifs <;> simp only [sub_zero, sub_self, endTurn_zero, endTurn_half]
      exacts [hend.symm, hend]
    have hr0 : r = 0 := hends.elim (fun h => injective_runTurn fw a h)
      fun h => absurd (injective_runTurn fw a h) hr.2.ne
    subst hj hr0
    rw [hG.apply_runTurn hu a (by norm_num), sub_zero] at he
    exact ⟨rfl, by simpa [slotRotInv_slotRot] using (congrArg (slotRotInv a.2) he).symm⟩
  obtain ⟨hj, hz'⟩ := hstart a r hr j z hz hx
  obtain ⟨hi, hw⟩ := hstart a' r' hr' i _
    (by cases bandFlip Λ fw _ <;> simp [stdFlip, hz] <;> norm_num) hy
  subst hj hi
  have hpq : p = q := by simpa [SlotLayout.ends_apply, ha, ha'] using hfst
  subst hpq
  have hb : b' = !b := by
    cases b <;> cases b' <;> first | rfl | exact absurd rfl hne
  subst hb
  rw [hz'] at hw
  simp only [SlotLayout.ends_apply, Prod.mk.eta, ha, ha', Equiv.symm_apply_apply,
    sign_place_not Λ fw p b] at hw
  have him := congrArg (fun z : ℝ × ℂ => z.2.im) hw
  rcases dirSign_mul_lineSign_cases (fw (Λ.place (p, b)).1) (Λ.place (p, b)).2 with e | e <;>
    rw [e] at him <;> cases hf : bandFlip Λ fw p <;> simp [hf, stdFlip] at him <;> linarith

/-- **The range of a component**: the images of the two turns with their legs. -/
theorem range_glueCurve_halfCurve (h : IsChartData Λ fw k c ε β) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 3) (p : Fin N) :
    range (glueCurve Λ fw (halfCurve Λ fw k c β G u) p) =
      halfCurve Λ fw k c β G u (Λ.place (p, false)) ''
          Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) ∪
        halfCurve Λ fw k c β G u (Λ.place (p, true)) ''
          Icc (Real.arctan (8 / 13)) (2 * π - Real.arctan (8 / 13)) :=
  range_glueCurve fw Λ _ (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun p b _ ht => hG.halfCurve_join h hu p b ht) p

/-- The family, with the time kept in `[0, 3]`, is smooth on the whole plane. -/
theorem contDiff_glueCurve_halfCurve (h : IsChartData Λ fw k c ε β) (p : Fin N) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ =>
      glueCurve Λ fw (halfCurve Λ fw k c β G (3 * Real.smoothTransition (x.1 / 3))) p x.2 := by
  have hmem : ∀ u, 3 * Real.smoothTransition (u / 3) ∈ Icc (0 : ℝ) 3 := fun u =>
    ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)⟩
  refine contDiff_glueCurve fw Λ (fun u => halfCurve Λ fw k c β G
    (3 * Real.smoothTransition (u / 3))) (fun a => ?_) (τ := 1 / 100) (by norm_num) (by norm_num)
    (fun u p b _ ht => hG.halfCurve_join h (hmem u) p b ht) p
  exact (h.contDiff_nodeMap a.1).comp (contDiffOn_univ.1 ((hG.smooth a).comp
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_fst.div_const 3))).prodMk
      ((contDiff_runTurn fw a).comp contDiff_snd)).contDiffOn
    fun x _ => mk_mem_prod (hmem x.1) (runTurn_mem fw a x.2)))

/-- **The glued curves are a link.** -/
theorem exists_link (h : IsChartData Λ fw k c ε β)
    (hinj : ∀ v w, ∀ x ∈ halfSet η, ∀ y ∈ halfSet η,
      nodeMap Λ fw k c β v x = nodeMap Λ fw k c β w y →
        HalfRelated Λ.ends (bandFlip Λ fw) v x w y)
    (hdet : ∀ v, ∀ x ∈ halfSet η, 0 <
      (fderiv ℝ (fun y => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v y)) x).det)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 3) :
    ∃ (L : Canon.Link) (e : Fin N ≃ Fin L.numComponents),
      ∀ p, L.curve (e p) = glueCurve Λ fw (halfCurve Λ fw k c β G u) p := by
  have hjoin : ∀ p b, ∀ t : ℝ, |t| < 1 / 100 → _ := fun p b t ht => hG.halfCurve_join h hu p b ht
  have hsm : ∀ p, ContDiff ℝ ∞ (glueCurve Λ fw (halfCurve Λ fw k c β G u) p) := fun p =>
    (contDiff_glueCurve fw Λ (fun _ => halfCurve Λ fw k c β G u)
      (fun a => (h.contDiff_nodeMap a.1).comp (contDiffOn_univ.1 ((hG.contDiffOn_section hu a).comp
        ((contDiff_runTurn fw a).comp contDiff_snd).contDiffOn fun x _ => runTurn_mem fw a x.2)))
      (τ := 1 / 100) (by norm_num) (by norm_num) (fun _ => hjoin) p).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  refine ⟨⟨N, glueCurve Λ fw (halfCurve Λ fw k c β G u), hsm,
    fun p => periodic_glueCurve fw Λ _ p, fun p s => ?_, fun p q s t hst => ?_⟩,
    Equiv.refl _, fun p => rfl⟩
  · obtain ⟨b, r, n, ⟨h0, h1⟩, rfl⟩ := exists_half s
    have hd := hG.deriv_halfCurve_ne_zero h hdet hu (Λ.place (p, b)) (r := r) ⟨h0, h1.le⟩
    rw [Filter.EventuallyEq.deriv_eq (f₁ := glueCurve Λ fw (halfCurve Λ fw k c β G u) p)
      (f := fun y => halfCurve Λ fw k c β G u (Λ.place (p, b))
        (runTurn fw (Λ.place (p, b)) (y - (cond b (1 / 2) 0 + n)))) ?_,
      deriv_comp_sub_const (f := fun y => halfCurve Λ fw k c β G u (Λ.place (p, b))
        (runTurn fw (Λ.place (p, b)) y))]
    · rwa [show cond b (1 / 2) 0 + r + n - (cond b (1 / 2) 0 + n) = r by ring]
    have hc := continuous_sub_right (cond b (1 / 2) 0 + (n : ℝ))
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (a := -(1 / 100)) (b := 1 / 2 + 1 / 100) (by linarith) (by linarith))] with y hy
    refine Eq.trans ?_ (glueCurve_eq fw Λ _ (by norm_num) hjoin p b hy)
    rw [← glueCurve_add_int fw Λ _ p n (cond b (1 / 2) 0 + _)]
    congr 1
    ring
  · obtain ⟨b, r, n, hr, rfl⟩ := exists_half s
    obtain ⟨b', r', n', hr', rfl⟩ := exists_half t
    rw [glueCurve_add_int, glueCurve_add_int, glueCurve_half fw Λ _ p b hr,
      glueCurve_half fw Λ _ q b' hr'] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hG.eq_of_halfCurve_eq hinj hu hr hr' hst
    exact ⟨rfl, n' - n, by push_cast; ring⟩

/-- **The first and the last link are isotopic, position by position.** -/
theorem isIsotopicMatching (h : IsChartData Λ fw k c ε β)
    (hinj : ∀ v w, ∀ x ∈ halfSet η, ∀ y ∈ halfSet η,
      nodeMap Λ fw k c β v x = nodeMap Λ fw k c β w y →
        HalfRelated Λ.ends (bandFlip Λ fw) v x w y)
    (hdet : ∀ v, ∀ x ∈ halfSet η, 0 <
      (fderiv ℝ (fun y => Clasper.modelToEuclidean.symm (nodeMap Λ fw k c β v y)) x).det)
    {La Lb : Canon.Link} (ea : Fin N ≃ Fin La.numComponents)
    (ha : ∀ p, La.curve (ea p) = glueCurve Λ fw (halfCurve Λ fw k c β G 0) p)
    (eb : Fin N ≃ Fin Lb.numComponents)
    (hb : ∀ p, Lb.curve (eb p) = glueCurve Λ fw (halfCurve Λ fw k c β G 3) p) :
    La.IsIsotopicMatching Lb ea eb := by
  refine Canon.Link.isIsotopicMatching_of_family
    (H := fun p u => glueCurve Λ fw (halfCurve Λ fw k c β G (3 * Real.smoothTransition (u / 3))) p)
    (fun p => hG.contDiff_glueCurve_halfCurve h p) (a := 0) (b := 3) (fun u _ => ?_) ea ?_ eb ?_
  · exact hG.exists_link h hinj hdet ⟨mul_nonneg (by norm_num) (Real.smoothTransition.nonneg _),
      mul_le_of_le_one_right (by norm_num) (Real.smoothTransition.le_one _)⟩
  · simpa using ha
  · simpa using hb

end IsHalfFamily

end Manifold3.GraphLink
