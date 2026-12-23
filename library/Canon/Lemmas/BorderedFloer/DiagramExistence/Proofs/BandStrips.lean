/-
Strips about the cores of the handles and what they leave of the surface.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.PolygonDisc
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.SurfaceType

/-!
# The strips about the cores

A band about a core, seen in the strip of its pair, is a rectangle about a segment of the real
axis.  The corner pieces are what the open marked disc and these rectangles leave.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.bandWidth`,
  `BorderedFloer.PointedMatchedCircle.bandStrip`.

## Main results

* `BorderedFloer.PointedMatchedCircle.mem_bandComplement_iff`.
-/

open scoped Real
open Set Complex Metric

noncomputable section

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The half width in the strip of the bands which leave the turns at most `a` sides away from
the vertices. -/
def bandWidth (k : ℕ) (a : ℝ) : ℝ :=
  2 * π * (1 / 2 - a) / (4 * k)

/-- The band of half width `ε` about the core in the strip across the side `p`. -/
def bandStrip (p : Fin (4 * k)) (ε : ℝ) : Set Z.Surface :=
  Z.sideMap p '' {w | |w.re| ≤ Real.log 2 ∧ |w.im| < ε}

theorem bandWidth_lt (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    bandWidth k a ∈ Ioo 0 (π / (4 * k)) := by
  have hk' : (0 : ℝ) < 4 * k := by positivity
  refine ⟨div_pos (mul_pos Real.two_pi_pos (by linarith [ha.2])) hk', ?_⟩
  refine div_lt_div_of_pos_right ?_ hk'
  nlinarith [Real.pi_pos, ha.1]

theorem exists_sidePoint_eq_exp (hk : 0 < k) (t : ℝ) :
    ∃ (q : Fin (4 * k)) (u : ℝ), u ∈ Ico (0 : ℝ) 1 ∧
      Complex.exp ((2 * π * t : ℝ) * I) = sidePoint q u := by
  set m : ℤ := ⌊(4 * k : ℝ) * t⌋
  have hpos : (0 : ℤ) < ((4 * k : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < 4 * k)
  have h1 := Int.emod_nonneg m hpos.ne'
  have h2 := Int.emod_lt_of_pos m hpos
  refine ⟨⟨(m % ((4 * k : ℕ) : ℤ)).toNat, by omega⟩, (4 * k : ℝ) * t - m,
    ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one ((4 * k : ℝ) * t)]⟩, ?_⟩
  rw [sidePoint, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m / ((4 * k : ℕ) : ℤ), ?_⟩
  have hdiv := congrArg (fun z : ℤ => (z : ℂ)) (Int.emod_add_mul_ediv m ((4 * k : ℕ) : ℤ))
  have hnat : (((m % ((4 * k : ℕ) : ℤ)).toNat : ℕ) : ℤ) = m % ((4 * k : ℕ) : ℤ) :=
    Int.toNat_of_nonneg h1
  have hnat' := congrArg (fun z : ℤ => (z : ℂ)) hnat
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  push_cast at hdiv hnat' ⊢
  rw [hnat']
  field_simp
  linear_combination -hdiv

/-- A point of a strip in its sheet. -/
theorem sectorPoint_eq_mul (q : Fin (4 * k)) {r : ℝ} (hr : 0 < r) (v : ℝ) :
    sectorPoint q ((Real.log r : ℂ) + (2 * π * v / (4 * k) : ℝ) * I) =
      (r : ℂ) * sidePoint q (1 / 2 + v) := by
  have hk : 4 * (k : ℂ) ≠ 0 := by
    have := q.2
    exact_mod_cast show 4 * k ≠ 0 by omega
  rw [sectorPoint, sidePoint, midAngle]
  nth_rewrite 2 [← Real.exp_log hr]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- **A band** in its two sheets: the radii between one half and one, less than `1/2 - a` sides
away from the middles of the two sides of the pair. -/
theorem mem_bandStrip_iff (p : Fin (4 * k)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {x : Z.Surface} :
    x ∈ Z.bandStrip p (bandWidth k a) ↔
      ∃ q, Z.matching q = Z.matching p ∧ ∃ r ∈ Icc (1 / 2 : ℝ) 1, ∃ v, |v| < 1 / 2 - a ∧
        x = Z.planePoint ((r : ℂ) * sidePoint q (1 / 2 + v)) := by
  have hk : 0 < k := by have := p.2; omega
  have hk' : (0 : ℝ) < 4 * k := by positivity
  have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hbox : ∀ {w : ℂ}, |w.re| ≤ Real.log 2 → |w.im| < bandWidth k a → w ∈ sideBox k :=
    fun h1 h2 => ⟨h1.trans_lt hlog, h2.trans (bandWidth_lt hk ha).2⟩
  have hv : ∀ v : ℝ, |2 * π * v / (4 * k)| < bandWidth k a ↔ |v| < 1 / 2 - a := fun v => by
    rw [abs_div, abs_mul, abs_of_pos hk', abs_of_pos Real.two_pi_pos, bandWidth,
      div_lt_div_iff_of_pos_right hk', mul_lt_mul_iff_right₀ Real.two_pi_pos]
  constructor
  · rintro ⟨w, ⟨hre, him⟩, rfl⟩
    set v := 4 * k * w.im / (2 * π)
    have hvim : 2 * π * v / (4 * k) = w.im := by simp only [v]; field_simp
    have hvb : |v| < 1 / 2 - a := (hv v).1 (hvim.symm ▸ him)
    rcases le_or_gt w.re 0 with hle | hgt
    · refine ⟨p, rfl, Real.exp w.re, ⟨?_, Real.exp_le_one_iff.2 hle⟩, v, hvb, ?_⟩
      · rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (abs_le.1 hre).1
      · rw [← sectorPoint_eq_mul p (Real.exp_pos _), Real.log_exp, hvim, Complex.re_add_im,
          sideMap, if_pos hle]
    · refine ⟨Z.partner p, Z.matching_partner p, Real.exp (-w.re),
        ⟨?_, Real.exp_le_one_iff.2 (by linarith)⟩, -v, by rwa [abs_neg], ?_⟩
      · rw [one_div, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_neg]
        exact Real.exp_le_exp.2 (neg_le_neg (abs_le.1 hre).2)
      · rw [← sectorPoint_eq_mul _ (Real.exp_pos _), Real.log_exp, mul_neg, neg_div, hvim,
          sideMap, if_neg hgt.not_ge]
        congr 2
        apply Complex.ext <;> simp
  · rintro ⟨q, hq, r, hr, v, hvb, rfl⟩
    have hr0 : 0 < r := by linarith [hr.1]
    set w : ℂ := (Real.log r : ℂ) + (2 * π * v / (4 * k) : ℝ) * I
    have hre : w.re = Real.log r := by
      simp only [w, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
        add_zero]
    have him : w.im = 2 * π * v / (4 * k) := by
      simp only [w, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
    have hlr : |w.re| ≤ Real.log 2 ∧ w.re ≤ 0 := by
      rw [hre, abs_of_nonpos (Real.log_nonpos hr0.le hr.2)]
      refine ⟨?_, Real.log_nonpos hr0.le hr.2⟩
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 hr0) ((inv_le_comm₀ hr0 two_pos).2 (by linarith [hr.1]))
    rw [← sectorPoint_eq_mul q hr0 v]
    rcases Z.eq_or_eq_partner hq with rfl | rfl
    · exact ⟨w, ⟨hlr.1, him ▸ (hv v).2 hvb⟩, if_pos hlr.2⟩
    · refine ⟨-w, ⟨by rw [neg_re, abs_neg]; exact hlr.1,
        by rw [neg_im, abs_neg, him]; exact (hv v).2 hvb⟩, ?_⟩
      have hmem : -w ∈ sideBox k := hbox (by rw [neg_re, abs_neg]; exact hlr.1)
        (by rw [neg_im, abs_neg, him]; exact (hv v).2 hvb)
      have := (Z.sideEmb_eq_or p ⟨-w, hmem⟩).2 (by simpa using hlr.2)
      rw [sideEmb] at this
      simp only [neg_neg] at this
      exact this

/-- **The corner pieces** are what the open marked disc and the bands leave. -/
theorem mem_bandComplement_iff (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {rep : Fin (2 * k) → Fin (4 * k)} (hrep : ∀ i, Z.matching (rep i) = i) {x : Z.Surface} :
    x ∈ bandComplement Z a ↔
      x ∉ Z.planePoint '' ball 0 (1 / 2) ∧ ∀ i, x ∉ Z.bandStrip (rep i) (bandWidth k a) := by
  rw [← mem_compl_iff (Z.planePoint '' ball 0 (1 / 2)), ← markedComplement_eq]
  constructor
  · rintro ⟨p, v, r, hv, hr, rfl⟩
    refine ⟨⟨r, _, hr, rfl⟩, fun i hmem => ?_⟩
    obtain ⟨q, -, r', hr', v', hv', he⟩ := (Z.mem_bandStrip_iff (rep i) ha).1 hmem
    rw [Z.polar_eq_mul_sidePoint ⟨by linarith [hr.1], hr.2⟩] at he
    obtain ⟨hv1, hv2⟩ := abs_le.1 hv
    obtain ⟨hv3, hv4⟩ := abs_lt.1 hv'
    have hn : ∀ {s : ℝ} {q : Fin (4 * k)} {u : ℝ}, 0 ≤ s → ‖(s : ℂ) * sidePoint q u‖ = s :=
      fun {s q u} hs => by
        rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hs]
    have hsep : ∀ {q' : Fin (4 * k)} {u : ℝ}, u ∈ Ioo a (1 - a) → sidePoint p v ≠ sidePoint q' u :=
      fun {q' u} hu hh => by
        have := ((sidePoint_eq_iff (abs_lt.2 ⟨by linarith [hu.2, hu.1],
          by linarith [hu.1, ha.1]⟩)).1 hh).2
        linarith [hu.1]
    rcases hr.2.lt_or_eq with hr1 | hr1
    · have h := Z.eq_of_planePoint_eq ((hn (by linarith [hr.1])).trans_lt hr1)
        ((hn (by linarith [hr'.1])).trans_le hr'.2) he
      have hrr : r = r' := by
        have := congrArg norm h
        rwa [hn (by linarith [hr.1]), hn (by linarith [hr'.1])] at this
      rw [← hrr, mul_right_inj' (ofReal_ne_zero.2 (by linarith [hr.1] : r ≠ 0))] at h
      exact hsep ⟨by linarith, by linarith⟩ h
    · subst hr1
      rw [ofReal_one, one_mul] at he
      have hr'1 : r' = 1 := by
        refine le_antisymm hr'.2 (not_lt.1 fun hlt => ?_)
        have := congrArg norm (Z.eq_of_planePoint_eq ((hn (by linarith [hr'.1])).trans_lt hlt)
          (norm_sidePoint_eq p v).le he.symm)
        rw [hn (by linarith [hr'.1]), norm_sidePoint_eq] at this
        linarith
      rw [hr'1, ofReal_one, one_mul] at he
      rcases Z.eq_or_eq_of_planePoint_eq q ⟨by linarith, by linarith [ha.1]⟩
          (norm_sidePoint_eq p v).le he with h | h
      · exact hsep ⟨by linarith, by linarith⟩ h
      · exact hsep ⟨by linarith, by linarith⟩ h
  · rintro ⟨⟨r, t, hr, rfl⟩, hn⟩
    obtain ⟨q, u, hu, he⟩ := exists_sidePoint_eq_exp hk t
    have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    rw [Z.polar_eq_planePoint hr', he] at hn ⊢
    rcases le_or_gt u a with h | h
    · exact ⟨q, u, r, abs_le.2 ⟨by linarith [hu.1, ha.1], h⟩, hr,
        (Z.polar_eq_mul_sidePoint hr' q u).symm⟩
    rcases le_or_gt (1 - a) u with h' | h'
    · refine ⟨finRotate _ q, u - 1, r, abs_le.2 ⟨by linarith, by linarith [hu.2, ha.1]⟩, hr, ?_⟩
      rw [Z.polar_eq_mul_sidePoint hr', sidePoint_finRotate, sub_add_cancel]
    refine absurd ((Z.mem_bandStrip_iff (rep (Z.matching q)) ha).2
      ⟨q, (hrep _).symm, r, hr, u - 1 / 2, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩) (hn _)
    rw [add_sub_cancel]

end BorderedFloer.PointedMatchedCircle
