/-
The surface of a pointed matched circle less the marked disc and bands about the cores is a disc.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.SurfaceQuotient
import Canon.Lemmas.Topology.QuotientHomeomorph
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The polygon disc

Cut the bands of half width `1/2 - a` about the handle cores and the open marked disc out of the
surface of a pointed matched circle.  One corner piece is left at each vertex of the polygon, and
the gluing of the sides joins them in the cyclic order of the surgered circle about the single
vertex, so what is left is a closed disc.

## Main results

* `BorderedFloer.PointedMatchedCircle.exists_cyclic_order`: the order of the pieces.
* `BorderedFloer.PointedMatchedCircle.exists_homeomorph_bandComplement`: the disc, with the
  marked circle and the edges of the bands on its boundary circle.
-/

noncomputable section

open scoped Real
open Set Complex Function

namespace BorderedFloer.PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The piece after the piece at the vertex `p` about the single vertex. -/
def cornerNext (p : Fin (4 * k)) : Fin (4 * k) :=
  finRotate _ (Z.partner p)

/-- **The pieces make one cycle.** -/
theorem exists_cyclic_order (hk : 0 < k) :
    ∃ e : Fin (4 * k) ≃ Fin (4 * k), ∀ j, e (finRotate _ j) = Z.cornerNext (e j) := by
  obtain ⟨n, hn⟩ : ∃ n, 4 * k = n + 1 := ⟨4 * k - 1, by omega⟩
  let p₀ : Fin (4 * k) := ⟨0, by omega⟩
  have hinj : Injective Z.cornerNext := fun a b h => by
    have h' := congrArg Z.partner ((finRotate (4 * k)).injective h)
    rwa [Z.partner_partner, Z.partner_partner] at h'
  have hsemi : Semiconj (finRotate (4 * k)) (surgeryNext Z.matching) Z.cornerNext := fun a => rfl
  set m := minimalPeriod Z.cornerNext p₀ with hm
  have hm0 : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts p₀)
  let g : Fin m → Fin (4 * k) := fun j => Z.cornerNext^[(j : ℕ)] p₀
  have hg : Bijective g := by
    refine ⟨fun i j h => Fin.ext (iterate_injOn_Iio_minimalPeriod i.2 j.2 h), fun q => ?_⟩
    obtain ⟨j, hj⟩ := Z.connected ((finRotate _).symm p₀) ((finRotate _).symm q)
    refine ⟨⟨j % m, Nat.mod_lt _ hm0⟩, ?_⟩
    simp only [g, hm, iterate_mod_minimalPeriod_eq]
    rw [show Z.cornerNext^[j] p₀ = finRotate _ ((surgeryNext Z.matching)^[j]
      ((finRotate _).symm p₀)) by rw [(hsemi.iterate_right j).eq, Equiv.apply_symm_apply], hj,
      Equiv.apply_symm_apply]
  have hcard : m = 4 * k := by simpa using Fintype.card_congr (Equiv.ofBijective g hg)
  refine ⟨(finCongr hcard.symm).trans (Equiv.ofBijective g hg), fun j => ?_⟩
  show Z.cornerNext^[((finRotate (4 * k) j : Fin (4 * k)) : ℕ)] p₀ =
    Z.cornerNext (Z.cornerNext^[(j : ℕ)] p₀)
  rw [← iterate_succ_apply' Z.cornerNext, ← iterate_mod_minimalPeriod_eq,
    ← iterate_mod_minimalPeriod_eq (n := (j : ℕ).succ), ← hm, hcard]
  have hval : ∀ (N : ℕ) (i : Fin N), ((finRotate N i : Fin N) : ℕ) % N = ((i : ℕ) + 1) % N := by
    intro N i
    cases N with
    | zero => exact i.elim0
    | succ M =>
      rw [coe_finRotate]
      split_ifs with h
      · simp [h]
      · rfl
  exact congrArg (fun t => Z.cornerNext^[t] p₀) (hval _ j)

variable {Z}

/-- A point of the side after `p`, seen from the vertex before it. -/
theorem sidePoint_partner_eq (p : Fin (4 * k)) (v : ℝ) :
    sidePoint (Z.partner p) (1 - v) = sidePoint (Z.cornerNext p) (-v) := by
  rw [cornerNext, sidePoint_finRotate, neg_add_eq_sub]

/-- The surface less the open marked disc and the open bands about the cores: at the vertex of
each side the turns at most `a` sides away from it, at radius between one half and one. -/
def bandComplement (Z : PointedMatchedCircle k) (a : ℝ) : Set Z.Surface :=
  {x | ∃ (p : Fin (4 * k)) (v r : ℝ), |v| ≤ a ∧ r ∈ Icc (1 / 2 : ℝ) 1 ∧
    x = Surface.polar Z r (((p : ℝ) + v) / (4 * k))}

/-- The point with coordinates `s` across and `h` inwards of the corner piece at the vertex
`p`. -/
def cornerPoint {n : ℕ} (a : ℝ) (w : Fin n × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨((1 - (w.2.2 : ℝ) / 2 : ℝ) : ℂ) * sidePoint w.1 (a * w.2.1), by
    have := w.2.2.2.1
    have := w.2.2.2.2
    rw [mem_closedBall_zero_iff, norm_mul, norm_sidePoint_eq, mul_one,
      Complex.norm_of_nonneg (by linarith)]
    linarith⟩

theorem continuous_cornerPoint {n : ℕ} (a : ℝ) : Continuous (cornerPoint (n := n) a) := by
  refine continuous_prod_of_discrete_left.2 fun p => Continuous.subtype_mk ?_ _
  exact (by fun_prop : Continuous fun w : ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1) =>
    ((1 - (w.2 : ℝ) / 2 : ℝ) : ℂ)).mul ((Surface.continuous_sidePoint p).comp (by fun_prop))

theorem polar_cornerPoint (a : ℝ) (w : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) :
    (Surface.mk (cornerPoint a w) : Z.Surface) = Surface.polar Z (1 - (w.2.2 : ℝ) / 2)
      (((w.1 : ℝ) + a * w.2.1) / (4 * k)) := by
  have := w.2.2.2.1
  have := w.2.2.2.2
  rw [Surface.polar, dif_pos ⟨by linarith, by linarith⟩]
  refine congrArg Surface.mk (Subtype.ext ?_)
  simp only [cornerPoint, sidePoint]
  push_cast
  ring_nf

theorem range_cornerPoint {a : ℝ} (ha : 0 < a) :
    range (fun w => (Surface.mk (cornerPoint (n := 4 * k) a w) : Z.Surface)) =
      bandComplement Z a := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    have := w.2.2.2.1
    have := w.2.2.2.2
    refine ⟨w.1, a * w.2.1, 1 - (w.2.2 : ℝ) / 2, ?_, ⟨by linarith, by linarith⟩,
      polar_cornerPoint a w⟩
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (abs_le.2 w.2.1.2)
  · rintro ⟨p, v, r, hv, hr, rfl⟩
    refine ⟨(p, ⟨v / a, ?_⟩, ⟨2 * (1 - r), by linarith [hr.2], by linarith [hr.1]⟩), ?_⟩
    · rw [mem_Icc, le_div_iff₀ ha, div_le_iff₀ ha]
      constructor <;> linarith [(abs_le.1 hv).1, (abs_le.1 hv).2]
    simp only [polar_cornerPoint]
    rw [mul_div_cancel₀ _ ha.ne', show 1 - 2 * (1 - r) / 2 = r by ring]

/-- **The fibres on the pieces.**  Two points of the pieces have one image exactly when they are
equal, both the vertex, or one on the right half of the outer edge of a piece and the other at the
mirror place of the left half of the next. -/
theorem mk_cornerPoint_eq_iff {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (w w' : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) :
    (Surface.mk (cornerPoint a w) : Z.Surface) = Surface.mk (cornerPoint a w') ↔ w = w' ∨
      ((w.2.1 : ℝ) = 0 ∧ (w.2.2 : ℝ) = 0 ∧ (w'.2.1 : ℝ) = 0 ∧ (w'.2.2 : ℝ) = 0) ∨
      ((w.2.2 : ℝ) = 0 ∧ (w'.2.2 : ℝ) = 0 ∧ (w'.2.1 : ℝ) = -w.2.1 ∧
        ((0 < (w.2.1 : ℝ) ∧ w'.1 = Z.cornerNext w.1) ∨
          ((w.2.1 : ℝ) < 0 ∧ w.1 = Z.cornerNext w'.1))) := by
  obtain ⟨p, ⟨s, hs⟩, ⟨h, hh⟩⟩ := w
  obtain ⟨p', ⟨s', hs'⟩, ⟨h', hh'⟩⟩ := w'
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |a * t| < 1 / 2 := fun t ht => by
    rw [abs_mul, abs_of_pos ha.1]
    calc a * |t| ≤ a * 1 := by gcongr; exacts [ha.1.le, abs_le.2 ht]
      _ < 1 / 2 := by linarith [ha.2]
  have hvs : ∀ {q q' : Fin (4 * k)} {u u' : ℝ}, |u| < 1 / 2 → |u'| < 1 / 2 →
      sidePoint q u = sidePoint q' u' → q = q' ∧ u = u' := fun h1 h2 h3 =>
    (sidePoint_eq_iff (lt_of_le_of_lt (abs_sub _ _) (by linarith))).1 h3
  rw [Surface.mk_eq_mk_iff]
  simp only [Prod.ext_iff, Subtype.ext_iff, cornerPoint]
  have hnorm : ∀ (q : Fin (4 * k)) (u t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ‖((1 - t / 2 : ℝ) : ℂ) * sidePoint q u‖ = 1 - t / 2 := fun q u t ht => by
    rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg (by linarith [ht.2])]
  constructor
  · rintro (he | he)
    · have h0 := congrArg norm he
      rw [hnorm _ _ _ hh, hnorm _ _ _ hh'] at h0
      obtain rfl : h = h' := by linarith
      rw [mul_right_inj' (ofReal_ne_zero.2 (by linarith [hh.2] : (1 - h / 2 : ℝ) ≠ 0))] at he
      obtain ⟨rfl, hu⟩ := hvs (hbound s hs) (hbound s' hs') he
      exact Or.inl ⟨rfl, mul_left_cancel₀ ha.1.ne' hu, rfl⟩
    · rcases he with ⟨q, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩
      · have h0 := congrArg norm hx
        have h0' := congrArg norm hy
        simp only [hnorm _ _ _ hh, hnorm _ _ _ hh', norm_sidePoint_eq] at h0 h0'
        obtain rfl : h = 0 := by linarith
        obtain rfl : h' = 0 := by linarith
        simp only [zero_div, sub_zero, ofReal_one, one_mul] at hx hy
        refine Or.inr ?_
        rcases lt_or_ge u (1 / 2) with hu2 | hu2
        · obtain ⟨rfl, hsu⟩ := hvs (hbound s hs)
            (by rw [abs_of_nonneg hu.1]; exact hu2) hx
          rw [sidePoint_partner_eq] at hy
          obtain ⟨rfl, hsu'⟩ := hvs (hbound s' hs') (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu2) hy
          have hss : s' = -s := mul_left_cancel₀ ha.1.ne' (by rw [hsu', ← hsu]; ring)
          rcases hu.1.eq_or_lt with rfl | hu0
          · exact Or.inl ⟨by simpa [ha.1.ne'] using hsu, rfl, by simpa [ha.1.ne'] using hsu', rfl⟩
          · exact Or.inr ⟨rfl, rfl, hss, Or.inl ⟨by nlinarith [ha.1], rfl⟩⟩
        · obtain ⟨q', rfl⟩ : ∃ q', q = Z.partner q' := ⟨Z.partner q, (Z.partner_partner q).symm⟩
          rw [Z.partner_partner] at hy
          rw [show u = 1 - (1 - u) by ring, sidePoint_partner_eq] at hx
          rcases hu2.eq_or_lt with hu3 | hu3
          · subst hu3
            exfalso
            obtain ⟨-, e⟩ := (sidePoint_eq_iff (p := Z.cornerNext q') (q := p)
              (u := -(1 - 1 / 2)) (v := a * s) (by
                have := abs_lt.1 (hbound s hs)
                exact abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)).1 hx.symm
            have := abs_lt.1 (hbound s hs)
            linarith
          obtain ⟨rfl, hsu⟩ := hvs (hbound s hs)
            (by rw [abs_neg, abs_of_nonneg (by linarith [hu.2])]; linarith) hx
          obtain ⟨rfl, hsu'⟩ := hvs (hbound s' hs')
            (by rw [abs_of_nonneg (by linarith [hu.2])]; linarith) hy
          have hss : s' = -s := mul_left_cancel₀ ha.1.ne' (by rw [hsu']; linarith)
          rcases hu.2.eq_or_lt with rfl | hu1
          · exact Or.inl ⟨by simpa [ha.1.ne'] using hsu, rfl, by simpa [ha.1.ne'] using hsu', rfl⟩
          · exact Or.inr ⟨rfl, rfl, hss, Or.inr ⟨by nlinarith [ha.1], rfl⟩⟩
      · rw [hnorm _ _ _ hh] at hx
        rw [hnorm _ _ _ hh'] at hy
        obtain rfl : h = 0 := by linarith
        obtain rfl : h' = 0 := by linarith
        have hz : ∀ (q : Fin (4 * k)) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
            (((1 - (0 : ℝ) / 2 : ℝ) : ℂ) * sidePoint q (a * t)) ^ (4 * k) = 1 → t = 0 := by
          intro q t ht hpow
          rw [zero_div, sub_zero, ofReal_one, one_mul] at hpow
          obtain ⟨m, hm⟩ := (sidePoint_pow_eq_one_iff q _).1 hpow
          have hm1 : |(m : ℝ)| < 1 := hm ▸ (hbound t ht).trans (by norm_num)
          have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
          rw [hm0, Int.cast_zero] at hm
          exact (mul_eq_zero.1 hm).resolve_left ha.1.ne'
        exact Or.inr (Or.inl ⟨hz p s hs hx', rfl, hz p' s' hs' hy', rfl⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, ⟨hs0, rfl⟩ | ⟨hs0, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨by simp [norm_sidePoint_eq],
        by simpa using (sidePoint_pow_eq_one_iff p 0).2 ⟨0, by simp⟩,
        by simp [norm_sidePoint_eq], by simpa using (sidePoint_pow_eq_one_iff p' 0).2 ⟨0, by simp⟩⟩)
    · have := abs_lt.1 (hbound s hs)
      exact Or.inr (Or.inl ⟨p, a * s, ⟨by nlinarith [ha.1], by linarith⟩, by simp,
        by simp [sidePoint_partner_eq, mul_neg]⟩)
    · have := abs_lt.1 (hbound s hs)
      refine Or.inr (Or.inl ⟨Z.partner p', 1 + a * s, ⟨by linarith, by nlinarith [ha.1]⟩, ?_,
        by simp [Z.partner_partner]⟩)
      simp only [zero_div, sub_zero, ofReal_one, one_mul]
      rw [show 1 + a * s = 1 - -(a * s) by ring, sidePoint_partner_eq, neg_neg]

/-- The radius in the disc of a point of a piece. -/
def discRadius (s h : ℝ) : ℝ := max |s| h

theorem discRadius_nonneg {s h : ℝ} : 0 ≤ discRadius s h :=
  le_max_of_le_left (abs_nonneg s)

/-- The place of a point of a piece between the two sides of its sector. -/
def discPlace (s h : ℝ) : ℝ := s / (|s| + h)

theorem discPlace_mem {s h : ℝ} (hh : 0 ≤ h) : discPlace s h ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, discPlace, abs_div]
  refine div_le_one_of_le₀ ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ |s| + h)]
  linarith

theorem discPlace_eq_one_iff {s h : ℝ} (hh : 0 ≤ h) :
    discPlace s h = 1 ↔ 0 < s ∧ h = 0 := by
  constructor
  · intro he
    have hS : |s| + h ≠ 0 := fun h0 => by simp [discPlace, h0] at he
    rw [discPlace, div_eq_one_iff_eq hS] at he
    have hpos : 0 ≤ s := by linarith [abs_nonneg s]
    rw [abs_of_nonneg hpos] at he hS
    exact ⟨lt_of_le_of_ne hpos fun e => hS (by linarith), by linarith⟩
  · rintro ⟨hs, rfl⟩
    rw [discPlace, abs_of_pos hs, add_zero, div_self hs.ne']

/-- The radius and the place determine the point of a piece. -/
theorem discPlace_injective {s h s' h' : ℝ} (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (h0 : discRadius s h ≠ 0) (hr : discRadius s h = discRadius s' h')
    (hθ : discPlace s h = discPlace s' h') : s = s' ∧ h = h' := by
  have key : ∀ {s h : ℝ}, 0 ≤ h → discRadius s h ≠ 0 → 0 < |s| + h ∧
      s = discPlace s h * (|s| + h) ∧ h = (|s| + h) * (1 - |discPlace s h|) ∧
      discRadius s h = (|s| + h) * max |discPlace s h| (1 - |discPlace s h|) := by
    intro s h hh h0
    have hpos : 0 < |s| + h := by
      by_contra hc
      have := abs_nonneg s
      exact h0 (by rw [discRadius, show |s| = 0 by linarith, show h = 0 by linarith, max_self])
    have e : |discPlace s h| = |s| / (|s| + h) := by
      rw [discPlace, abs_div, abs_of_pos hpos]
    refine ⟨hpos, (div_mul_cancel₀ s hpos.ne').symm, by rw [e]; field_simp; ring, ?_⟩
    rw [e, ← mul_max_of_nonneg _ _ hpos.le |>.symm, mul_div_cancel₀ _ hpos.ne', discRadius]
    congr 1
    field_simp
    ring
  obtain ⟨hp, e1, e2, e3⟩ := key hh h0
  obtain ⟨-, f1, f2, f3⟩ := key hh' (hr ▸ h0)
  have hm : 0 < max |discPlace s h| (1 - |discPlace s h|) := by
    rcases le_or_gt |discPlace s h| (1 / 2) with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  have hS : |s| + h = |s'| + h' := by
    refine mul_right_cancel₀ hm.ne' ?_
    rw [← e3, hr, f3, hθ]
  exact ⟨by rw [e1, f1, hθ, hS], by rw [e2, f2, hθ, hS]⟩

/-- The sector map. -/
def toDisc {n : ℕ} (e : Fin n ≃ Fin n)
    (w : Fin n × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(discRadius w.2.1 w.2.2 : ℂ) *
    sidePoint (e.symm w.1) ((1 + discPlace w.2.1 w.2.2) / 2), by
    rw [mem_closedBall_zero_iff, norm_mul, norm_sidePoint_eq, mul_one,
      Complex.norm_of_nonneg discRadius_nonneg]
    exact max_le (abs_le.2 w.2.1.2) w.2.2.2.2⟩

theorem continuous_toDisc {n : ℕ} (e : Fin n ≃ Fin n) : Continuous (toDisc e) := by
  refine continuous_prod_of_discrete_left.2 fun p => Continuous.subtype_mk ?_ _
  refine continuous_iff_continuousAt.2 fun w => ?_
  have hρ : Continuous fun w : ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1) =>
      discRadius (w.1 : ℝ) (w.2 : ℝ) := by unfold discRadius; fun_prop
  by_cases h0 : |(w.1 : ℝ)| + (w.2 : ℝ) = 0
  · have := abs_nonneg (w.1 : ℝ)
    have := w.2.2.1
    have hw : discRadius (w.1 : ℝ) (w.2 : ℝ) = 0 := by
      rw [discRadius, show |(w.1 : ℝ)| = 0 by linarith, show (w.2 : ℝ) = 0 by linarith, max_self]
    rw [ContinuousAt]
    simp only [hw, ofReal_zero, zero_mul]
    refine squeeze_zero_norm (fun x => le_of_eq ?_) (hw ▸ hρ.continuousAt.tendsto)
    rw [norm_mul, norm_sidePoint_eq, mul_one,
      Complex.norm_of_nonneg discRadius_nonneg]
  · refine (continuous_ofReal.comp hρ).continuousAt.mul
      (ContinuousAt.comp (g := sidePoint (e.symm p))
        (f := fun w : ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1) =>
          (1 + discPlace (w.1 : ℝ) (w.2 : ℝ)) / 2)
        (Surface.continuous_sidePoint _).continuousAt ?_)
    unfold discPlace
    refine (continuousAt_const.add ?_).div_const 2
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.div
      ((continuous_subtype_val.comp continuous_fst).abs.add
        (continuous_subtype_val.comp continuous_snd)).continuousAt h0

theorem surjective_toDisc {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) :
    Surjective (toDisc e) := by
  rintro ⟨z, hz⟩
  rw [mem_closedBall_zero_iff] at hz
  by_cases h0 : z = 0
  · refine ⟨(0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩), Subtype.ext ?_⟩
    simp [toDisc, discRadius, h0]
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set t := Int.fract (arg z / (2 * π)) * n with ht
  have ht0 : 0 ≤ t := mul_nonneg (Int.fract_nonneg _) hn.le
  have htn : t < n := by
    have := mul_lt_mul_of_pos_right (Int.fract_lt_one (arg z / (2 * π))) hn
    simpa [ht] using this
  have hj : ⌊t⌋₊ < n := (Nat.floor_lt ht0).2 htn
  set θ := 2 * (t - ⌊t⌋₊) - 1 with hθ
  have hθ1 : |θ| ≤ 1 := abs_le.2
    ⟨by linarith [Nat.floor_le ht0], by linarith [Nat.lt_floor_add_one t]⟩
  set M := max |θ| (1 - |θ|)
  have hM : 0 < M := by
    rcases le_or_gt |θ| (1 / 2) with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left (by linarith)
  set S := ‖z‖ / M with hS
  have hSθ : S * |θ| ≤ 1 := calc
    S * |θ| ≤ S * M := by gcongr; exact le_max_left _ _
    _ = ‖z‖ := div_mul_cancel₀ _ hM.ne'
    _ ≤ 1 := hz
  have hS0 : 0 < S := div_pos (norm_pos_iff.2 h0) hM
  have hh : S * (1 - |θ|) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hS0.le (by linarith), calc
    S * (1 - |θ|) ≤ S * M := by gcongr; exact le_max_right _ _
    _ = ‖z‖ := div_mul_cancel₀ _ hM.ne'
    _ ≤ 1 := hz⟩
  have habs : |S * θ| = S * |θ| := by rw [abs_mul, abs_of_pos hS0]
  refine ⟨(e ⟨⌊t⌋₊, hj⟩, ⟨S * θ, abs_le.1 (habs ▸ hSθ)⟩, ⟨_, hh⟩), Subtype.ext ?_⟩
  have hr : discRadius (S * θ) (S * (1 - |θ|)) = ‖z‖ := by
    rw [discRadius, habs, ← mul_max_of_nonneg _ _ hS0.le, div_mul_cancel₀ _ hM.ne']
  have hp : discPlace (S * θ) (S * (1 - |θ|)) = θ := by
    rw [discPlace, habs]
    field_simp
    ring
  simp only [toDisc, Equiv.symm_apply_apply, hr, hp]
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
  congr 1
  rw [sidePoint, exp_eq_exp_iff_exists_int]
  refine ⟨-⌊arg z / (2 * π)⌋, ?_⟩
  rw [show ((⟨⌊t⌋₊, hj⟩ : Fin n) : ℝ) + (1 + θ) / 2 = t by rw [hθ]; ring,
    show 2 * π * t / n = arg z - 2 * π * (⌊arg z / (2 * π)⌋ : ℝ) by
      rw [ht, Int.fract]; field_simp]
  push_cast
  ring

/-- **The fibres of the sector map.** -/
theorem toDisc_eq_iff {n : ℕ} (e : Fin n ≃ Fin n)
    (w w' : Fin n × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1)) :
    toDisc e w = toDisc e w' ↔ w = w' ∨
      ((w.2.1 : ℝ) = 0 ∧ (w.2.2 : ℝ) = 0 ∧ (w'.2.1 : ℝ) = 0 ∧ (w'.2.2 : ℝ) = 0) ∨
      ((w.2.2 : ℝ) = 0 ∧ (w'.2.2 : ℝ) = 0 ∧ (w'.2.1 : ℝ) = -w.2.1 ∧
        ((0 < (w.2.1 : ℝ) ∧ e.symm w'.1 = finRotate n (e.symm w.1)) ∨
          ((w.2.1 : ℝ) < 0 ∧ e.symm w.1 = finRotate n (e.symm w'.1)))) := by
  obtain ⟨p, ⟨s, hs⟩, ⟨h, hh⟩⟩ := w
  obtain ⟨p', ⟨s', hs'⟩, ⟨h', hh'⟩⟩ := w'
  simp only [Prod.ext_iff, Subtype.ext_iff, toDisc]
  have hmem := discPlace_mem (s := s) hh.1
  have hmem' := discPlace_mem (s := s') hh'.1
  have hneg : ∀ s, discPlace (-s) h = -discPlace s h := fun s => by
    simp [discPlace, neg_div]
  constructor
  · intro he
    have hr := congrArg norm he
    simp only [norm_mul, norm_sidePoint_eq, mul_one,
      Complex.norm_of_nonneg discRadius_nonneg] at hr
    by_cases h0 : discRadius s h = 0
    · have h0' := h0.symm.trans hr
      refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
      · exact abs_nonpos_iff.1 (h0 ▸ le_max_left |s| h)
      · exact le_antisymm (h0 ▸ le_max_right |s| h) hh.1
      · exact abs_nonpos_iff.1 (h0' ▸ le_max_left |s'| h')
      · exact le_antisymm (h0' ▸ le_max_right |s'| h') hh'.1
    rw [← hr, mul_right_inj' (ofReal_ne_zero.2 h0)] at he
    by_cases hlt : |(1 + discPlace s h) / 2 - (1 + discPlace s' h') / 2| < 1
    · obtain ⟨hp, hθ⟩ := (sidePoint_eq_iff hlt).1 he
      exact Or.inl ⟨e.symm.injective hp, discPlace_injective hh.1 hh'.1 h0 hr (by linarith)⟩
    rcases le_abs.1 (not_lt.1 hlt) with h1 | h1
    · obtain ⟨hθ, hθ'⟩ : discPlace s h = 1 ∧ discPlace s' h' = -1 :=
        ⟨by linarith [hmem.2, hmem'.1], by linarith [hmem.2, hmem'.1]⟩
      obtain ⟨hs0, rfl⟩ := (discPlace_eq_one_iff hh.1).1 hθ
      obtain ⟨hs0', rfl⟩ : 0 < -s' ∧ h' = 0 := (discPlace_eq_one_iff hh'.1).1
        (by simp [discPlace, neg_div] at hθ' ⊢; linarith)
      rw [hθ, hθ', show ((1 : ℝ) + 1) / 2 = 0 + 1 by norm_num, ← sidePoint_finRotate,
        show ((1 : ℝ) + -1) / 2 = 0 by norm_num, sidePoint_eq_iff (by norm_num)] at he
      simp only [discRadius, abs_of_pos hs0, abs_of_neg (neg_pos.1 hs0'),
        max_eq_left hs0.le, max_eq_left hs0'.le] at hr
      exact Or.inr (Or.inr ⟨rfl, rfl, by linarith, Or.inl ⟨hs0, he.1.symm⟩⟩)
    · obtain ⟨hθ, hθ'⟩ : discPlace s' h' = 1 ∧ discPlace s h = -1 :=
        ⟨by linarith [hmem'.2, hmem.1], by linarith [hmem'.2, hmem.1]⟩
      obtain ⟨hs0', rfl⟩ := (discPlace_eq_one_iff hh'.1).1 hθ
      obtain ⟨hs0, rfl⟩ : 0 < -s ∧ h = 0 := (discPlace_eq_one_iff hh.1).1
        (by simp [discPlace, neg_div] at hθ' ⊢; linarith)
      rw [hθ, hθ', show ((1 : ℝ) + 1) / 2 = 0 + 1 by norm_num, ← sidePoint_finRotate,
        show ((1 : ℝ) + -1) / 2 = 0 by norm_num, sidePoint_eq_iff (by norm_num)] at he
      simp only [discRadius, abs_of_pos hs0', abs_of_neg (neg_pos.1 hs0),
        max_eq_left hs0.le, max_eq_left hs0'.le] at hr
      exact Or.inr (Or.inr ⟨rfl, rfl, by linarith, Or.inr ⟨neg_pos.1 hs0, he.1⟩⟩)
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hor⟩)
    · rfl
    · simp [discRadius]
    · rw [show discRadius (-s) 0 = discRadius s 0 by simp [discRadius], hneg]
      congr 1
      rcases hor with ⟨hs0, he⟩ | ⟨hs0, he⟩
      · rw [(discPlace_eq_one_iff le_rfl).2 ⟨hs0, rfl⟩, he, sidePoint_finRotate]
        norm_num
      · have e1 : discPlace s 0 = -1 := by
          rw [← neg_neg (discPlace s 0), ← hneg,
            (discPlace_eq_one_iff le_rfl).2 ⟨neg_pos.2 hs0, rfl⟩]
        rw [e1, he, sidePoint_finRotate]
        norm_num

/-- **The polygon disc.**  For `0 < k` and `0 < a < 1/2` the surface less the open marked disc
and the open bands is a closed disc.  Its boundary circle is made of the arcs of the marked
circle, where `h = 1`, and the edges of the bands, where `|s| = 1`. -/
theorem exists_homeomorph_bandComplement (Z : PointedMatchedCircle k) (hk : 0 < k) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ Φ : bandComplement Z a ≃ₜ Metric.closedBall (0 : ℂ) 1, ∀ w (x : bandComplement Z a),
      (x : Z.Surface) = Surface.mk (cornerPoint (n := 4 * k) a w) →
        ‖(Φ x : ℂ)‖ = max |(w.2.1 : ℝ)| (w.2.2 : ℝ) := by
  have : NeZero (4 * k) := ⟨by omega⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨e, he⟩ := Z.exists_cyclic_order hk
  let g : Fin (4 * k) × ↥(Icc (-1 : ℝ) 1) × ↥(Icc (0 : ℝ) 1) → bandComplement Z a :=
    fun w => ⟨Surface.mk (cornerPoint a w), range_cornerPoint ha.1 ▸ mem_range_self w⟩
  have hgs : Surjective g := fun ⟨x, hx⟩ => by
    obtain ⟨w, hw⟩ := (range_cornerPoint ha.1).symm ▸ hx
    exact ⟨w, Subtype.ext hw⟩
  have hgc : Continuous g :=
    (Surface.continuous_mk.comp (continuous_cornerPoint a)).subtype_mk _
  have hgm : IsClosedMap g := fun K hK => by
    have h := Surface.isClosedMap_mk (Z := Z) _ ((continuous_cornerPoint a).isClosedMap K hK)
    rw [← Subtype.val_injective.preimage_image (g '' K), image_image]
    rw [image_image] at h
    exact h.preimage continuous_subtype_val
  have hf := continuous_toDisc e
  obtain ⟨Φ, hΦ⟩ := (hgm.isQuotientMap hgc hgs).exists_homeomorph
    (hf.isClosedMap.isQuotientMap hf (surjective_toDisc e)) fun w w' => by
      rw [toDisc_eq_iff, Subtype.ext_iff, mk_cornerPoint_eq_iff ha]
      simp only [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply]
  refine ⟨Φ, fun w x hx => ?_⟩
  rw [show x = g w from Subtype.ext hx, hΦ]
  simp only [toDisc, norm_mul, norm_sidePoint_eq, mul_one]
  exact Complex.norm_of_nonneg discRadius_nonneg

end BorderedFloer.PointedMatchedCircle
