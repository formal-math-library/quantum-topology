/-
The body of the model is a ball, which meets the axis in intervals.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Handlebody
import Canon.Lemmas.BranchedCover.FlatChart
import Canon.Lemmas.Topology.StarGauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The body of the model

Seen from the point `u = 3 (g + 1)² / 4` of the axis `v = 0`, `x = 0`, the body is star-shaped,
so the translated body is carried onto the unit ball along the rays.  The axis `w = 0` meets the
interior in `g + 1` intervals, each inside a tube in which it is the axis of a flat chart, and
its complement in the interior is path-connected.

## Main results

* `BranchedCover.BridgeModel.exists_homeomorph_ball`: the ball.
* `BranchedCover.BridgeModel.exists_flatChart_interval`: the tubes.
* `BranchedCover.BridgeModel.isPathConnected_interior_diff_axis`.
-/

open Set Metric

noncomputable section

namespace BranchedCover.BridgeModel

/-- The height of the point from which the body is star-shaped. -/
def apex (g : ℕ) : ℝ := 3 * ((g : ℝ) + 1) ^ 2 / 4

theorem apex_pos (g : ℕ) : 0 < apex g := by unfold apex; positivity

/-- The coordinates of space centred at the apex: `(x, v, u - apex)`. -/
def centred (g : ℕ) : (ℂ × ℝ) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.2, q.1.im, q.1.re - apex g]
  invFun y := (⟨y 2 + apex g, y 1⟩, y 0)
  left_inv q := Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun y : EuclideanSpace ℝ (Fin 3) => y 2 + apex g) (by fun_prop)
        (g := fun y => y 1) (by fun_prop)) :)

/-- The part of the body with the strict inequalities. -/
def openBody (g : ℕ) : Set (ℂ × ℝ) :=
  {q | q.1.re < (g + 1) ^ 2 - q.2 ^ 2 ∧ 4 * q.1.im ^ 2 - 1 / 16 < q.1.re ∧
    ∀ k : ℕ, k < g → 1 / 16 - (q.2 - k) ^ 2 < q.1.re}

theorem isOpen_openBody (g : ℕ) : IsOpen (openBody g) := by
  have hset : openBody g = {q : ℂ × ℝ | q.1.re < (g + 1) ^ 2 - q.2 ^ 2} ∩
      ({q | 4 * q.1.im ^ 2 - 1 / 16 < q.1.re} ∩
        ⋂ k ∈ Finset.range g, {q | 1 / 16 - (q.2 - k) ^ 2 < q.1.re}) := by
    ext
    simp [openBody]
  exact hset ▸ (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_biInter_finset fun k _ =>
      isOpen_lt (by fun_prop) (by fun_prop)))

theorem openBody_subset (g : ℕ) : openBody g ⊆ body g :=
  fun _ h => ⟨h.1.le, h.2.1.le, fun k hk => (h.2.2 k hk).le⟩

/-- The point at the parameter `t` of the segment from the apex. -/
def towards (g : ℕ) (t : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  (⟨(1 - t) * apex g + t * q.1.re, t * q.1.im⟩, t * q.2)

/-- The segments from the apex end at their first point of the frontier. -/
theorem towards_mem_openBody {g : ℕ} {q : ℂ × ℝ} (hq : q ∈ body g) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : towards g t q ∈ openBody g := by
  obtain ⟨h1, h2, h3⟩ := hq
  obtain ⟨t0, t1⟩ := ht
  set R : ℝ := (g : ℝ) + 1 with hR
  set x := q.2
  set u := q.1.re
  set v := q.1.im
  have hu : -(1 / 16) ≤ u := by nlinarith [sq_nonneg v]
  have ha : apex g = 3 * R ^ 2 / 4 := rfl
  have hRpos : 0 < R := by positivity
  have ht' : 0 < 1 - t := by linarith
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · show (1 - t) * apex g + t * u < R ^ 2 - (t * x) ^ 2
    have : t * u ≤ t * (R ^ 2 - x ^ 2) := mul_le_mul_of_nonneg_left h1 t0
    have hx : (t * x) ^ 2 ≤ t * x ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
    rw [ha]
    nlinarith [mul_pos ht' (show (0 : ℝ) < R ^ 2 by positivity)]
  · show 4 * (t * v) ^ 2 - 1 / 16 < (1 - t) * apex g + t * u
    have : t * (4 * v ^ 2 - 1 / 16) ≤ t * u := mul_le_mul_of_nonneg_left h2 t0
    have hv : (t * v) ^ 2 ≤ t * v ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg v)
    nlinarith [mul_pos ht' (apex_pos g)]
  · show 1 / 16 - (t * x - k) ^ 2 < (1 - t) * apex g + t * u
    rcases lt_or_ge (1 / 16 - (t * x - k) ^ 2) (-(1 / 16)) with hlow | hnear
    · nlinarith [mul_le_mul_of_nonneg_left hu t0, mul_pos ht' (apex_pos g)]
    · have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      have hR2 : 2 ≤ R := by linarith
      have hx : |x| ≤ R + 1 / 32 := by
        rw [← abs_of_nonneg (show 0 ≤ R + 1 / 32 by positivity), ← sq_le_sq]
        nlinarith
      have htx : |t * x| ≤ k + 2 / 5 := by
        have h4 : |t * x - k| ≤ 2 / 5 := by
          rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 / 5 by norm_num), ← sq_le_sq]
          nlinarith
        obtain ⟨h5, h6⟩ := abs_le.1 h4
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hprod : t * x ^ 2 ≤ (k + 2 / 5) * (R + 1 / 32) := by
        calc t * x ^ 2 = (t * x) * x := by ring
          _ ≤ |t * x| * |x| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ _ := mul_le_mul htx hx (abs_nonneg _) (by positivity)
      have key : 1 / 16 - k ^ 2 + t * x ^ 2 < apex g := by
        rw [ha]
        nlinarith [sq_nonneg ((k : ℝ) - (R + 1 / 32) / 2)]
      nlinarith [mul_lt_mul_of_pos_left key ht', mul_le_mul_of_nonneg_left (h3 k hk) t0]

theorem apex_mem_openBody (g : ℕ) : ((apex g : ℂ), (0 : ℝ)) ∈ openBody g := by
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · simp only [Complex.ofReal_re]
    rw [apex]
    nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  · simp only [Complex.ofReal_re, Complex.ofReal_im]
    linarith [apex_pos g]
  · simp only [Complex.ofReal_re]
    rw [apex]
    nlinarith [sq_nonneg (k : ℝ), (g.cast_nonneg : (0 : ℝ) ≤ g)]

/-- The interior of the body is its part with strict inequalities. -/
theorem interior_body (g : ℕ) : interior (body g) = openBody g := by
  refine Subset.antisymm (fun q hq => ?_)
    (interior_maximal (openBody_subset g) (isOpen_openBody g))
  -- a point a little beyond `q` on the ray from the apex is in the body
  let beyond : ℝ → ℂ × ℝ := fun c =>
    (⟨c * q.1.re + (1 - c) * apex g, c * q.1.im⟩, c * q.2)
  have hc : Continuous beyond := by
    refine Continuous.prodMk ?_ (by fun_prop)
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun c : ℝ => c * q.1.re + (1 - c) * apex g) (by fun_prop)
        (g := fun c => c * q.1.im) (by fun_prop)) :)
  have hb : beyond 1 = q := Prod.ext (Complex.ext (by simp [beyond]) (by simp [beyond]))
    (by simp [beyond])
  have he : ∀ᶠ c in nhds (1 : ℝ), beyond c ∈ body g :=
    hc.tendsto' 1 _ hb |>.eventually
      (Filter.mem_of_superset (isOpen_interior.mem_nhds hq) interior_subset)
  obtain ⟨c, hcK, hc1⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have hc0 : c ≠ 0 := (lt_trans one_pos hc1).ne'
  have hq' : towards g c⁻¹ (beyond c) = q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · show (1 - c⁻¹) * apex g + c⁻¹ * (c * q.1.re + (1 - c) * apex g) = q.1.re
      field_simp
      ring
    · show c⁻¹ * (c * q.1.im) = q.1.im
      field_simp
    · show c⁻¹ * (c * q.2) = q.2
      field_simp
  exact hq' ▸ towards_mem_openBody hcK
    ⟨inv_nonneg.2 (lt_trans one_pos hc1).le, inv_lt_one_of_one_lt₀ hc1⟩

/-- **The body is a ball**, along the rays from the apex. -/
theorem exists_homeomorph_ball (g : ℕ) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      ((centred g).trans Φ) ⁻¹' closedBall 0 1 = body g ∧
      ((centred g).trans Φ) ⁻¹' ball 0 1 = openBody g ∧
      ∀ y, Φ y = (‖Φ y‖ / ‖y‖) • y := by
  set K := centred g '' body g with hK
  have hKi : interior K = centred g '' openBody g := by
    rw [hK, ← (centred g).image_interior, interior_body]
  have htow : ∀ q t, t • centred g q = centred g (towards g t q) := fun q t => by
    ext i
    fin_cases i <;> simp [centred, towards]
    ring
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior K := by
    rw [hKi]
    refine ⟨_, apex_mem_openBody g, ?_⟩
    ext i
    fin_cases i <;> simp [centred]
  obtain ⟨Φ, hΦK, hΦf, hΦd⟩ := StarGauge.exists_homeomorph_of_isCompact
    ((isCompact_body g).image (centred g).continuous) h0 (by
      rintro _ ⟨q, hq, rfl⟩ t ht
      rw [hKi, htow]
      exact mem_image_of_mem _ (towards_mem_openBody hq ht))
  have hball : Φ '' interior K = ball 0 1 := by
    rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, ← hΦK,
      Φ.image_interior]
  refine ⟨Φ, ?_, ?_, hΦd⟩
  · rw [show ((centred g).trans Φ : ℂ × ℝ → _) = Φ ∘ centred g from rfl, preimage_comp, ← hΦK,
      Φ.injective.preimage_image, (centred g).injective.preimage_image]
  · rw [show ((centred g).trans Φ : ℂ × ℝ → _) = Φ ∘ centred g from rfl, preimage_comp, ← hball,
      Φ.injective.preimage_image, hKi, (centred g).injective.preimage_image]

/-! ### The axis -/

/-- The left end of the `i`-th interval. -/
def leftEnd (g : ℕ) (i : Fin (g + 1)) : ℝ := if (i : ℕ) = 0 then -(g + 1) else i - 3 / 4

/-- The right end of the `i`-th interval. -/
def rightEnd (g : ℕ) (i : Fin (g + 1)) : ℝ := if (i : ℕ) = g then g + 1 else i - 1 / 4

theorem leftEnd_lt_rightEnd (g : ℕ) (i : Fin (g + 1)) : leftEnd g i < rightEnd g i := by
  have hi : (i : ℝ) ≤ g := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold leftEnd rightEnd
  split <;> split <;> linarith

/-- Inside an interval the humps stay below the axis by the distance to its ends. -/
theorem hump_le_of_mem_interval {g : ℕ} {i : Fin (g + 1)} {x : ℝ}
    (hx : x ∈ Icc (leftEnd g i) (rightEnd g i)) {k : ℕ} (hk : k < g) :
    1 / 16 - (x - k) ^ 2 ≤ -(min (x - leftEnd g i) (rightEnd g i - x) / 2) := by
  set d := min (x - leftEnd g i) (rightEnd g i - x) with hd
  have hd0 : 0 ≤ d := le_min (by linarith [hx.1]) (by linarith [hx.2])
  have hdist : 1 / 4 + d ≤ |x - k| := by
    rcases lt_or_ge k (i : ℕ) with hki | hki
    · have h1 : (k : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hki
      have h2 : leftEnd g i = (i : ℕ) - 3 / 4 := by
        rw [leftEnd, if_neg (by omega)]
      have h3 := min_le_left (x - leftEnd g i) (rightEnd g i - x)
      exact le_trans (by linarith) (le_abs_self _)
    · have h1 : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast hki
      have h2 : rightEnd g i = (i : ℕ) - 1 / 4 := by
        rw [rightEnd, if_neg (by omega)]
      have h3 := min_le_right (x - leftEnd g i) (rightEnd g i - x)
      exact le_trans (by linarith) (neg_le_abs _)
  nlinarith [sq_abs (x - k), mul_self_le_mul_self (by positivity) hdist]

theorem interval_subset_outer {g : ℕ} (i : Fin (g + 1)) :
    -((g : ℝ) + 1) ≤ leftEnd g i ∧ rightEnd g i ≤ g + 1 := by
  have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  unfold leftEnd rightEnd
  constructor <;> split <;> linarith

/-- The points of the axis inside the body, and those of its closed part. -/
theorem axis_mem_body_iff (g : ℕ) (x : ℝ) :
    (((0 : ℂ), x) ∈ body g ↔ ∃ i, x ∈ Icc (leftEnd g i) (rightEnd g i)) ∧
      (((0 : ℂ), x) ∈ openBody g ↔ ∃ i, x ∈ Ioo (leftEnd g i) (rightEnd g i)) := by
  have hR : (0 : ℝ) < g + 1 := by positivity
  -- the index of the interval: the number of humps to the left
  have hex : ∀ (P : Prop), (∀ k : ℕ, k < g → (x - k) ^ 2 ≥ 1 / 16) → x ^ 2 ≤ ((g : ℝ) + 1) ^ 2 →
      (∀ i : Fin (g + 1), x ∈ Icc (leftEnd g i) (rightEnd g i) → P) → P := by
    intro P hh hx2 hP
    obtain ⟨hxl, hxr⟩ := abs_le.1 (abs_le_of_sq_le_sq hx2 hR.le)
    have hout : ∀ k : ℕ, k < g → x ≤ k - 1 / 4 ∨ (k : ℝ) + 1 / 4 ≤ x := fun k hk => by
      rcases le_or_gt x k with h | h
      · exact .inl (by nlinarith [hh k hk])
      · exact .inr (by nlinarith [hh k hk])
    classical
    by_cases hall : ∀ k : ℕ, k < g → (k : ℝ) + 1 / 4 ≤ x
    · refine hP ⟨g, Nat.lt_succ_self g⟩ ⟨?_, ?_⟩
      · unfold leftEnd
        split
        · exact hxl
        · rename_i hg
          have hpos : 1 ≤ g := Nat.one_le_iff_ne_zero.2 hg
          have := hall (g - 1) (by omega)
          rw [Nat.cast_sub hpos, Nat.cast_one] at this
          simp only
          linarith
      · rw [rightEnd, if_pos rfl]
        exact hxr
    · push Not at hall
      obtain ⟨hkg, hkx⟩ := Nat.find_spec hall
      refine hP ⟨Nat.find hall, hkg.trans (Nat.lt_succ_self g)⟩ ⟨?_, ?_⟩
      · unfold leftEnd
        split
        · exact hxl
        · rename_i h0
          have hpos : 1 ≤ Nat.find hall := Nat.one_le_iff_ne_zero.2 h0
          have hmin := Nat.find_min hall (show Nat.find hall - 1 < Nat.find hall by omega)
          push Not at hmin
          have := hmin (by omega)
          rw [Nat.cast_sub hpos, Nat.cast_one] at this
          simp only
          linarith
      · rw [rightEnd, if_neg (show Nat.find hall ≠ g from hkg.ne)]
        rcases hout _ hkg with h | h
        · exact h
        · linarith
  constructor
  · constructor
    · rintro ⟨h1, -, h3⟩
      simp only [Complex.zero_re] at h1 h3
      exact hex _ (fun k hk => by linarith [h3 k hk]) (by linarith) fun i hi => ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hl, hr⟩ := interval_subset_outer i
      refine ⟨?_, by simp, fun k hk => ?_⟩
      · simp only [Complex.zero_re]
        nlinarith [hi.1, hi.2]
      · have := hump_le_of_mem_interval hi hk
        have hd0 : 0 ≤ min (x - leftEnd g i) (rightEnd g i - x) :=
          le_min (by linarith [hi.1]) (by linarith [hi.2])
        simp only [Complex.zero_re]
        linarith
  · constructor
    · rintro ⟨h1, -, h3⟩
      simp only [Complex.zero_re] at h1 h3
      refine hex _ (fun k hk => by linarith [h3 k hk]) (by linarith) fun i hi => ⟨i, ?_, ?_⟩
      · refine lt_of_le_of_ne hi.1 fun he => ?_
        unfold leftEnd at he
        split at he
        · nlinarith
        · rename_i h0
          have hpos : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 h0
          have hlt : (i : ℕ) - 1 < g := by omega
          have := h3 _ hlt
          rw [Nat.cast_sub hpos, Nat.cast_one, ← he] at this
          norm_num at this
      · refine lt_of_le_of_ne hi.2 fun he => ?_
        unfold rightEnd at he
        split at he
        · nlinarith
        · have := h3 (i : ℕ) (by omega)
          rw [he] at this
          norm_num at this
    · rintro ⟨i, hi⟩
      obtain ⟨hl, hr⟩ := interval_subset_outer i
      refine ⟨?_, by norm_num, fun k hk => ?_⟩
      · simp only [Complex.zero_re]
        nlinarith [hi.1, hi.2]
      · have := hump_le_of_mem_interval (Ioo_subset_Icc_self hi) hk
        have hd0 : 0 < min (x - leftEnd g i) (rightEnd g i - x) :=
          lt_min (by linarith [hi.1]) (by linarith [hi.2])
        simp only [Complex.zero_re]
        linarith

/-- Different intervals are disjoint. -/
theorem eq_of_mem_interval {g : ℕ} {i j : Fin (g + 1)} {x : ℝ}
    (hi : x ∈ Icc (leftEnd g i) (rightEnd g i)) (hj : x ∈ Icc (leftEnd g j) (rightEnd g j)) :
    i = j := by
  suffices h : ∀ i j : Fin (g + 1), i < j → rightEnd g i < leftEnd g j by
    rcases lt_trichotomy i j with hij | hij | hij
    · linarith [h i j hij, hi.2, hj.1]
    · exact hij
    · linarith [h j i hij, hj.2, hi.1]
  intro i j hij
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Fin.lt_def.1 hij)
  have hi' : (i : ℕ) ≠ g := by have := Fin.lt_def.1 hij; omega
  have hj' : (j : ℕ) ≠ 0 := by have := Fin.lt_def.1 hij; omega
  rw [rightEnd, if_neg hi', leftEnd, if_neg hj']
  linarith

/-- The radius of the tube round the `i`-th interval. -/
def tubeRadius (g : ℕ) (i : Fin (g + 1)) (x : ℝ) : ℝ :=
  min (1 / 32) (min (x - leftEnd g i) (rightEnd g i - x) / 4)

/-- **The tubes.**  Each interval of the axis in the open body lies in an open part of it that
meets the axis only in this interval and is space, with the axis straight. -/
theorem exists_flatChart_interval (g : ℕ) (i : Fin (g + 1)) :
    ∃ c : FlatChart (openBody g) {q : openBody g | (q : ℂ × ℝ).1 = 0},
      ∀ q : openBody g, (q : ℂ × ℝ).1 = 0 →
        (q : ℂ × ℝ).2 ∈ Ioo (leftEnd g i) (rightEnd g i) → q ∈ c.source := by
  set lo := leftEnd g i
  set hi := rightEnd g i
  have hlh : lo < hi := leftEnd_lt_rightEnd g i
  have hr : ∀ x ∈ Ioo lo hi, 0 < tubeRadius g i x := fun x hx =>
    lt_min (by norm_num) (div_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)) (by norm_num))
  let T : Set (openBody g) :=
    {q | (q : ℂ × ℝ).2 ∈ Ioo lo hi ∧ ‖(q : ℂ × ℝ).1‖ < tubeRadius g i (q : ℂ × ℝ).2}
  have hT : ∀ w : ℂ, ∀ x ∈ Ioo lo hi, ‖w‖ < tubeRadius g i x → (w, x) ∈ openBody g := by
    intro w x hx hw
    obtain ⟨hl, hr'⟩ := interval_subset_outer i
    have hd0 : 0 < min (x - lo) (hi - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
    have h32 : ‖w‖ < 1 / 32 := hw.trans_le (min_le_left _ _)
    have hd4 : ‖w‖ < min (x - lo) (hi - x) / 4 := hw.trans_le (min_le_right _ _)
    obtain ⟨hre1, hre2⟩ := abs_le.1 (Complex.abs_re_le_norm w)
    obtain ⟨him1, him2⟩ := abs_le.1 (Complex.abs_im_le_norm w)
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · show w.re < ((g : ℝ) + 1) ^ 2 - x ^ 2
      have hg : (1 : ℝ) ≤ g + 1 := by simp
      nlinarith [min_le_left (x - lo) (hi - x), min_le_right (x - lo) (hi - x)]
    · show 4 * w.im ^ 2 - 1 / 16 < w.re
      nlinarith
    · have := hump_le_of_mem_interval (Ioo_subset_Icc_self hx) hk
      show 1 / 16 - (x - k) ^ 2 < w.re
      linarith
  have hrc : Continuous (tubeRadius g i) := by unfold tubeRadius; fun_prop
  have hTo : IsOpen T :=
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm
        (hrc.comp (continuous_snd.comp continuous_subtype_val)))
  let V : OpenPartialHomeomorph ℝ ℝ :=
    OpenPartialHomeomorph.univBall ((lo + hi) / 2) ((hi - lo) / 2)
  have hVt : V.target = Ioo lo hi := by
    rw [OpenPartialHomeomorph.univBall_target _ (by linarith), Real.ball_eq_Ioo]
    congr 1 <;> ring
  let L : Ioo lo hi ≃ₜ ℝ := (((Homeomorph.Set.univ ℝ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _).symm)).trans
      (V.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hVt))).symm
  let U : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  let e : T ≃ₜ ℂ × ℝ :=
    { toFun := fun q => (U.symm ⟨(tubeRadius g i q.1.1.2)⁻¹ • q.1.1.1, by
          have h := hr _ q.2.1
          rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_lt_iff₀ h,
            mul_one]
          exact q.2.2⟩, L ⟨q.1.1.2, q.2.1⟩)
      invFun := fun p =>
        ⟨⟨(tubeRadius g i (L.symm p.2) • (U p.1 : ℂ), (L.symm p.2 : ℝ)),
          hT _ _ (L.symm p.2).2 (by
            rw [norm_smul, Real.norm_of_nonneg (hr _ (L.symm p.2).2).le]
            exact mul_lt_of_lt_one_right (hr _ (L.symm p.2).2) (mem_ball_zero_iff.1 (U p.1).2))⟩,
          (L.symm p.2).2, by
            show ‖tubeRadius g i (L.symm p.2) • (U p.1 : ℂ)‖ < tubeRadius g i (L.symm p.2)
            rw [norm_smul, Real.norm_of_nonneg (hr _ (L.symm p.2).2).le]
            exact mul_lt_of_lt_one_right (hr _ (L.symm p.2).2) (mem_ball_zero_iff.1 (U p.1).2)⟩
      left_inv := fun q => by
        refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
        · simp [(hr _ q.2.1).ne']
        · simp
      right_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        show U.symm _ = p.1
        rw [U.symm_apply_eq]
        refine Subtype.ext ?_
        simp [(hr _ (L.symm p.2).2).ne']
      continuous_toFun := by
        have h1 : Continuous fun q : T => q.1.1.2 := by fun_prop
        refine (U.symm.continuous.comp (Continuous.subtype_mk ?_ _)).prodMk
          (L.continuous.comp (h1.subtype_mk _))
        exact ((hrc.comp h1).inv₀ fun q => (hr _ q.2.1).ne').smul (by fun_prop)
      continuous_invFun := by
        have h1 : Continuous fun p : ℂ × ℝ => (L.symm p.2 : ℝ) := by fun_prop
        have h2 : Continuous fun p : ℂ × ℝ => (U p.1 : ℂ) := by fun_prop
        exact ((((hrc.comp h1).smul h2).prodMk h1).subtype_mk _).subtype_mk _ }
  refine ⟨⟨T, hTo, e, fun q => ?_⟩, fun q hq hx => ⟨hx, ?_⟩⟩
  · show q.1.1.1 = 0 ↔ U.symm _ = 0
    rw [U.symm_apply_eq, Subtype.ext_iff, Homeomorph.coe_unitBall_apply_zero]
    simp [(hr _ q.2.1).ne']
  · rw [hq, norm_zero]
    exact hr _ hx

/-- The open body without the axis is path-connected. -/
theorem isPathConnected_interior_diff_axis (g : ℕ) :
    IsPathConnected (openBody g \ {q | q.1 = 0}) := by
  have happ : ((apex g : ℂ), (0 : ℝ)) ∈ openBody g \ {q | q.1 = 0} :=
    ⟨apex_mem_openBody g, fun h => (apex_pos g).ne' (by simpa using congrArg Complex.re h)⟩
  refine ⟨_, happ, fun {q} hq => ?_⟩
  -- segments from the apex miss the axis unless their other end is on its plane and below it
  have key : ∀ p : ℂ × ℝ, p ∈ openBody g → (p.1.im = 0 → 0 < p.1.re) →
      JoinedIn (openBody g \ {q | q.1 = 0}) ((apex g : ℂ), (0 : ℝ)) p := by
    intro p hp hax
    refine JoinedIn.ofLine (f := fun t => towards g t p) ?_ ?_ ?_ ?_
    · refine (Continuous.prodMk ?_ (by fun_prop)).continuousOn
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (f := fun t : ℝ => (1 - t) * apex g + t * p.1.re) (by fun_prop)
          (g := fun t => t * p.1.im) (by fun_prop)) :)
    · exact Prod.ext (Complex.ext (by simp [towards]) (by simp [towards])) (by simp [towards])
    · exact Prod.ext (Complex.ext (by simp [towards]) (by simp [towards])) (by simp [towards])
    · rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
      refine ⟨?_, fun h0 => ?_⟩
      · rcases t1.lt_or_eq with h | rfl
        · exact towards_mem_openBody (openBody_subset g hp) ⟨t0, h⟩
        · convert hp using 1
          exact Prod.ext (Complex.ext (by simp [towards]) (by simp [towards])) (by simp [towards])
      · have h1 := congrArg Complex.re (show (towards g t p).1 = 0 from h0)
        have h2 := congrArg Complex.im (show (towards g t p).1 = 0 from h0)
        simp only [towards, Complex.zero_re, Complex.zero_im] at h1 h2
        rcases mul_eq_zero.1 h2 with rfl | him
        · linarith [apex_pos g]
        · have hpos := hax him
          rcases t0.lt_or_eq with ht | rfl
          · nlinarith [mul_nonneg (sub_nonneg.2 t1) (apex_pos g).le, mul_pos ht hpos]
          · linarith [apex_pos g]
  by_cases h : q.1.im = 0 → 0 < q.1.re
  · exact key q hq.1 h
  push Not at h
  obtain ⟨him, hre⟩ := h
  have hre' : q.1.re < 0 := hre.lt_of_ne fun e => hq.2 (Complex.ext e him)
  -- first leave the plane of the axis
  have hc : Continuous fun s : ℝ => ((⟨q.1.re, s⟩ : ℂ), q.2) := by
    refine Continuous.prodMk ?_ continuous_const
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id) :)
  have h0 : ((⟨q.1.re, (0 : ℝ)⟩ : ℂ), q.2) ∈ openBody g := by
    rw [← him, Complex.eta]
    exact hq.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((isOpen_openBody g).preimage hc) 0 h0
  have hmem : ∀ s ∈ Icc (0 : ℝ) (δ / 2), ((⟨q.1.re, s⟩ : ℂ), q.2) ∈ openBody g := fun s hs =>
    hball (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs.1]; linarith [hs.2])
  refine (key _ (hmem (δ / 2) ⟨by linarith, le_rfl⟩) fun h => absurd h (by
    show δ / 2 ≠ 0
    positivity)).trans ?_
  refine JoinedIn.symm (JoinedIn.ofLine (f := fun t : ℝ => ((⟨q.1.re, t * (δ / 2)⟩ : ℂ), q.2)) ?_ ?_ ?_ ?_)
  · exact (hc.comp (continuous_id.mul continuous_const)).continuousOn
  · simp only [zero_mul]
    rw [← him, Complex.eta]
  · simp
  · rintro _ ⟨t, ⟨t0, t1⟩, rfl⟩
    exact ⟨hmem _ ⟨by positivity, mul_le_of_le_one_left (by linarith) t1⟩,
      fun h => hre'.ne (congrArg Complex.re h)⟩

end BranchedCover.BridgeModel
