import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Band

/-!
# The coordinates along a tubed stage

Along a disc, a tube and a torus the thickening coordinate moves the points of the two flat pieces
radially off the foot circles and those of the tube off its ends, so that it is one coordinate
across the two corners.

## Main results

* `DiscEmbedding.StageEmbedding.radialShift_injective`, `DiscEmbedding.StageEmbedding.corner_eq`:
  the coordinates are injective.
-/

open Set Metric Complex
open scoped Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

/-- How much a point at distance `r` from a centre is moved: fully at distance `r₀`, not at all
from `r₀ + w` on. -/
def shiftProfile (r₀ w r : ℝ) : ℝ := max 0 (1 - (r - r₀) / w)

/-- The radial move by `T` about the origin. -/
def radialShift (r₀ w T : ℝ) (a : ℂ) : ℂ :=
  a + (T * shiftProfile r₀ w ‖a‖ / max ‖a‖ r₀) • a

variable {r₀ w T T' t : ℝ}

theorem continuous_radialShift (hr : 0 < r₀) (w : ℝ) :
    Continuous fun q : ℝ × ℂ => radialShift r₀ w q.1 q.2 := by
  unfold radialShift shiftProfile
  exact continuous_snd.add (((continuous_fst.mul (by fun_prop)).div (by fun_prop)
    fun q => (hr.trans_le (le_max_right _ _)).ne').smul continuous_snd)

theorem shiftProfile_mem (hw : 0 < w) {r : ℝ} (hr : r₀ ≤ r) :
    shiftProfile r₀ w r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (sub_nonneg.2 hr) hw.le))⟩

theorem shiftProfile_self (r₀ w : ℝ) : shiftProfile r₀ w r₀ = 1 := by simp [shiftProfile]

theorem shiftProfile_of_le (hw : 0 < w) {r : ℝ} (hr : r₀ + w ≤ r) :
    shiftProfile r₀ w r = 0 := by
  refine max_eq_left (sub_nonpos.2 ?_)
  rw [le_div_iff₀ hw]
  linarith

@[simp] theorem radialShift_zero (r₀ w : ℝ) (a : ℂ) : radialShift r₀ w 0 a = a := by
  simp [radialShift]

theorem radialShift_of_le (hw : 0 < w) {a : ℂ} (ha : r₀ + w ≤ ‖a‖) (T : ℝ) :
    radialShift r₀ w T a = a := by
  simp [radialShift, shiftProfile_of_le hw ha]

theorem radialShift_of_norm_eq (r₀ w T : ℝ) {a : ℂ} (ha : ‖a‖ = r₀) :
    radialShift r₀ w T a = (1 + T / r₀) • a := by
  rw [radialShift, ha, shiftProfile_self, max_self, mul_one, add_smul, one_smul]

theorem strictMono_shift (hw : 0 < w) (hT : |T| < w) :
    StrictMono fun r => r + T * shiftProfile r₀ w r := fun a b hab => by
  have h : |shiftProfile r₀ w b - shiftProfile r₀ w a| ≤ (b - a) / w := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans_eq ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show 1 - (b - r₀) / w - (1 - (a - r₀) / w) = -((b - a) / w) by ring, abs_neg,
      abs_of_pos (div_pos (sub_pos.2 hab) hw)]
  have h2 : |T * (shiftProfile r₀ w b - shiftProfile r₀ w a)| < b - a := by
    rw [abs_mul]
    calc |T| * |shiftProfile r₀ w b - shiftProfile r₀ w a| ≤ |T| * ((b - a) / w) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg T)
      _ < w * ((b - a) / w) := mul_lt_mul_of_pos_right hT (div_pos (sub_pos.2 hab) hw)
      _ = b - a := mul_div_cancel₀ _ hw.ne'
  show a + T * shiftProfile r₀ w a < b + T * shiftProfile r₀ w b
  nlinarith [(abs_lt.1 h2).1]

theorem radialShift_eq_smul (hr : 0 < r₀) {a : ℂ} (ha : r₀ ≤ ‖a‖) :
    radialShift r₀ w T a = ((‖a‖ + T * shiftProfile r₀ w ‖a‖) / ‖a‖) • a := by
  rw [radialShift, max_eq_left ha, add_div, div_self (hr.trans_le ha).ne', add_smul, one_smul]

theorem norm_radialShift (hw : 0 < w) (hTw : |T| < w) (hTr : |T| < r₀) {a : ℂ}
    (ha : r₀ ≤ ‖a‖) : ‖radialShift r₀ w T a‖ = ‖a‖ + T * shiftProfile r₀ w ‖a‖ := by
  have hr : 0 < r₀ := (abs_nonneg T).trans_lt hTr
  have h1 : 0 < ‖a‖ + T * shiftProfile r₀ w ‖a‖ := by
    have := (strictMono_shift (r₀ := r₀) hw hTw).monotone ha
    simp only [shiftProfile_self, mul_one] at this
    linarith [(abs_lt.1 hTr).1]
  rw [radialShift_eq_smul hr ha, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h1, abs_norm,
    div_mul_cancel₀ _ (hr.trans_le ha).ne']

theorem norm_radialShift_sub_le (hw : 0 < w) {a : ℂ} (hr : 0 < r₀) (ha : r₀ ≤ ‖a‖) (T : ℝ) :
    ‖radialShift r₀ w T a - a‖ ≤ |T| := by
  obtain ⟨h1, h2⟩ := shiftProfile_mem hw ha
  rw [radialShift, add_sub_cancel_left, max_eq_left ha, norm_smul, Real.norm_eq_abs, abs_div,
    abs_norm, div_mul_cancel₀ _ (hr.trans_le ha).ne', abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_right (abs_nonneg T) h2

theorem radialShift_injective (hw : 0 < w) (hTw : |T| < w) (hTr : |T| < r₀) {a b : ℂ}
    (ha : r₀ ≤ ‖a‖) (hb : r₀ ≤ ‖b‖) (h : radialShift r₀ w T a = radialShift r₀ w T b) : a = b := by
  have hn := congrArg norm h
  rw [norm_radialShift hw hTw hTr ha, norm_radialShift hw hTw hTr hb] at hn
  have he : ‖a‖ = ‖b‖ := (strictMono_shift (r₀ := r₀) hw hTw).injective hn
  have hr : 0 < r₀ := (abs_nonneg T).trans_lt hTr
  have hpos : 0 < ‖b‖ + T * shiftProfile r₀ w ‖b‖ := by
    have := (strictMono_shift (r₀ := r₀) hw hTw).monotone hb
    simp only [shiftProfile_self, mul_one] at this
    linarith [(abs_lt.1 hTr).1]
  rw [radialShift_eq_smul hr ha, radialShift_eq_smul hr hb, he] at h
  exact smul_right_injective ℂ (div_pos hpos (hr.trans_le hb)).ne' h

/-- A point of a flat piece is one of the tube only at the corner, with the same coordinate: `T`
is that of the flat piece, `t` the distance of the point of the tube from that end. -/
theorem corner_eq (hw : 0 < w) (hTw : |T| < w) (hTr : |T| < r₀) (hTr' : |T'| < r₀) {h : ℝ}
    (hh : 0 < h) (hT' : 2 * T' < h) (ht : 0 ≤ t) {a b : ℂ} (ha : r₀ ≤ ‖a‖) (hb : ‖b‖ = r₀)
    (he : radialShift r₀ w T a = radialShift r₀ w T' b) (hf : T = t + T' * (1 - 2 * t / h)) :
    a = b ∧ t = 0 ∧ T = T' := by
  have hr : 0 < r₀ := (abs_nonneg T).trans_lt hTr
  have hnb : ‖radialShift r₀ w T' b‖ = r₀ + T' := by
    rw [radialShift_of_norm_eq r₀ w T' hb, norm_smul, hb, Real.norm_eq_abs,
      abs_of_pos (by rw [one_add_div hr.ne']; exact div_pos (by linarith [(abs_lt.1 hTr').1]) hr),
      one_add_div hr.ne', div_mul_cancel₀ _ hr.ne']
  have h1 : r₀ + T ≤ r₀ + T' := by
    rw [← hnb, ← he, norm_radialShift hw hTw hTr ha]
    have := (strictMono_shift (r₀ := r₀) hw hTw).monotone ha
    simpa [shiftProfile_self] using this
  have h2 : t * (1 - 2 * T' / h) ≤ 0 := by
    have h3 : t + T' * (1 - 2 * t / h) = t * (1 - 2 * T' / h) + T' := by ring
    linarith
  have h4 : 0 < 1 - 2 * T' / h := sub_pos.2 ((div_lt_one hh).2 hT')
  have ht0 : t = 0 := le_antisymm (by nlinarith) ht
  have hTT : T = T' := by simp [hf, ht0]
  subst hTT
  exact ⟨radialShift_injective hw hTw hTr ha hb.ge he, ht0, rfl⟩

/-- The displacements by radial shifts about several centres, added up. -/
def multiShift {n : ℕ} (p : Fin n → ℂ) (r₀ w T : ℝ) (x : ℂ) : ℂ :=
  x + ∑ i, (radialShift r₀ w T (x - p i) - (x - p i))

theorem continuous_multiShift {n : ℕ} (p : Fin n → ℂ) (hr : 0 < r₀) (w : ℝ) :
    Continuous fun q : ℝ × ℂ => multiShift p r₀ w q.1 q.2 := by
  refine continuous_snd.add (continuous_finsetSum _ fun i _ => ?_)
  exact ((continuous_radialShift hr w).comp (continuous_fst.prodMk (by fun_prop))).sub (by fun_prop)

@[simp] theorem multiShift_zero {n : ℕ} (p : Fin n → ℂ) (r₀ w : ℝ) (x : ℂ) :
    multiShift p r₀ w 0 x = x := by simp [multiShift]

theorem multiShift_of_le {n : ℕ} {p : Fin n → ℂ} (hw : 0 < w) {x : ℂ}
    (hx : ∀ i, r₀ + w ≤ ‖x - p i‖) (T : ℝ) : multiShift p r₀ w T x = x := by
  simp [multiShift, fun i => radialShift_of_le (T := T) hw (hx i)]

theorem multiShift_of_lt {n : ℕ} {p : Fin n → ℂ} (hw : 0 < w) {R : ℝ} (hR : r₀ + w ≤ R)
    (hsep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖) {x : ℂ} {j : Fin n} (hx : ‖x - p j‖ < R) (T : ℝ) :
    multiShift p r₀ w T x = p j + radialShift r₀ w T (x - p j) := by
  rw [multiShift, Finset.sum_eq_single j (fun i _ hij => sub_eq_zero.2 (radialShift_of_le hw ?_ T))
    (by simp)]
  · ring
  · linarith [hsep i j hij, norm_sub_le_norm_sub_add_norm_sub (p i) x (p j), norm_sub_rev x (p i)]

theorem norm_multiShift_sub_le {n : ℕ} {p : Fin n → ℂ} (hw : 0 < w) (hr : 0 < r₀) {R : ℝ}
    (hR : r₀ + w ≤ R) (hsep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖) {x : ℂ}
    (hx : ∀ i, r₀ ≤ ‖x - p i‖) (T : ℝ) : ‖multiShift p r₀ w T x - x‖ ≤ |T| := by
  by_cases h : ∃ i, ‖x - p i‖ < r₀ + w
  · obtain ⟨i, hi⟩ := h
    rw [multiShift_of_lt hw hR hsep (hi.trans_le hR),
      show p i + radialShift r₀ w T (x - p i) - x =
        radialShift r₀ w T (x - p i) - (x - p i) by ring]
    exact norm_radialShift_sub_le hw hr (hx i) T
  · push Not at h
    simp [multiShift_of_le hw h]

theorem multiShift_injective {n : ℕ} {p : Fin n → ℂ} (hw : 0 < w) (hr : 0 < r₀) {R : ℝ}
    (hR : r₀ + w + 2 * |T| < R) (hTw : |T| < w) (hTr : |T| < r₀)
    (hsep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖) {x y : ℂ} (hx : ∀ i, r₀ ≤ ‖x - p i‖)
    (hy : ∀ i, r₀ ≤ ‖y - p i‖) (h : multiShift p r₀ w T x = multiShift p r₀ w T y) : x = y := by
  have hR' : r₀ + w ≤ R := by linarith [abs_nonneg T]
  have key : ∀ {u v : ℂ}, (∀ i, r₀ ≤ ‖u - p i‖) → (∀ i, r₀ ≤ ‖v - p i‖) →
      multiShift p r₀ w T u = multiShift p r₀ w T v → (∃ j, ‖u - p j‖ < r₀ + w) → u = v := by
    rintro u v hu hv he ⟨j, hj⟩
    rw [multiShift_of_lt hw hR' hsep (hj.trans_le hR')] at he
    have h1 := norm_radialShift_sub_le hw hr (hu j) T
    by_cases hvj : ‖v - p j‖ < R
    · rw [multiShift_of_lt hw hR' hsep hvj, add_right_inj] at he
      simpa using radialShift_injective hw hTw hTr (hu j) (hv j) he
    · exfalso
      have h2 := norm_multiShift_sub_le hw hr hR' hsep hv T
      rw [← he, show p j + radialShift r₀ w T (u - p j) - v =
        radialShift r₀ w T (u - p j) - (u - p j) + ((u - p j) - (v - p j)) by ring] at h2
      have h3 := norm_sub_le (radialShift r₀ w T (u - p j) - (u - p j) + ((u - p j) - (v - p j)))
        (radialShift r₀ w T (u - p j) - (u - p j))
      rw [add_sub_cancel_left] at h3
      linarith [norm_sub_norm_le (v - p j) (u - p j), norm_sub_rev (u - p j) (v - p j)]
  by_cases hxe : ∃ j, ‖x - p j‖ < r₀ + w
  · exact key hx hy h hxe
  by_cases hye : ∃ j, ‖y - p j‖ < r₀ + w
  · exact (key hy hx h.symm hye).symm
  push Not at hxe hye
  rwa [multiShift_of_le hw hxe, multiShift_of_le hw hye] at h

/-- The squeeze of the sockets is odd. -/
theorem univBall_quarter_neg (x : ℝ) :
    OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) (-x) =
      -OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) x := by
  set g := OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)
  have hg : |g x| < 1 / 4 := by
    simpa [g, OpenPartialHomeomorph.univBall_target, abs_lt] using g.map_source (by simp [g])
  conv_lhs => rw [show -x = offInv (-g x) by
    rw [offInv_neg, offInv, g.left_inv (by simp [g])]]
  exact univBall_offInv (by rwa [abs_neg])

theorem abs_univBall_quarter_lt (x : ℝ) :
    |OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4) x| < 1 / 4 := by
  simpa [OpenPartialHomeomorph.univBall_target, abs_lt] using
    (OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)).map_source (x := x) (by simp)

end DiscEmbedding.StageEmbedding
