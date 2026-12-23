/-
The standard disc and the standard band as cap domains of the plane.
-/
import Canon.Lemmas.Manifold.CapDomain
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.TurnOver
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The shapes of the pieces of the standard surface

The standard disc, seen in its plane, is a cap domain with six caps, three chords and three arcs;
the standard band, moved so that its centre is the origin, is one with four caps.

## Main definitions

* `Clasper.discShape`, `Clasper.bandShape`: the two cap domains.
* `Clasper.gauge_discPlane_le`, `Clasper.le_gauge_discPlane`: bounds for the gauge of the disc.
-/

open Set Function Filter Metric Complex Manifold
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Clasper

/-- The coordinate of a point of the plane towards the slot `k`. -/
def slotCoord (k : Fin 3) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (slotDir k)))

/-- The coordinate of a point of the plane along the chord of the slot `k`. -/
def slotSide (k : Fin 3) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (slotDir k)))

/-- The coordinates of a point read off in the frame of another slot. -/
theorem slotCoord_mul (j k : Fin 3) (z : ℂ) :
    slotCoord j (slotDir k * z) = (slotDir (k - j) * z).re := by
  simp only [slotCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.reCLM_apply, ← mul_assoc, conj_slotDir, ← slotDir_add]
  congr 3
  abel

/-- The sideways coordinate at a slot of a point rotated to that slot. -/
theorem slotSide_mul_self (k : Fin 3) (z : ℂ) : slotSide k (slotDir k * z) = z.im := by
  simp [slotSide, Complex.conj_mul', norm_slotDir, ← mul_assoc]

/-- The coordinate towards a slot of a point rotated to that slot. -/
theorem slotCoord_mul_self (k : Fin 3) (z : ℂ) : slotCoord k (slotDir k * z) = z.re := by
  simp [slotCoord, Complex.conj_mul', norm_slotDir, ← mul_assoc]

/-- A point is its two coordinates in the frame of a slot. -/
theorem slotDir_mul_coords (k : Fin 3) (y : ℂ) :
    slotDir k * ((slotCoord k y : ℂ) + slotSide k y * Complex.I) = y := by
  have h : ((slotCoord k y : ℂ) + slotSide k y * Complex.I) = conj (slotDir k) * y := by
    apply Complex.ext <;> simp [slotCoord, slotSide]
  rw [h, ← mul_assoc, Complex.mul_conj', norm_slotDir]
  simp

/-- The two coordinates at a slot are orthonormal. -/
theorem sq_slotCoord_add_sq_slotSide (k : Fin 3) (y : ℂ) :
    slotCoord k y ^ 2 + slotSide k y ^ 2 = ‖y‖ ^ 2 := by
  conv_rhs => rw [← slotDir_mul_coords k y, norm_mul, norm_slotDir, one_mul, Complex.sq_norm]
  rw [Complex.normSq_add_mul_I]

/-- A coordinate towards a slot is at most the norm. -/
theorem abs_slotCoord_le (k : Fin 3) (y : ℂ) : |slotCoord k y| ≤ ‖y‖ := by
  simpa [slotCoord, norm_slotDir] using Complex.abs_re_le_norm (conj (slotDir k) * y)

/-- The coordinate towards another slot. -/
theorem slotCoord_other (k : Fin 3) (g t : ℝ) {j : Fin 3} (hj : j ≠ k) :
    |slotCoord j (slotDir k * ((g : ℂ) + t * Complex.I)) + g / 2| = Real.sqrt 3 / 2 * |t| := by
  have h1 : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by rw [slotDir_eq_cases]; rfl
  have h2 : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by rw [slotDir_eq_cases]; rfl
  have hs : 0 ≤ Real.sqrt 3 / 2 := by positivity
  have h : k - j = 1 ∨ k - j = 2 := by
    fin_cases j <;> fin_cases k <;> simp_all <;> decide
  rw [slotCoord_mul]
  rcases h with h | h <;> rw [h]
  · rw [h1, show Real.sqrt 3 / 2 * |t| = |(-(Real.sqrt 3 / 2 * t))| by
      rw [abs_neg, abs_mul, abs_of_nonneg hs]]
    congr 1
    simp
    ring
  · rw [h2, show Real.sqrt 3 / 2 * |t| = |Real.sqrt 3 / 2 * t| by rw [abs_mul, abs_of_nonneg hs]]
    congr 1
    simp
    ring

/-- Rational bounds for the square root of three. -/
theorem sqrt_three_bounds : 1732 / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 17321 / 10000 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### The standard disc -/

/-- The standard disc, in its plane. -/
def discPlane : Set ℂ := {ζ | ‖ζ‖ ≤ 29 / 10 ∧ ∀ k, slotCoord k ζ ≤ 2}

/-- Half the parameter interval under an arc of the standard disc. -/
def arcEnd : ℝ := Real.sqrt 3 - 21 / 20

/-- The height of an arc of the standard disc over its chord. -/
def arcHeight (t : ℝ) : ℝ := Real.sqrt (841 / 100 - t ^ 2)

/-- Rational bounds for the end of an arc of the disc. -/
theorem arcEnd_bounds : 682 / 1000 < arcEnd ∧ arcEnd < 6821 / 10000 := by
  unfold arcEnd
  constructor <;> linarith [sqrt_three_bounds.1, sqrt_three_bounds.2]

/-- The height of an arc at its end. -/
theorem arcHeight_arcEnd : arcHeight arcEnd = 1 + 21 / 20 * Real.sqrt 3 := by
  rw [arcHeight, Real.sqrt_eq_iff_eq_sq (by nlinarith [arcEnd_bounds.1, arcEnd_bounds.2])
    (by positivity)]
  unfold arcEnd
  linear_combination (-(1 + (21 / 20) ^ 2) : ℝ) * Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

/-- The height of an arc lies between its value at the end and the radius. -/
theorem arcHeight_le {t : ℝ} (ht : |t| ≤ arcEnd) :
    arcHeight arcEnd ≤ arcHeight t ∧ arcHeight t ≤ 29 / 10 := by
  refine ⟨Real.sqrt_le_sqrt ?_, ?_⟩
  · nlinarith [abs_nonneg t, sq_abs t, pow_le_pow_left₀ (abs_nonneg t) ht 2]
  · rw [arcHeight, Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg t]

/-- An arc stays more than `28/10` from the line through the centre parallel to its chord. -/
theorem arcHeight_lb {t : ℝ} (ht : |t| ≤ arcEnd) : 28 / 10 < arcHeight t := by
  have := (arcHeight_le ht).1
  rw [arcHeight_arcEnd] at this
  linarith [sqrt_three_bounds.1]

/-- The points of an arc lie on the circle of radius `29/10`. -/
theorem sq_arcHeight {t : ℝ} (ht : |t| ≤ arcEnd) : arcHeight t ^ 2 = 841 / 100 - t ^ 2 := by
  rw [arcHeight, Real.sq_sqrt]
  nlinarith [abs_nonneg t, sq_abs t, pow_le_pow_left₀ (abs_nonneg t) ht 2, arcEnd_bounds.2,
    arcEnd_bounds.1]

/-- The coordinate bound along an arc, with equality at its ends only. -/
theorem arcHeight_add_le {t : ℝ} (ht : |t| ≤ arcEnd) :
    arcHeight t + Real.sqrt 3 * |t| ≤ 4 ∧ (|t| < arcEnd → arcHeight t + Real.sqrt 3 * |t| < 4) := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sq_arcHeight ht
  have hl := arcHeight_lb ht
  have ha := abs_nonneg t
  have hb := sqrt_three_bounds
  have hfac : (4 - Real.sqrt 3 * |t|) ^ 2 - arcHeight t ^ 2 =
      4 * ((arcEnd - |t|) * (Real.sqrt 3 + 21 / 20 - |t|)) := by
    rw [hs, arcEnd]
    linear_combination (|t| ^ 2 - 4) * h3 + sq_abs t * (-1 : ℝ)
  have hpos : 0 < 4 - Real.sqrt 3 * |t| := by
    nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 3), arcEnd_bounds.2]
  have h2 : 0 < Real.sqrt 3 + 21 / 20 - |t| := by linarith [arcEnd_bounds.2]
  refine ⟨?_, fun hlt => ?_⟩
  · have := abs_le_of_sq_le_sq' (show arcHeight t ^ 2 ≤ (4 - Real.sqrt 3 * |t|) ^ 2 by
      nlinarith [mul_nonneg (sub_nonneg.2 ht) h2.le]) hpos.le
    linarith [this.2]
  · have := abs_lt_of_sq_lt_sq' (show arcHeight t ^ 2 < (4 - Real.sqrt 3 * |t|) ^ 2 by
      nlinarith [mul_pos (sub_pos.2 hlt) h2]) hpos.le
    linarith [this.2]

/-- The cap of the standard disc with the number `i`: for even `i` the chord at slot `i / 2`,
for odd `i` the arc after it. -/
def discSlot (i : Fin 6) : Fin 3 := ![0, 2, 1, 0, 2, 1] i

/-- Whether a cap of the standard disc is an arc. -/
def discIsArc (i : Fin 6) : Bool := ![false, true, false, true, false, true] i

/-- The direction of a cap of the standard disc. -/
def discDir (i : Fin 6) : ℂ := if discIsArc i then -slotDir (discSlot i) else slotDir (discSlot i)

/-- The height of a cap of the standard disc. -/
def discHeight (i : Fin 6) (t : ℝ) : ℝ := if discIsArc i then arcHeight t else 2

/-- Half the parameter interval under a cap of the standard disc. -/
def discEnd (i : Fin 6) : ℝ := if discIsArc i then arcEnd else 21 / 10

/-- The point of a cap of the standard disc over `t`. -/
def discPoint (i : Fin 6) (t : ℝ) : ℂ := discDir i * ((discHeight i t : ℂ) + t * Complex.I)

/-- The coordinates of the points of an arc. -/
theorem arcPoint_coords {m : Fin 3} {t : ℝ} (ht : |t| ≤ arcEnd) :
    ‖-slotDir m * ((arcHeight t : ℂ) + t * Complex.I)‖ = 29 / 10 ∧
      slotCoord m (-slotDir m * ((arcHeight t : ℂ) + t * Complex.I)) = -arcHeight t ∧
      (∀ j, j ≠ m → -1 < slotCoord j (-slotDir m * ((arcHeight t : ℂ) + t * Complex.I))) ∧
      (∀ j, slotCoord j (-slotDir m * ((arcHeight t : ℂ) + t * Complex.I)) ≤ 2) ∧
      (|t| < arcEnd → ∀ j, slotCoord j (-slotDir m * ((arcHeight t : ℂ) + t * Complex.I)) < 2) := by
  have hl := arcHeight_lb ht
  have hother : ∀ j, j ≠ m →
      |slotCoord j (-slotDir m * ((arcHeight t : ℂ) + t * Complex.I)) - arcHeight t / 2| =
        Real.sqrt 3 / 2 * |t| := fun j hj => by
    have h := slotCoord_other m (arcHeight t) t hj
    rw [neg_mul, map_neg, ← abs_neg, show -(-slotCoord j (slotDir m * ((arcHeight t : ℂ) +
      t * Complex.I)) - arcHeight t / 2) = slotCoord j (slotDir m * ((arcHeight t : ℂ) +
      t * Complex.I)) + arcHeight t / 2 by ring, h]
  refine ⟨?_, by rw [neg_mul, map_neg, slotCoord_mul_self]; simp, fun j hj => ?_, fun j => ?_,
    fun hlt j => ?_⟩
  · rw [norm_mul, norm_neg, norm_slotDir, one_mul, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      Complex.sq_norm, Complex.normSq_add_mul_I, sq_arcHeight ht]
    norm_num
  · have := (abs_le.1 (hother j hj).le).1
    linarith [mul_le_mul sqrt_three_bounds.2.le (ht.trans arcEnd_bounds.2.le) (abs_nonneg t)
      (by norm_num)]
  · rcases eq_or_ne j m with rfl | hj
    · rw [neg_mul, map_neg, slotCoord_mul_self]
      simp
      linarith
    · linarith [(abs_le.1 (hother j hj).le).2, (arcHeight_add_le ht).1]
  · rcases eq_or_ne j m with rfl | hj
    · rw [neg_mul, map_neg, slotCoord_mul_self]
      simp
      linarith
    · linarith [(abs_le.1 (hother j hj).le).2, (arcHeight_add_le ht).2 hlt]

/-- The coordinates of the points of a chord. -/
theorem chordPoint_coords {k : Fin 3} {t : ℝ} (ht : |t| ≤ 21 / 10) :
    ‖slotDir k * ((2 : ℂ) + t * Complex.I)‖ ≤ 29 / 10 ∧
      (|t| < 21 / 10 → ‖slotDir k * ((2 : ℂ) + t * Complex.I)‖ < 29 / 10) ∧
      slotCoord k (slotDir k * ((2 : ℂ) + t * Complex.I)) = 2 ∧
      ∀ j, j ≠ k → slotCoord j (slotDir k * ((2 : ℂ) + t * Complex.I)) ∈ Ioo (-3 : ℝ) 2 := by
  have hn : ‖slotDir k * ((2 : ℂ) + t * Complex.I)‖ ^ 2 = 4 + t ^ 2 := by
    rw [norm_mul, norm_slotDir, one_mul, Complex.sq_norm,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_add_mul_I]
    norm_num
  refine ⟨?_, fun hlt => ?_, by simp [slotCoord_mul_self], fun j hj => ?_⟩
  · nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (slotDir k * ((2 : ℂ) + t * Complex.I))]
  · nlinarith [sq_abs t, abs_nonneg t, norm_nonneg (slotDir k * ((2 : ℂ) + t * Complex.I))]
  · have h := slotCoord_other k 2 t hj
    push_cast at h
    have h' : Real.sqrt 3 / 2 * |t| < 19 / 10 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 3), sqrt_three_bounds.2]
    constructor <;> linarith [(abs_le.1 h.le).1, (abs_le.1 h.le).2]

/-- The parametrisation of a chord of the disc. -/
theorem discPoint_chord {i : Fin 6} (hi : discIsArc i = false) (t : ℝ) :
    discPoint i t = slotDir (discSlot i) * ((2 : ℂ) + t * Complex.I) := by
  simp [discPoint, discDir, discHeight, hi]

/-- The parametrisation of an arc of the disc. -/
theorem discPoint_arc {i : Fin 6} (hi : discIsArc i = true) (t : ℝ) :
    discPoint i t = -slotDir (discSlot i) * ((arcHeight t : ℂ) + t * Complex.I) := by
  simp [discPoint, discDir, discHeight, hi]

/-- A cap of the disc is determined by its slot and by whether it is an arc. -/
theorem discCap_ext : ∀ i j, discIsArc i = discIsArc j → discSlot i = discSlot j → i = j := by
  decide

/-- Every slot has a chord and an arc. -/
theorem exists_discCap : ∀ (m : Fin 3) (b : Bool), ∃ i, discSlot i = m ∧ discIsArc i = b := by
  decide

/-- The standard disc is compact. -/
theorem isCompact_discPlane : IsCompact discPlane := by
  refine (isCompact_closedBall (0 : ℂ) (29 / 10)).of_isClosed_subset ?_
    fun y hy => mem_closedBall_zero_iff.2 hy.1
  simp only [discPlane, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun k => isClosed_le (slotCoord k).continuous continuous_const)

/-- The standard disc is convex. -/
theorem convex_discPlane : Convex ℝ discPlane := by
  have h : discPlane = closedBall (0 : ℂ) (29 / 10) ∩ ⋂ k, {y | slotCoord k y ≤ 2} := by
    ext y
    simp [discPlane]
  rw [h]
  exact (convex_closedBall _ _).inter
    (convex_iInter fun k => convex_halfSpace_le (slotCoord k).isLinear 2)

/-- The interior of the standard disc. -/
theorem interior_discPlane :
    interior discPlane = {y | ‖y‖ < 29 / 10 ∧ ∀ k, slotCoord k y < 2} := by
  have h : discPlane = closedBall (0 : ℂ) (29 / 10) ∩ ⋂ k, slotCoord k ⁻¹' Iic 2 := by
    ext y
    simp [discPlane]
  have hs : ∀ k, Surjective (slotCoord k) := fun k r => ⟨slotDir k * r, by
    simp [slotCoord_mul_self]⟩
  rw [h, interior_inter, interior_closedBall _ (by norm_num), interior_iInter_of_finite]
  simp_rw [← ((slotCoord _).isOpenMap (hs _)).preimage_interior_eq_interior_preimage
    (slotCoord _).continuous, interior_Iic]
  ext y
  simp

/-- The disc of radius `2` lies in the standard disc. -/
theorem closedBall_two_subset_discPlane : closedBall (0 : ℂ) 2 ⊆ discPlane := fun y hy => by
  rw [mem_closedBall_zero_iff] at hy
  exact ⟨by linarith, fun k => (le_abs_self _).trans ((abs_slotCoord_le k y).trans hy)⟩

/-- A frontier point opposite to a slot lies on the arc there. -/
theorem mem_discCap {i : Fin 6} (hi : discIsArc i = true) {y : ℂ}
    (hy : y ∈ frontier discPlane) (hg : arcHeight arcEnd ≤ -slotCoord (discSlot i) y) :
    y ∈ discPoint i '' Icc (-discEnd i) (discEnd i) := by
  rw [isCompact_discPlane.isClosed.frontier_eq, interior_discPlane] at hy
  obtain ⟨⟨hn, -⟩, hnot⟩ := hy
  have hsum := sq_slotCoord_add_sq_slotSide (discSlot i) y
  have hg0 : 0 ≤ arcHeight arcEnd := Real.sqrt_nonneg _
  have hn2 : ‖y‖ ^ 2 ≤ 841 / 100 := by nlinarith [norm_nonneg y]
  have hsq := pow_le_pow_left₀ hg0 hg 2
  rw [sq_arcHeight (le_of_eq (abs_of_nonneg (by linarith [arcEnd_bounds.1])))] at hsq
  have ht : |(-slotSide (discSlot i) y)| ≤ arcEnd := by
    rw [abs_neg]
    exact abs_le_of_sq_le_sq (by nlinarith) (by linarith [arcEnd_bounds.1])
  obtain ⟨htt1, htt2⟩ := abs_le.1 ht
  refine ⟨-slotSide (discSlot i) y, ⟨by simp [discEnd, hi]; linarith,
    by simp [discEnd, hi]; linarith⟩, ?_⟩
  have hG : -slotCoord (discSlot i) y = arcHeight (-slotSide (discSlot i) y) := by
    by_contra hne
    have hlt : -slotCoord (discSlot i) y < arcHeight (-slotSide (discSlot i) y) := by
      refine lt_of_le_of_ne ?_ hne
      rw [arcHeight]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    refine hnot ⟨?_, fun j => ?_⟩
    · have hs := sq_arcHeight ht
      have : ‖y‖ ^ 2 < 841 / 100 := by
        have := pow_lt_pow_left₀ hlt (hg0.trans hg) two_ne_zero
        nlinarith
      nlinarith [norm_nonneg y]
    · rcases eq_or_ne j (discSlot i) with rfl | hj
      · linarith
      · have h := slotCoord_other (discSlot i) (slotCoord (discSlot i) y)
          (slotSide (discSlot i) y) hj
        rw [slotDir_mul_coords, ← abs_neg (slotSide (discSlot i) y)] at h
        linarith [(abs_le.1 h.le).2, (arcHeight_add_le ht).1]
  rw [discPoint_arc hi]
  conv_rhs => rw [← slotDir_mul_coords (discSlot i) y]
  rw [← hG]
  push_cast
  ring

/-- A point of the disc at distance `2` towards a slot lies on the chord there. -/
theorem mem_discCap_chord {i : Fin 6} (hi : discIsArc i = false) {y : ℂ} (hy : y ∈ discPlane)
    (hk2 : slotCoord (discSlot i) y = 2) :
    y ∈ discPoint i '' Icc (-discEnd i) (discEnd i) := by
  have hsum := sq_slotCoord_add_sq_slotSide (discSlot i) y
  rw [hk2] at hsum
  obtain ⟨h1, h2⟩ : -(21 / 10) ≤ slotSide (discSlot i) y ∧ slotSide (discSlot i) y ≤ 21 / 10 :=
    abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [norm_nonneg y, hy.1]) (by norm_num))
  refine ⟨slotSide (discSlot i) y, ⟨by simp [discEnd, hi]; linarith,
    by simp [discEnd, hi]; linarith⟩, ?_⟩
  rw [discPoint_chord hi]
  conv_rhs => rw [← slotDir_mul_coords (discSlot i) y, hk2]
  norm_num

/-- The frontier of the standard disc consists of three chords and three arcs. -/
theorem frontier_discPlane :
    frontier discPlane = ⋃ i, discPoint i '' Icc (-discEnd i) (discEnd i) := by
  refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun i => ?_)
  · have hy0 := hy
    rw [isCompact_discPlane.isClosed.frontier_eq, interior_discPlane] at hy
    obtain ⟨⟨hn, hk⟩, hnot⟩ := hy
    by_cases h2 : ∃ k, slotCoord k y = 2
    · obtain ⟨k, hk2⟩ := h2
      obtain ⟨i, rfl, hi⟩ := exists_discCap k false
      exact mem_iUnion.2 ⟨i, mem_discCap_chord hi ⟨hn, hk⟩ hk2⟩
    · simp only [not_exists] at h2
      have hn' : ‖y‖ = 29 / 10 := by
        by_contra hne
        exact hnot ⟨lt_of_le_of_ne hn hne, fun k => lt_of_le_of_ne (hk k) (h2 k)⟩
      obtain ⟨m, -, hm⟩ := (Finset.univ : Finset (Fin 3)).exists_min_image (slotCoord · y)
        Finset.univ_nonempty
      obtain ⟨i, rfl, hi⟩ := exists_discCap m true
      refine mem_iUnion.2 ⟨i, mem_discCap hi hy0 ?_⟩
      set G := -slotCoord (discSlot i) y with hG
      set T := slotSide (discSlot i) y
      obtain ⟨j, hj⟩ : ∃ j, j ≠ discSlot i := exists_ne _
      obtain ⟨j', hj', hjj'⟩ : ∃ j', j' ≠ discSlot i ∧ j' ≠ j := by
        revert j hj; generalize discSlot i = m; decide +revert
      have e : ∀ j, j ≠ discSlot i → |slotCoord j y - G / 2| = Real.sqrt 3 / 2 * |T| :=
        fun j hj => by
          have h := slotCoord_other (discSlot i) (slotCoord (discSlot i) y) T hj
          rw [slotDir_mul_coords] at h
          rw [hG, show slotCoord j y - -slotCoord (discSlot i) y / 2 =
            slotCoord j y + slotCoord (discSlot i) y / 2 by ring, h]
      have hsumG : G ^ 2 + T ^ 2 = 841 / 100 := by
        have := sq_slotCoord_add_sq_slotSide (discSlot i) y
        rw [hn'] at this
        rw [hG, neg_sq]
        norm_num at this ⊢
        linarith
      have hsum3 : slotCoord (discSlot i) y + slotCoord j y + slotCoord j' y = 0 := by
        have hz : slotDir 0 + slotDir 1 + slotDir 2 = 0 := by
          rw [slotDir_eq_cases, slotDir_eq_cases, slotDir_eq_cases]
          apply Complex.ext <;> simp
          norm_num
        have : slotCoord 0 y + slotCoord 1 y + slotCoord 2 y = 0 := by
          simp only [slotCoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
            Complex.reCLM_apply, ← Complex.add_re, ← add_mul, ← map_add, hz, map_zero, zero_mul,
            Complex.zero_re]
        revert hjj' hj' hj
        generalize discSlot i = m
        fin_cases m <;> fin_cases j <;> fin_cases j' <;> simp <;> linarith
      have h1 : slotCoord j y - G / 2 + (slotCoord j' y - G / 2) = 0 := by
        rw [hG] at *
        linarith
      have habs : G / 2 + Real.sqrt 3 / 2 * |T| ≤ 2 ∧ -G ≤ G / 2 - Real.sqrt 3 / 2 * |T| := by
        have hm1 : -G ≤ slotCoord j y := by simpa [hG] using hm j (Finset.mem_univ _)
        have hm2 : -G ≤ slotCoord j' y := by simpa [hG] using hm j' (Finset.mem_univ _)
        rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2 * |T|) |>.1 (e j hj) with h | h
        · constructor <;> linarith [hk j, hk j']
        · constructor <;> linarith [hk j, hk j']
      have hGpos : 0 ≤ G := by nlinarith [abs_nonneg T, Real.sqrt_nonneg 3]
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      have hfac : 0 ≤ (arcEnd - |T|) * (Real.sqrt 3 + 21 / 20 - |T|) := by
        have : G ^ 2 ≤ (4 - Real.sqrt 3 * |T|) ^ 2 :=
          pow_le_pow_left₀ hGpos (by linarith [habs.1]) 2
        rw [arcEnd]
        nlinarith [sq_abs T]
      have hTsmall : |T| < 26 / 10 := by
        have h' : (Real.sqrt 3 * |T|) ^ 2 ≤ (3 * G) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [habs.2]) 2
        rw [mul_pow, h3, sq_abs] at h'
        nlinarith [sq_abs T, abs_nonneg T]
      have hT : |T| ≤ arcEnd := by
        by_contra hT
        nlinarith [mul_pos (sub_pos.2 (not_le.1 hT))
          (show 0 < Real.sqrt 3 + 21 / 20 - |T| by linarith [sqrt_three_bounds.1])]
      refine le_of_le_of_eq (arcHeight_le hT).1 ?_
      have he : arcHeight |T| = G := by
        rw [arcHeight, Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_abs T]) hGpos, sq_abs]
        linarith
      rw [← he, arcHeight, arcHeight, sq_abs]
  · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
    rw [isCompact_discPlane.isClosed.frontier_eq, interior_discPlane]
    cases hi : discIsArc i
    · simp only [discEnd, hi, if_false, Bool.false_eq_true] at h1 h2
      have ht : |t| ≤ 21 / 10 := abs_le.2 ⟨h1, h2⟩
      obtain ⟨c1, -, c2, c3⟩ := chordPoint_coords (k := discSlot i) ht
      rw [discPoint_chord hi]
      refine ⟨⟨c1, fun j => ?_⟩, fun hlt => (hlt.2 (discSlot i)).ne c2⟩
      rcases eq_or_ne j (discSlot i) with rfl | hj
      · exact c2.le
      · exact (c3 j hj).2.le
    · simp only [discEnd, hi, if_true] at h1 h2
      obtain ⟨c1, -, -, c2, -⟩ := arcPoint_coords (m := discSlot i) (abs_le.2 ⟨h1, h2⟩)
      rw [discPoint_arc hi]
      exact ⟨⟨c1.le, c2⟩, fun hlt => hlt.1.ne c1⟩

/-- The directions of the three slots and of the arcs between them. -/
theorem slotDir_add_one (m : Fin 3) :
    slotDir (m + 1) * ⟨1 / 2, Real.sqrt 3 / 2⟩ = -slotDir m ∧
      slotDir (m + 2) * ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ = -slotDir m := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [slotDir_add, slotDir_add, mul_assoc, mul_assoc, slotDir_eq_cases 1, slotDir_eq_cases 2]
  constructor
  all_goals
    rw [show -slotDir m = slotDir m * (-1) by ring]
    congr 1
    apply Complex.ext <;> simp <;> linarith

/-- The ends of an arc are corners of chords. -/
theorem arc_ends (m : Fin 3) :
    -slotDir m * ((arcHeight (-arcEnd) : ℂ) + (-arcEnd : ℝ) * Complex.I) =
        slotDir (m + 1) * ((2 : ℂ) + ((21 / 10 : ℝ) : ℂ) * Complex.I) ∧
      -slotDir m * ((arcHeight arcEnd : ℂ) + arcEnd * Complex.I) =
        slotDir (m + 2) * ((2 : ℂ) + ((-(21 / 10) : ℝ) : ℂ) * Complex.I) := by
  have h3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hn : arcHeight (-arcEnd) = arcHeight arcEnd := by simp [arcHeight]
  rw [hn, arcHeight_arcEnd]
  refine ⟨?_, ?_⟩
  · rw [← (slotDir_add_one m).1, mul_assoc]
    congr 1
    apply Complex.ext <;> simp [arcEnd] <;> linarith
  · rw [← (slotDir_add_one m).2, mul_assoc]
    congr 1
    apply Complex.ext <;> simp [arcEnd] <;> linarith

/-- Different chords of the disc are disjoint and their parameters are unique. -/
theorem eq_of_chord_eq {k j : Fin 3} {a b : ℝ} (ha : |a| ≤ 21 / 10) (hb : |b| ≤ 21 / 10)
    (h : slotDir k * ((2 : ℂ) + a * Complex.I) = slotDir j * ((2 : ℂ) + b * Complex.I)) :
    k = j ∧ a = b := by
  obtain ⟨-, -, -, hk⟩ := chordPoint_coords (k := k) ha
  obtain ⟨-, -, hj, -⟩ := chordPoint_coords (k := j) hb
  obtain rfl : k = j := by
    by_contra hne
    rw [← h] at hj
    exact (hk j (Ne.symm hne)).2.ne hj
  refine ⟨rfl, ?_⟩
  simpa [slotSide_mul_self] using congrArg (slotSide k) h

/-- Chords and arcs alternate around the disc. -/
theorem discIsArc_next : ∀ i, (discIsArc i = false →
      discIsArc (i + 1) = true ∧ discSlot i = discSlot (i + 1) + 1) ∧
    (discIsArc i = true → discIsArc (i + 1) = false ∧ discSlot (i + 1) = discSlot i + 2) := by
  decide

/-- Each cap of the disc starts at an end of a chord. -/
theorem discPoint_lo (i : Fin 6) : ∃ k : Fin 3, (discIsArc i = false → k = discSlot i) ∧
    (discIsArc i = true → k = discSlot i + 1) ∧ discPoint i (-discEnd i) =
      slotDir k * ((2 : ℂ) + ((if discIsArc i then (21 / 10 : ℝ) else -(21 / 10) : ℝ) : ℂ) *
        Complex.I) := by
  cases hi : discIsArc i
  · refine ⟨discSlot i, fun _ => rfl, fun h => by simp at h, ?_⟩
    rw [discPoint_chord hi]
    simp [discEnd, hi]
  · refine ⟨discSlot i + 1, fun h => by simp at h, fun _ => rfl, ?_⟩
    rw [discPoint_arc hi]
    simp only [discEnd, hi, if_true]
    exact (arc_ends _).1

/-- The defining function of the standard disc. -/
def discDefining (y : ℂ) : ℝ := (‖y‖ ^ 2 - 841 / 100) *
  ((2 - slotCoord 0 y) * (2 - slotCoord 1 y) * (2 - slotCoord 2 y))

/-- The defining function of the disc is smooth. -/
theorem contDiff_discDefining : ContDiff ℝ ∞ discDefining :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (((contDiff_const.sub (slotCoord 0).contDiff).mul
      (contDiff_const.sub (slotCoord 1).contDiff)).mul
      (contDiff_const.sub (slotCoord 2).contDiff))

/-- The radial derivative of the defining function of the disc. -/
theorem fderiv_discDefining_self (y : ℂ) : fderiv ℝ discDefining y y =
    2 * ‖y‖ ^ 2 * ((2 - slotCoord 0 y) * (2 - slotCoord 1 y) * (2 - slotCoord 2 y)) -
      (‖y‖ ^ 2 - 841 / 100) * (slotCoord 0 y * ((2 - slotCoord 1 y) * (2 - slotCoord 2 y)) +
        slotCoord 1 y * ((2 - slotCoord 0 y) * (2 - slotCoord 2 y)) +
        slotCoord 2 y * ((2 - slotCoord 0 y) * (2 - slotCoord 1 y))) := by
  have hl : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h1 := ((contDiff_discDefining.differentiable (by simp)) ((1 : ℝ) •
      y)).hasFDerivAt.comp_hasDerivAt
    1 hl
  rw [one_smul] at h1
  refine h1.unique ?_
  have hu : ∀ k, HasDerivAt (fun s : ℝ => 2 - s * slotCoord k y) (-slotCoord k y) 1 := fun k => by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const (slotCoord k y)).const_sub 2
  have h2 := (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (‖y‖ ^ 2)).sub_const (841 / 100) |>.mul
    (((hu 0).mul (hu 1)).mul (hu 2))
  convert h2.congr_deriv ?_ using 1
  · funext s
    simp only [Function.comp_apply, discDefining, map_smul, smul_eq_mul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Pi.mul_apply, Pi.pow_apply, id]
  · simp
    ring

/-- The standard disc as a cap domain. -/
def discShape : CapDomain 6 where
  carrier := discPlane
  defining := discDefining
  dir := discDir
  height := discHeight
  slope i t := if discIsArc i then -t / arcHeight t else 0
  lo i := -discEnd i
  hi := discEnd
  next i := i + 1
  isCompact := isCompact_discPlane
  convex := convex_discPlane
  zero_mem := by rw [interior_discPlane]; exact ⟨by norm_num, fun k => by simp⟩
  contDiff_defining := contDiff_discDefining
  norm_dir i := by unfold discDir; split_ifs <;> simp [norm_slotDir]
  lo_lt_hi i := by
    unfold discEnd; split_ifs <;> linarith [arcEnd_bounds.1]
  hasDerivAt_height i t ht := by
    unfold discHeight discEnd at *
    cases hi : discIsArc i
    · simpa [hi] using hasDerivAt_const t (2 : ℝ)
    · simp only [hi, if_true] at ht ⊢
      have hpos : (841 / 100 : ℝ) - t ^ 2 ≠ 0 := by
        rw [← sq_arcHeight (abs_le.2 ht)]
        exact (pow_pos (by linarith [arcHeight_lb (abs_le.2 ht)]) 2).ne'
      have h := (((hasDerivAt_id t).pow 2).const_sub (841 / 100)).sqrt hpos
      convert h using 1 <;> simp [arcHeight]
      ring
  frontier_eq := frontier_discPlane
  defining_eq_zero i t ht := by
    change discDefining (discPoint i t) = 0
    cases hi : discIsArc i
    · simp only [discEnd, hi, if_false, Bool.false_eq_true] at ht
      obtain ⟨-, -, c, -⟩ := chordPoint_coords (k := discSlot i) (abs_le.2 ht)
      rw [discPoint_chord hi, discDefining]
      revert c
      generalize discSlot i = k
      intro c
      fin_cases k <;> simp_all
    · simp only [discEnd, hi, if_true] at ht
      obtain ⟨c, -⟩ := arcPoint_coords (m := discSlot i) (abs_le.2 ht)
      rw [discPoint_arc hi, discDefining, c]
      norm_num
  outward i t ht := by
    change 0 < fderiv ℝ discDefining (discPoint i t) (discPoint i t)
    rw [fderiv_discDefining_self]
    cases hi : discIsArc i
    · simp only [discEnd, hi, if_false, Bool.false_eq_true] at ht
      have ht' : |t| < 21 / 10 := abs_lt.2 ht
      obtain ⟨-, hn, c, co⟩ := chordPoint_coords (k := discSlot i) ht'.le
      have hn' : ‖slotDir (discSlot i) * ((2 : ℂ) + t * Complex.I)‖ ^ 2 < 841 / 100 :=
        (pow_lt_pow_left₀ (hn ht') (norm_nonneg _) two_ne_zero).trans_eq (by norm_num)
      rw [discPoint_chord hi]
      revert c co hn'
      generalize slotDir (discSlot i) * ((2 : ℂ) + t * Complex.I) = y
      generalize discSlot i = k
      intro c co hn'
      have hA : 0 < 841 / 100 - ‖y‖ ^ 2 := sub_pos.2 hn'
      fin_cases k
      · change slotCoord 0 y = 2 at c
        rw [c]; nlinarith [mul_pos hA
          (mul_pos (sub_pos.2 (co 1 (by decide)).2) (sub_pos.2 (co 2 (by decide)).2))]
      · change slotCoord 1 y = 2 at c
        rw [c]; nlinarith [mul_pos hA
          (mul_pos (sub_pos.2 (co 0 (by decide)).2) (sub_pos.2 (co 2 (by decide)).2))]
      · change slotCoord 2 y = 2 at c
        rw [c]; nlinarith [mul_pos hA
          (mul_pos (sub_pos.2 (co 0 (by decide)).2) (sub_pos.2 (co 1 (by decide)).2))]
    · simp only [discEnd, hi, if_true] at ht
      have ht' : |t| < arcEnd := abs_lt.2 ht
      obtain ⟨c, -, -, -, hlt⟩ := arcPoint_coords (m := discSlot i) ht'.le
      rw [discPoint_arc hi, c]
      have hP := mul_pos (mul_pos (sub_pos.2 (hlt ht' 0)) (sub_pos.2 (hlt ht' 1)))
        (sub_pos.2 (hlt ht' 2))
      norm_num1
      linarith
  star i t ht u hu := by
    unfold discHeight discEnd at *
    cases hi : discIsArc i
    · simp
    · simp only [hi, if_true] at ht hu ⊢
      have h1 := arcHeight_lb (abs_le.2 ht)
      have h2 := arcHeight_lb (abs_le.2 hu)
      have h3 : |t * (-u / arcHeight u)| ≤ 1 := by
        rw [abs_mul, abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < arcHeight u)]
        rw [← mul_div_assoc, div_le_one (by linarith)]
        nlinarith [mul_le_mul (abs_le.2 ht) (abs_le.2 hu) (abs_nonneg u)
            (by linarith [arcEnd_bounds.1]),
          arcEnd_bounds.2, arcEnd_bounds.1]
      linarith [(abs_le.1 h3).2]
  separated i y hy hnot t ht := by
    cases hi : discIsArc i
    · have he : (conj (discDir i) * y).re = slotCoord (discSlot i) y := by
        simp [discDir, hi, slotCoord]
      rw [he]
      simp only [discHeight, hi, if_false, Bool.false_eq_true]
      have hmem := isCompact_discPlane.isClosed.frontier_subset hy
      exact lt_of_le_of_ne (hmem.2 _) fun h => hnot (mem_discCap_chord hi hmem h)
    · have he : (conj (discDir i) * y).re = -slotCoord (discSlot i) y := by
        simp [discDir, hi, slotCoord]
      rw [he]
      simp only [discHeight, discEnd, hi, if_true] at ht ⊢
      refine lt_of_lt_of_le ?_ (arcHeight_le (abs_le.2 ht)).1
      by_contra hle
      exact hnot (mem_discCap hi hy (not_lt.1 hle))
  disjoint i j hij t ht := by
    intro h
    obtain ⟨s, hs, he⟩ := h
    change discPoint j s = discPoint i t at he
    cases hi : discIsArc i <;> cases hj : discIsArc j
    · rw [discPoint_chord hi, discPoint_chord hj] at he
      simp only [discEnd, hi, hj, if_false, Bool.false_eq_true] at ht hs
      obtain ⟨-, -, c, -⟩ := chordPoint_coords (k := discSlot j) (abs_le.2 hs)
      obtain ⟨-, -, -, co⟩ := chordPoint_coords (k := discSlot i) (abs_lt.2 ht).le
      rw [he] at c
      exact (co _ fun h => hij (discCap_ext j i (hj.trans hi.symm) h)).2.ne c
    · rw [discPoint_chord hi, discPoint_arc hj] at he
      simp only [discEnd, hi, hj, if_false, if_true, Bool.false_eq_true] at ht hs
      obtain ⟨c, -⟩ := arcPoint_coords (m := discSlot j) (abs_le.2 hs)
      obtain ⟨-, co, -⟩ := chordPoint_coords (k := discSlot i) (abs_lt.2 ht).le
      rw [he] at c
      exact (co (abs_lt.2 ht)).ne c
    · rw [discPoint_arc hi, discPoint_chord hj] at he
      simp only [discEnd, hi, hj, if_false, if_true, Bool.false_eq_true] at ht hs
      obtain ⟨-, -, c, -⟩ := chordPoint_coords (k := discSlot j) (abs_le.2 hs)
      obtain ⟨-, -, -, -, co⟩ := arcPoint_coords (m := discSlot i) (abs_lt.2 ht).le
      rw [he] at c
      exact (co (abs_lt.2 ht) _).ne c
    · rw [discPoint_arc hi, discPoint_arc hj] at he
      simp only [discEnd, hi, hj, if_true] at ht hs
      obtain ⟨-, c, -⟩ := arcPoint_coords (m := discSlot j) (abs_le.2 hs)
      obtain ⟨-, -, co, -⟩ := arcPoint_coords (m := discSlot i) (abs_lt.2 ht).le
      rw [he] at c
      linarith [co _ fun h => hij (discCap_ext j i (hj.trans hi.symm) h),
        arcHeight_lb (abs_le.2 hs)]
  corner_next i := by
    change discPoint i (discEnd i) = discPoint (i + 1) (-discEnd (i + 1))
    obtain ⟨k, hk, hk', he⟩ := discPoint_lo (i + 1)
    rw [he]
    cases hi : discIsArc i
    · obtain ⟨h1, h2⟩ := (discIsArc_next i).1 hi
      rw [discPoint_chord hi, hk' h1, ← h2]
      simp [discEnd, hi, h1]
    · obtain ⟨h1, h2⟩ := (discIsArc_next i).2 hi
      rw [discPoint_arc hi, hk h1, h2]
      simp only [discEnd, hi, h1, if_true, Bool.false_eq_true, if_false]
      exact (arc_ends _).2
  corner_inj := fun i j h => by
    change discPoint i (-discEnd i) = discPoint j (-discEnd j) at h
    obtain ⟨k, hk, hk', he⟩ := discPoint_lo i
    obtain ⟨l, hl, hl', he'⟩ := discPoint_lo j
    rw [he, he'] at h
    obtain ⟨rfl, hab⟩ := eq_of_chord_eq (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) h
    cases hi : discIsArc i <;> cases hj : discIsArc j <;>
      simp only [hi, hj, if_true, if_false, Bool.false_eq_true] at hab
    · exact discCap_ext i j (hi.trans hj.symm) ((hk hi).symm.trans (hl hj))
    · norm_num at hab
    · norm_num at hab
    · exact discCap_ext i j (hi.trans hj.symm) (add_right_cancel ((hk' hi).symm.trans (hl' hj)))
  corner_indep i := by
    have hb := arcEnd_bounds
    have hl : 28 / 10 < arcHeight arcEnd :=
      arcHeight_lb (le_of_eq (abs_of_nonneg (by linarith [hb.1])))
    have hσ : arcEnd / arcHeight arcEnd < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hs := sqrt_three_bounds
    have hn : arcHeight (-arcEnd) = arcHeight arcEnd := by simp [arcHeight]
    cases hi : discIsArc i
    · obtain ⟨h1, h2⟩ := (discIsArc_next i).1 hi
      simp only [discDir, discEnd, hi, h1, if_true, if_false, Bool.false_eq_true, hn, neg_neg]
      rw [← (slotDir_add_one (discSlot (i + 1))).1, ← h2, mul_assoc,
        complexCross_unit_mul (norm_slotDir _)]
      simp [complexCross]
      intro h
      linarith
    · obtain ⟨h1, h2⟩ := (discIsArc_next i).2 hi
      simp only [discDir, discEnd, hi, h1, if_true, if_false, Bool.false_eq_true]
      rw [← (slotDir_add_one (discSlot i)).2, ← h2, mul_assoc,
        complexCross_unit_mul (norm_slotDir _)]
      simp [complexCross, neg_div]
      intro h
      linarith
  next_injective := add_left_injective 1
  next_ne i := by fin_cases i <;> decide
  next_next_ne i := by fin_cases i <;> decide
  next_transitive i j := ⟨(j - i).val, by revert i j; decide⟩

/-- The gauge of the standard disc is at most half the norm. -/
theorem gauge_discPlane_le (y : ℂ) : gauge discPlane y ≤ ‖y‖ / 2 := by
  rw [← gauge_closedBall (by norm_num : (0 : ℝ) ≤ 2) y]
  exact gauge_mono (absorbent_nhds_zero (closedBall_mem_nhds _ (by norm_num)))
    closedBall_two_subset_discPlane y

/-- The gauge of the standard disc is at least the norm over `29/10`. -/
theorem le_gauge_discPlane (y : ℂ) : ‖y‖ / (29 / 10) ≤ gauge discPlane y :=
  le_gauge_of_subset_closedBall (absorbent_nhds_zero
    (mem_interior_iff_mem_nhds.1 discShape.zero_mem)) (by norm_num)
    fun _ hy => mem_closedBall_zero_iff.2 hy.1

/-! ### The standard band -/

/-- The standard band, in its plane and centred at the origin. -/
def bandPlane : Set ℂ := {z | |z.re| ≤ 3 / 5 ∧ |z.im| ≤ 21 / 10}

/-- The direction of a cap of the standard band. -/
def bandDir (i : Fin 4) : ℂ := ![1, Complex.I, -1, -Complex.I] i

/-- The height of a cap of the standard band over its chord. -/
def bandHeight (i : Fin 4) : ℝ := ![3 / 5, 21 / 10, 3 / 5, 21 / 10] i

/-- Half the parameter interval under a cap of the standard band. -/
def bandEnd (i : Fin 4) : ℝ := ![21 / 10, 3 / 5, 21 / 10, 3 / 5] i

/-- The interior of the standard band. -/
theorem interior_bandPlane : interior bandPlane = {z | |z.re| < 3 / 5 ∧ |z.im| < 21 / 10} := by
  have h : bandPlane = Complex.re ⁻¹' Icc (-(3 / 5)) (3 / 5) ∩
      Complex.im ⁻¹' Icc (-(21 / 10)) (21 / 10) := by
    ext z
    simp [bandPlane, abs_le]
  rw [h, interior_inter, interior_preimage_re, interior_preimage_im, interior_Icc, interior_Icc]
  ext z
  simp [abs_lt]

/-- The standard band is compact. -/
theorem isCompact_bandPlane : IsCompact bandPlane := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ fun z hz => ?_
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
  · rw [mem_closedBall_zero_iff]
    linarith [Complex.norm_le_abs_re_add_abs_im z, hz.1, hz.2]

/-- The frontier of the standard band consists of its four sides. -/
theorem frontier_bandPlane : frontier bandPlane = ⋃ i,
    (fun t : ℝ => bandDir i * ((bandHeight i : ℂ) + t * Complex.I)) ''
      Icc (-bandEnd i) (bandEnd i) := by
  rw [isCompact_bandPlane.isClosed.frontier_eq, interior_bandPlane]
  ext z
  simp only [bandPlane, Set.mem_sdiff, mem_ofPred_eq, mem_iUnion, mem_image, mem_Icc]
  constructor
  · rintro ⟨⟨hre, him⟩, hnot⟩
    rcases eq_or_lt_of_le hre with h | h
    · rcases abs_choice z.re with e | e <;> rw [e] at h
      · exact ⟨0, z.im, by simpa [bandEnd] using abs_le.1 him,
          Complex.ext (by simp [bandDir, bandHeight, h]) (by simp [bandDir])⟩
      · exact ⟨2, -z.im, by simpa [bandEnd, and_comm, neg_le] using abs_le.1 him,
          Complex.ext (by simp [bandDir, bandHeight]; linarith) (by simp [bandDir])⟩
    · have h' : |z.im| = 21 / 10 := le_antisymm him (not_lt.1 fun h' => hnot ⟨h, h'⟩)
      rcases abs_choice z.im with e | e <;> rw [e] at h'
      · exact ⟨1, -z.re, by simpa [bandEnd, and_comm, neg_le] using abs_le.1 hre,
          Complex.ext (by simp [bandDir]) (by simp [bandDir, bandHeight]; linarith)⟩
      · exact ⟨3, z.re, by simpa [bandEnd] using abs_le.1 hre,
          Complex.ext (by simp [bandDir]) (by simp [bandDir, bandHeight]; linarith)⟩
  · rintro ⟨i, t, ⟨h1, h2⟩, rfl⟩
    fin_cases i <;> simp [bandDir, bandHeight, bandEnd, abs_le] at h1 h2 ⊢ <;> norm_num <;>
      constructor <;> linarith

/-- The defining function of the standard band. -/
def bandDefining (z : ℂ) : ℝ := -((9 / 25 - z.re ^ 2) * (441 / 100 - z.im ^ 2))

/-- The radial derivative of the defining function of the band. -/
theorem fderiv_bandDefining_self (z : ℂ) : fderiv ℝ bandDefining z z =
    2 * z.re ^ 2 * (441 / 100 - z.im ^ 2) + 2 * z.im ^ 2 * (9 / 25 - z.re ^ 2) := by
  have hl : HasDerivAt (fun s : ℝ => s • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hd : Differentiable ℝ bandDefining :=
    (((reCLM.differentiable.pow 2).const_sub _).mul ((imCLM.differentiable.pow 2).const_sub _)).neg
  have h1 := (hd ((1 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt 1 hl
  rw [one_smul] at h1
  refine h1.unique ?_
  have hu : ∀ c r : ℝ, HasDerivAt (fun s : ℝ => r - (s * c) ^ 2) (-(2 * c ^ 2)) 1 := fun c r => by
    have h := ((((hasDerivAt_id (1 : ℝ)).mul_const c).pow 2).const_sub r)
    refine h.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp
      ring
    · simp
  convert ((hu z.re (9 / 25)).mul (hu z.im (441 / 100))).neg.congr_deriv ?_ using 1
  · funext s
    simp [bandDefining]
  · simp
    ring

/-- The standard band as a cap domain. -/
def bandShape : CapDomain 4 where
  carrier := bandPlane
  defining := bandDefining
  dir := bandDir
  height i _ := bandHeight i
  slope _ _ := 0
  lo i := -bandEnd i
  hi := bandEnd
  next i := i + 1
  isCompact := isCompact_bandPlane
  convex := by
    have h : bandPlane = Complex.reLm ⁻¹' Icc (-(3 / 5)) (3 / 5) ∩
        Complex.imLm ⁻¹' Icc (-(21 / 10)) (21 / 10) := by
      ext z
      simp [bandPlane, abs_le]
    rw [h]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_Icc _ _).linear_preimage _)
  zero_mem := by rw [interior_bandPlane]; norm_num
  contDiff_defining := ((contDiff_const.sub (reCLM.contDiff.pow 2)).mul
    (contDiff_const.sub (imCLM.contDiff.pow 2))).neg
  norm_dir i := by fin_cases i <;> simp [bandDir]
  lo_lt_hi i := by fin_cases i <;> norm_num [bandEnd]
  hasDerivAt_height i t _ := hasDerivAt_const t _
  frontier_eq := frontier_bandPlane
  defining_eq_zero i t _ := by fin_cases i <;> norm_num [bandDefining, bandDir, bandHeight]
  outward i t ht := by
    rw [fderiv_bandDefining_self]
    obtain ⟨h1, h2⟩ := ht
    fin_cases i <;> simp [bandDir, bandHeight, bandEnd] at h1 h2 ⊢ <;> norm_num <;> nlinarith
  star i t _ u _ := by fin_cases i <;> norm_num [bandHeight]
  separated i y hy hnot t _ := by
    have hmem := isCompact_bandPlane.isClosed.frontier_subset hy
    obtain ⟨hre, him⟩ := hmem
    obtain ⟨r1, r2⟩ := abs_le.1 hre
    obtain ⟨i1, i2⟩ := abs_le.1 him
    refine lt_of_le_of_ne ?_ fun h => hnot ?_
    · fin_cases i <;> simp [bandDir, bandHeight] <;> linarith
    · fin_cases i <;> simp [bandDir, bandHeight] at h
      · exact ⟨y.im, by simpa [bandEnd] using ⟨i1, i2⟩,
          Complex.ext (by simp [bandDir, bandHeight, h]) (by simp [bandDir])⟩
      · exact ⟨-y.re, by simp [bandEnd]; constructor <;> linarith,
          Complex.ext (by simp [bandDir]) (by simp [bandDir, bandHeight, h])⟩
      · exact ⟨-y.im, by simp [bandEnd]; constructor <;> linarith,
          Complex.ext (by simp [bandDir, bandHeight]; linarith) (by simp [bandDir])⟩
      · exact ⟨y.re, by simpa [bandEnd] using ⟨r1, r2⟩,
          Complex.ext (by simp [bandDir]) (by simp [bandDir, bandHeight]; linarith)⟩
  disjoint i j hij t ht := by
    rintro ⟨s, hs, he⟩
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h3, h4⟩ := hs
    fin_cases i <;> fin_cases j <;> simp_all [bandDir, bandHeight, bandEnd, Complex.ext_iff] <;>
      linarith
  corner_next i := by fin_cases i <;> apply Complex.ext <;> simp [bandDir, bandHeight, bandEnd]
  corner_inj i j h := by
    fin_cases i <;> fin_cases j <;> simp [bandDir, bandHeight, bandEnd, Complex.ext_iff] at h ⊢ <;>
      norm_num at h
  corner_indep i := by fin_cases i <;> simp [bandDir, complexCross]
  next_injective := add_left_injective 1
  next_ne i := by fin_cases i <;> decide
  next_next_ne i := by fin_cases i <;> decide
  next_transitive i j := ⟨(j - i).val, by revert i j; decide⟩

end Clasper
