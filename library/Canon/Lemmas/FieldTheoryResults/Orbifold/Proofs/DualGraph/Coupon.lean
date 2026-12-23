/-
Small smooth squares across a tetrahedron.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Coordinates
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The square of a coupon

At the centre of a tetrahedron there is a small smooth square which, in the coordinates of the
tetrahedron and scaled by its size, is as close as we like to a straight one running rightwards
and upwards.  It lies across the tetrahedron, is seen without overlap from the front, and the
lines leave it into their quarters, heading for their faces, with the front up.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.CouponSquare`: such a square with these properties.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_couponSquare`
-/

open Set Filter Function Metric RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

/-- The view from the front: `l₁ + l₂` and `l₀ + l₂`, as a linear map on velocities. -/
def shadow : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (a.1 + a.2.1, -a.1 - a.2.2)
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun c a => by ext <;> simp <;> ring }

/-- The values of the view. -/
theorem shadow_apply (a : ℝ × ℝ × ℝ) : shadow a = (a.1 + a.2.1, -a.1 - a.2.2) :=
  rfl

/-- The view is at most twice as large. -/
theorem norm_shadow_le (a : ℝ × ℝ × ℝ) : ‖shadow a‖ ≤ 2 * ‖a‖ := by
  simp only [shadow_apply, Prod.norm_def, Real.norm_eq_abs]
  have h1 := le_max_left |a.1| (max |a.2.1| |a.2.2|)
  have h2 := (le_max_left |a.2.1| |a.2.2|).trans (le_max_right |a.1| _)
  have h3 := (le_max_right |a.2.1| |a.2.2|).trans (le_max_right |a.1| _)
  have h4 := abs_add_le a.1 a.2.1
  have h5 := abs_sub (-a.1) a.2.2
  rw [abs_neg] at h5
  exact max_le (by linarith) (by linarith)

/-- The straight square of sign `e`, about its middle. -/
def straightSquare (e : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight rightStep +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e • upStep)

/-- The values of the straight square. -/
theorem straightSquare_apply (e : ℝ) (v : ℝ × ℝ) :
    straightSquare e v = (v.1 - e * v.2, v.1 + e * v.2, -v.1 - e * v.2) := by
  ext <;> simp [straightSquare, rightStep, upStep] <;> ring

/-- The enlarged square. -/
def wideSquare : Set (ℝ × ℝ) :=
  Icc (-1) 2 ×ˢ Icc (-1) 2

/-- The unit square lies in the enlarged one. -/
theorem unitSquare_subset_wideSquare : unitSquare ⊆ wideSquare := fun q hq =>
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- The place along the coupon of the line to the face without the vertex `i`. -/
def legPlace (i : Fin 4) : ℝ :=
  ![3 / 4, 1 / 4, 1 / 4, 3 / 4] i

/-- The side of a coupon of sign `e` on which that line lies: `1` on top and `-1` below. -/
def legSide (e : ℝ) (i : Fin 4) : ℝ :=
  e * (-1) ^ ((i : ℕ) + 1)

/-- The point of the straight stretch of that line at the distance `t` from the coupon, on the
enlarged square. -/
def legStart (e : ℝ) (i : Fin 4) (t : ℝ) : ℝ × ℝ :=
  (legPlace i, 1 / 2 + legSide e i * (1 / 2 + t))

/-- A side is `1` or `-1`. -/
theorem legSide_eq {e : ℝ} (he : e = 1 ∨ e = -1) (i : Fin 4) :
    legSide e i = 1 ∨ legSide e i = -1 := by
  rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with h | h <;>
    simp [legSide, h]

/-- The straight stretch stays on the enlarged square. -/
theorem legStart_mem {e : ℝ} (he : e = 1 ∨ e = -1) (i : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : legStart e i t ∈ wideSquare := by
  refine ⟨?_, ?_⟩
  · fin_cases i <;> norm_num [legStart, legPlace]
  · show 1 / 2 + legSide e i * (1 / 2 + t) ∈ Icc (-1 : ℝ) 2
    rcases legSide_eq he i with h | h <;> rw [h] <;> constructor <;> linarith [ht.1, ht.2]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}

/-- A small smooth square across the tetrahedron `s` of sign `e`, with the properties that the
lines of the dual graph need.

The square is `φ⁻¹` of a straight one in a chart `φ` at the centre, so that it is smooth
while the coordinates of a `C¹` tetrahedron are only `C¹`. -/
structure CouponSquare (s : T.Simplex 3) (e : ℝ) where
  /-- The square. -/
  square : ℝ × ℝ → M
  /-- The height over the middle beyond the square. -/
  threshold : ℝ
  threshold_lt : threshold < 1 / 6
  smooth : ∃ O, IsOpen O ∧ wideSquare ⊆ O ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ square O
  mem_cellInterior : ∀ q ∈ wideSquare, square q ∈ cellInterior s
  differentiableAt : ∀ q ∈ wideSquare, DifferentiableAt ℝ (cellCoord T s ∘ square) q
  across : ∀ q ∈ unitSquare, ∀ v : ℝ × ℝ, v ≠ 0 →
    0 < v.1 * (shadow (fderiv ℝ (cellCoord T s ∘ square) q v)).1 +
      e * v.2 * (shadow (fderiv ℝ (cellCoord T s ∘ square) q v)).2
  injOn_shadow : InjOn (shadow ∘ cellCoord T s ∘ square) wideSquare
  height_le : ∀ q ∈ unitSquare, ∀ i, height i (cellCoord T s (square q)) ≤ threshold
  lt_height : ∀ i, ∀ t ∈ Icc (1 / 4 : ℝ) (1 / 2),
    threshold < height i (cellCoord T s (square (legStart e i t)))
  inQuarter : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    InQuarter i (bary (cellCoord T s (square (legStart e i t))))
  falls : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    rate (fderiv ℝ (cellCoord T s ∘ square) (legStart e i t) (0, legSide e i)) i < 0
  front_up : ∀ i : Fin 4, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
    (-1 : ℝ) ^ (i : ℕ) * det3
      (fderiv ℝ (cellCoord T s ∘ square) (legStart e i t) (0, legSide e i))
      (sheetRow i) (-1, 1, 1) < 0
  faceStep_front : ∀ i,
    0 < e * det3 (fderiv ℝ (cellCoord T s ∘ square) (legStart e i 0) (1, 0))
      (fderiv ℝ (cellCoord T s ∘ square) (legStart e i 0) (0, 1)) (faceStep i)

section Straight

/-- The conditions on the scaled differential of a square of sign `e`. -/
def closeDifferentials (e : ℝ) : Set (ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) :=
  {L | ∀ i, rate (L (0, legSide e i)) i < 0 ∧
    (-1 : ℝ) ^ (i : ℕ) * det3 (L (0, legSide e i)) (sheetRow i) (-1, 1, 1) < 0 ∧
    0 < e * det3 (L (1, 0)) (L (0, 1)) (faceStep i)}

/-- These conditions are open. -/
theorem isOpen_closeDifferentials (e : ℝ) : IsOpen (closeDifferentials e) := by
  rw [closeDifferentials, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [ofPred_and, ofPred_and]
  have hev : ∀ v : ℝ × ℝ, Continuous fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v := fun v =>
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) v).continuous
  have hdet : Continuous fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 p.1 p.2.1 p.2.2 := by
    unfold det3
    fun_prop
  refine (isOpen_lt ((continuous_apply i).comp (rate.continuous.comp (hev _)))
    continuous_const).inter ((isOpen_lt ?_ continuous_const).inter (isOpen_lt continuous_const ?_))
  · exact continuous_const.mul (hdet.comp ((hev _).prodMk
      (continuous_const.prodMk continuous_const)))
  · exact continuous_const.mul (hdet.comp ((hev _).prodMk ((hev _).prodMk continuous_const)))

/-- The straight square satisfies them. -/
theorem straightSquare_mem {e : ℝ} (he : e = 1 ∨ e = -1) :
    straightSquare e ∈ closeDifferentials e := by
  intro i
  have h : straightSquare e (0, legSide e i) = awayStep i := by
    rcases he with rfl | rfl <;>
      simp [straightSquare, legSide, awayStep, pow_succ]
  refine ⟨?_, h ▸ det3_front i, ?_⟩
  · rw [h, rate_awayStep_self]
    norm_num
  · have hd : det3 (straightSquare e (1, 0)) (straightSquare e (0, 1)) (faceStep i) =
        e * det3 rightStep upStep (faceStep i) := by
      simp [straightSquare, det3, rightStep, upStep]
      ring
    rw [hd, det3_rightStep_upStep_faceStep]
    rcases he with rfl | rfl <;> norm_num

variable {e η κ : ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The map `G` is, at the scale `η` and up to `κ`, the straight square of sign `e` about the
centre, with its differential. -/
structure IsNearStraight (e η κ : ℝ) (G : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  sign : e = 1 ∨ e = -1
  pos : 0 < η
  le : κ ≤ 1 / 100
  hasFDerivAt : ∀ q ∈ wideSquare, ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt G (η • L) q ∧
    ‖L - straightSquare e‖ ≤ κ ∧ L ∈ closeDifferentials e
  value : ∀ q ∈ wideSquare,
    ‖G q - centre - η • straightSquare e (q - (1 / 2, 1 / 2))‖ ≤ η * (2 * κ)

/-- The three coordinates of the error. -/
theorem IsNearStraight.coord_le (h : IsNearStraight e η κ G) {q : ℝ × ℝ} (hq : q ∈ wideSquare) :
    |(G q).1 - 1 / 4 - η * ((q.1 - 1 / 2) - e * (q.2 - 1 / 2))| ≤ η * (2 * κ) ∧
      |(G q).2.1 - 1 / 4 - η * ((q.1 - 1 / 2) + e * (q.2 - 1 / 2))| ≤ η * (2 * κ) ∧
      |(G q).2.2 - 1 / 4 - η * (-(q.1 - 1 / 2) - e * (q.2 - 1 / 2))| ≤ η * (2 * κ) := by
  have h' := h.value q hq
  simp only [straightSquare_apply, centre, Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h'
  exact ⟨(le_max_left _ _).trans h', ((le_max_left _ _).trans (le_max_right _ _)).trans h',
    ((le_max_right _ _).trans (le_max_right _ _)).trans h'⟩

/-- It lies across the tetrahedron. -/
theorem IsNearStraight.across (h : IsNearStraight e η κ G) {q : ℝ × ℝ} (hq : q ∈ wideSquare)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < v.1 * (shadow (fderiv ℝ G q v)).1 + e * v.2 * (shadow (fderiv ℝ G q v)).2 := by
  obtain ⟨L, hL, hLS, -⟩ := h.hasFDerivAt q hq
  rw [hL.fderiv, smul_apply, map_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set u := L v
  have hu : ‖shadow u - shadow (straightSquare e v)‖ ≤ 2 * (κ * ‖v‖) := by
    rw [← map_sub]
    exact (norm_shadow_le _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm (L - straightSquare e) v).trans
        (mul_le_mul_of_nonneg_right hLS (norm_nonneg v))) zero_le_two)
  simp only [straightSquare_apply, shadow_apply, Prod.norm_def, Real.norm_eq_abs,
    Prod.fst_sub, Prod.snd_sub, max_le_iff, abs_le] at hu
  have hv0 : 0 < max |v.1| |v.2| := by
    rcases eq_or_ne v.1 0 with h1 | h1
    · exact lt_max_of_lt_right (abs_pos.2 fun h2 => hv (Prod.ext h1 h2))
    · exact lt_max_of_lt_left (abs_pos.2 h1)
  simp only [shadow_apply]
  obtain ⟨⟨l1, u1⟩, l2, u2⟩ := hu
  have hm1 := le_max_left |v.1| |v.2|
  have hm2 := le_max_right |v.1| |v.2|
  set m := max |v.1| |v.2|
  have hsq : m * m ≤ v.1 * v.1 + v.2 * v.2 := by
    rcases max_choice |v.1| |v.2| with h1 | h1 <;>
      rw [show m = _ from h1, abs_mul_abs_self] <;> nlinarith
  have habs : |e| = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  have he2 : e * e = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  have b1 : |v.1 * (u.1 + u.2.1 - 2 * v.1)| ≤ m * (2 * (κ * m)) := by
    rw [abs_mul]
    exact mul_le_mul hm1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hv0.le
  have b2 : |e * v.2 * (-u.1 - u.2.2 - 2 * e * v.2)| ≤ m * (2 * (κ * m)) := by
    rw [abs_mul, abs_mul, habs, one_mul]
    exact mul_le_mul hm2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hv0.le
  have hpos : 0 < v.1 * (u.1 + u.2.1) + e * v.2 * (-u.1 - u.2.2) := by
    have : v.1 * (u.1 + u.2.1) + e * v.2 * (-u.1 - u.2.2) =
        2 * (v.1 * v.1) + 2 * (v.2 * v.2) * (e * e) + v.1 * (u.1 + u.2.1 - 2 * v.1) +
          e * v.2 * (-u.1 - u.2.2 - 2 * e * v.2) := by ring
    rw [this, he2]
    nlinarith [(abs_le.1 b1).1, (abs_le.1 b2).1, mul_pos hv0 hv0, h.le]
  nlinarith [mul_pos h.pos hpos]

/-- It is seen without overlap. -/
theorem IsNearStraight.injOn_shadow (h : IsNearStraight e η κ G) :
    InjOn (shadow ∘ G) wideSquare := by
  intro q hq q' hq' heq
  choose! L hL hLS _ using h.hasFDerivAt
  have hs : ∀ y ∈ wideSquare, HasFDerivWithinAt (shadow ∘ G) (shadow.comp (η • L y)) wideSquare y :=
    fun y hy => (shadow.hasFDerivAt.comp y (hL y hy)).hasFDerivWithinAt
  have hb : ∀ y ∈ wideSquare,
      ‖shadow.comp (η • L y) - shadow.comp (η • straightSquare e)‖ ≤ η * (2 * κ) := fun y hy => by
    have hκ : 0 ≤ κ := (norm_nonneg _).trans (hLS y hy)
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg h.pos.le (mul_nonneg zero_le_two hκ)) fun v => ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, ← map_sub, ← smul_sub]
    refine (norm_shadow_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h.pos]
    have h1 : ‖L y v - straightSquare e v‖ ≤ κ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm (L y - straightSquare e) v).trans
        (mul_le_mul_of_nonneg_right (hLS y hy) (norm_nonneg v))
    nlinarith [mul_le_mul_of_nonneg_left h1 h.pos.le]
  have h' := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hs hb
    ((convex_Icc _ _).prod (convex_Icc _ _) : Convex ℝ wideSquare) hq hq'
  rw [← heq, sub_self, zero_sub, norm_neg] at h'
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos h.pos, straightSquare_apply, shadow_apply, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub] at h'
  have habs : |e| = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  have e1 : q'.1 - q.1 - e * (q'.2 - q.2) + (q'.1 - q.1 + e * (q'.2 - q.2)) =
      2 * (q'.1 - q.1) := by ring
  have e2 : -(q'.1 - q.1 - e * (q'.2 - q.2)) - (-(q'.1 - q.1) - e * (q'.2 - q.2)) =
      2 * e * (q'.2 - q.2) := by ring
  rw [e1, e2, abs_mul, abs_mul, abs_mul, habs, abs_two, mul_one,
    ← mul_max_of_nonneg _ _ zero_le_two] at h'
  have hz0 : 0 ≤ max |q'.1 - q.1| |q'.2 - q.2| := le_max_of_le_left (abs_nonneg _)
  have hz : max |q'.1 - q.1| |q'.2 - q.2| ≤ 0 := by
    nlinarith [h.pos, h.le, mul_nonneg h.pos.le hz0]
  exact Prod.ext (by linarith [abs_nonpos_iff.1 ((le_max_left _ _).trans hz)])
    (by linarith [abs_nonpos_iff.1 ((le_max_right _ _).trans hz)])

/-- The height over the middle is minus the sum of the first and the third coordinate, signed. -/
theorem height_eq (i : Fin 4) (z : ℝ × ℝ × ℝ) :
    height i z = (-1) ^ ((i : ℕ) + 1) * (1 / 2 - z.1 - z.2.2) := by
  simp [height, bary_apply]
  ring_nf

/-- The heights on the square are small. -/
theorem IsNearStraight.height_le (h : IsNearStraight e η κ G) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (i : Fin 4) : height i (G q) ≤ 5 / 4 * η := by
  obtain ⟨h1, -, h3⟩ := h.coord_le (unitSquare_subset_wideSquare hq)
  rw [abs_le] at h1 h3
  have hk := mul_le_mul_of_nonneg_left h.le h.pos.le
  have ha := mul_le_mul_of_nonneg_left hq.2.1 h.pos.le
  have hb := mul_le_mul_of_nonneg_left hq.2.2 h.pos.le
  rw [height_eq]
  rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with hp | hp <;> rcases h.sign with rfl | rfl <;>
    rw [hp] <;> linarith

/-- The straight stretches are higher beyond a quarter. -/
theorem IsNearStraight.lt_height (h : IsNearStraight e η κ G) (i : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) : 5 / 4 * η < height i (G (legStart e i t)) := by
  obtain ⟨h1, -, h3⟩ := h.coord_le (legStart_mem h.sign i ⟨by linarith [ht.1], ht.2⟩)
  rw [abs_le] at h1 h3
  have hk := mul_le_mul_of_nonneg_left h.le h.pos.le
  have hk' := mul_le_mul_of_nonneg_left ht.1 h.pos.le
  have := h.pos
  simp only [legStart, legSide] at h1 h3 ⊢
  rw [height_eq]
  rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with hp | hp <;> rcases h.sign with rfl | rfl <;>
    rw [hp] at h1 h3 ⊢ <;> linarith

/-- The straight stretches are in their quarters. -/
theorem IsNearStraight.inQuarter (h : IsNearStraight e η κ G) (i : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) : InQuarter i (bary (G (legStart e i t))) := by
  obtain ⟨h1, h2, h3⟩ := h.coord_le (legStart_mem h.sign i ht)
  rw [abs_le] at h1 h2 h3
  have hk := mul_le_mul_of_nonneg_left h.le h.pos.le
  have hk' := mul_nonneg h.pos.le ht.1
  have := h.pos
  simp only [legStart, legSide] at h1 h2 h3
  rcases h.sign with rfl | rfl <;> fin_cases i <;>
    simp [InQuarter, bary_apply, legStart, legSide, legPlace, Fin.add_def,
      Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead] at h1 h2 h3 ⊢ <;>
    constructor <;> linarith

/-- Along the straight stretches the coordinate of the opposite vertex falls and the front is on
the positive side of the sheets, and the step along a face is in front. -/
theorem IsNearStraight.differentials (h : IsNearStraight e η κ G) (i : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    rate (fderiv ℝ G (legStart e i t) (0, legSide e i)) i < 0 ∧
      (-1 : ℝ) ^ (i : ℕ) * det3 (fderiv ℝ G (legStart e i t) (0, legSide e i))
        (sheetRow i) (-1, 1, 1) < 0 ∧
      0 < e * det3 (fderiv ℝ G (legStart e i t) (1, 0)) (fderiv ℝ G (legStart e i t) (0, 1))
        (faceStep i) := by
  obtain ⟨L, hL, -, hLc⟩ := h.hasFDerivAt _ (legStart_mem h.sign i ht)
  obtain ⟨h1, h2, h3⟩ := hLc i
  have e1 : ∀ a b c : ℝ × ℝ × ℝ, det3 (η • a) b c = η * det3 a b c := fun a b c => by
    simp [det3]; ring
  have e2 : ∀ a b c : ℝ × ℝ × ℝ, det3 (η • a) (η • b) c = η * η * det3 a b c := fun a b c => by
    simp [det3]; ring
  rw [hL.fderiv, smul_apply, smul_apply, smul_apply, map_smul, Pi.smul_apply, smul_eq_mul, e1, e2]
  refine ⟨mul_neg_of_pos_of_neg h.pos h1, ?_, ?_⟩
  · rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg h.pos h2
  · rw [mul_left_comm]
    exact mul_pos (mul_pos h.pos h.pos) h3

end Straight

/-- **A square across a tetrahedron** exists. -/
theorem exists_couponSquare (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) {e : ℝ}
    (he : e = 1 ∨ e = -1) : Nonempty (CouponSquare s e) := by
  classical
  have hc : centre ∈ openCell := fun j => by fin_cases j <;> norm_num [bary_apply, centre]
  have hcc := openCell_subset hc
  set x := cellPoint T s centre
  have hx : x ∈ cellInterior s := cellPoint_mem_cellInterior s hc
  set φ := extChartAt (𝓡∂ (2 + 1)) x
  set p₀ := φ x
  set O := interior φ.target ∩ φ.symm ⁻¹' cellInterior s
  have hO : IsOpen O :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      (isOpen_cellInterior s)
  have hback : φ.symm p₀ = x := φ.left_inv (mem_extChartAt_source x)
  have hp₀ : p₀ ∈ O := by
    refine ⟨?_, by simpa [hback] using hx⟩
    have hi : (𝓡∂ (2 + 1)).IsInteriorPoint x := cellInterior_subset_interior hT s hx
    exact ((𝓡∂ (2 + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas _ x) (mem_chart_source _ x)).1 hi
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) ∞ φ.symm O :=
    (contMDiffOn_extChartAt_symm x).mono (inter_subset_left.trans interior_subset)
  set F : EuclideanSpace ℝ (Fin (2 + 1)) → ℝ × ℝ × ℝ := cellCoord T s ∘ φ.symm
  have hF : ContDiffOn ℝ 1 F O := fun y hy => by
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (contMDiffAt_cellCoord hT hy.2).comp y
      ((hsymm.contMDiffAt (hO.mem_nhds hy)).of_le (by simp))
  have hFd : ∀ y ∈ O, HasFDerivAt F (fderiv ℝ F y) y := fun y hy =>
    ((hF.contDiffAt (hO.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hFc : F p₀ = centre := by
    show cellCoord T s (φ.symm p₀) = centre
    rw [hback]
    exact cellCoord_cellPoint s hcc
  -- the differential at the centre inverts the frame
  have hleft : ∀ v, fderiv ℝ F p₀ (cellFrame T s centre v) = v := fun v => by
    have hP := (hasMFDerivWithinAt_cellPoint hT s hcc).2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, preimage_id_eq, modelWithCornersSelf_coe, range_id,
      inter_univ, comp_id] at hP
    have hPa : HasFDerivAt (φ ∘ cellPoint T s) (cellFrame T s centre) centre :=
      HasFDerivWithinAt.hasFDerivAt hP
        (mem_of_superset (isOpen_openCell.mem_nhds hc) openCell_subset)
    have hsrc : ∀ᶠ z in 𝓝 centre, cellPoint T s z ∈ φ.source :=
      ((hasMFDerivWithinAt_cellPoint hT s hcc).1.continuousAt
        (mem_of_superset (isOpen_openCell.mem_nhds hc) openCell_subset)).eventually_mem
          ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    have hid : F ∘ (φ ∘ cellPoint T s) =ᶠ[𝓝 centre] id := by
      filter_upwards [hsrc, isOpen_openCell.mem_nhds hc] with z hz hzc
      show cellCoord T s (φ.symm (φ (cellPoint T s z))) = z
      rw [φ.left_inv hz]
      exact cellCoord_cellPoint s (openCell_subset hzc)
    have h := ((hFd p₀ hp₀).comp centre hPa).congr_of_eventuallyEq hid.symm
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id centre)) v
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (cellFrame T s centre).comp (straightSquare e)
  -- the tolerance
  obtain ⟨κ, hκ, hκ', hκV⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 100 ∧
      ball (straightSquare e) (2 * κ) ⊆ closeDifferentials e := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (isOpen_closeDifferentials e) _ (straightSquare_mem he)
    exact ⟨min (r / 2) (1 / 100), lt_min (half_pos hr) (by norm_num), min_le_right _ _,
      (ball_subset_ball (by linarith [min_le_left (r / 2) (1 / 100 : ℝ)])).trans h⟩
  set κ₀ := κ / (2 * (‖A‖ + 1))
  have hκ₀ : 0 < κ₀ := by positivity
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y ∈ ball p₀ r,
      y ∈ O ∧ ‖fderiv ℝ F y - fderiv ℝ F p₀‖ ≤ κ₀ := by
    have h1 : ∀ᶠ y in 𝓝 p₀, y ∈ O ∧ ‖fderiv ℝ F y - fderiv ℝ F p₀‖ ≤ κ₀ := by
      refine (hO.eventually_mem hp₀).and ?_
      have hct := ((hF.contDiffAt (hO.mem_nhds hp₀)).continuousAt_fderiv one_ne_zero).sub
        (continuousAt_const (y := fderiv ℝ F p₀))
      filter_upwards [hct.norm.eventually (gt_mem_nhds (show ‖fderiv ℝ F p₀ - fderiv ℝ F p₀‖ < κ₀
        by simpa using hκ₀))] with y hy using hy.le
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨r, hr, h⟩
  set η := min (1 / 10) (r / (2 * (‖A‖ + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  set half : ℝ × ℝ := (1 / 2, 1 / 2)
  set w : ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun q => p₀ + η • A (q - half)
  have hhalf : ∀ q ∈ wideSquare, ‖q - half‖ ≤ 3 / 2 := fun q hq => by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, half]
    refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;>
      linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hwB : ∀ q ∈ wideSquare, w q ∈ ball p₀ r := fun q hq => by
    rw [mem_ball, dist_eq_norm]
    simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have h1 : ‖A (q - half)‖ ≤ (‖A‖ + 1) * (3 / 2) :=
      (A.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hhalf q hq)
        (norm_nonneg _) (by positivity))
    have h2 : η * (2 * (‖A‖ + 1)) ≤ r :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 hη0.le, norm_nonneg A]
  have hFA : ∀ v, fderiv ℝ F p₀ (A v) = straightSquare e v := fun v => hleft _
  -- the scaled coordinates
  have hd : ∀ q ∈ wideSquare, HasFDerivAt (fun q => F (w q))
      (η • (fderiv ℝ F (w q)).comp A) q := fun q hq => by
    have hw : HasFDerivAt w (η • A) q :=
      (((A.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const half)).const_smul η).const_add p₀)
    exact ((hFd _ (hball _ (hwB q hq)).1).comp q hw).congr_fderiv (by ext <;> simp)
  have hA : ∀ q ∈ wideSquare, ‖(fderiv ℝ F (w q)).comp A - straightSquare e‖ ≤ κ := fun q hq => by
    have h0 : straightSquare e = (fderiv ℝ F p₀).comp A := by
      exact ContinuousLinearMap.ext fun v => (hFA v).symm
    rw [h0, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hball _ (hwB q hq)).2 (norm_nonneg _)).trans ?_)
    have : κ₀ * (2 * (‖A‖ + 1)) = κ := div_mul_cancel₀ _ (by positivity)
    nlinarith [norm_nonneg A]
  have hval : ∀ q ∈ wideSquare,
      ‖F (w q) - centre - η • straightSquare e (q - half)‖ ≤ η * (2 * κ) := fun q hq => by
    have hsub : ball p₀ r ⊆ O := fun y hy => (hball y hy).1
    have h := (convex_ball p₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := F) (φ := fderiv ℝ F p₀) (fun y hy => (hFd y (hsub hy)).hasFDerivWithinAt)
      (fun y hy => (hball y hy).2) (mem_ball_self hr) (hwB q hq)
    rw [hFc] at h
    have hv : fderiv ℝ F p₀ (w q - p₀) = η • straightSquare e (q - half) := by
      simp only [w, add_sub_cancel_left, map_smul, hFA]
    rw [hv] at h
    refine h.trans ?_
    simp only [w, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
    have h1 : ‖A (q - half)‖ ≤ (‖A‖ + 1) * (3 / 2) :=
      (A.le_opNorm _).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hhalf q hq)
        (norm_nonneg _) (by positivity))
    have h2 : κ₀ * (2 * (‖A‖ + 1)) = κ := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ₀.le hη0.le), mul_pos hη0 hκ,
      norm_nonneg A]
  have hwc : Continuous w :=
    continuous_const.add ((A.continuous.comp (continuous_id.sub continuous_const)).const_smul η)
  have hG : IsNearStraight e η κ (cellCoord T s ∘ fun q => φ.symm (w q)) :=
    ⟨he, hη0, hκ', fun q hq => ⟨_, hd q hq, hA q hq,
      hκV (mem_ball_iff_norm.2 ((hA q hq).trans_lt (by linarith)))⟩, hval⟩
  refine ⟨{
    square := fun q => φ.symm (w q)
    threshold := 5 / 4 * η
    threshold_lt := by linarith [min_le_left (1 / 10 : ℝ) (r / (2 * (‖A‖ + 1)))]
    smooth := ⟨w ⁻¹' O, hO.preimage hwc, fun q hq => (hball _ (hwB q hq)).1,
      hsymm.comp (contDiff_const.add ((A.contDiff.comp
        (contDiff_id.sub contDiff_const)).const_smul η)).contMDiff.contMDiffOn fun q hq => hq⟩
    mem_cellInterior := fun q hq => (hball _ (hwB q hq)).1.2
    differentiableAt := fun q hq => (hd q hq).differentiableAt
    across := fun q hq v hv => hG.across (unitSquare_subset_wideSquare hq) hv
    injOn_shadow := hG.injOn_shadow
    height_le := fun q hq i => hG.height_le hq i
    lt_height := fun i t ht => hG.lt_height i ht
    inQuarter := fun i t ht => hG.inQuarter i ht
    falls := fun i t ht => (hG.differentials i ht).1
    front_up := fun i t ht => (hG.differentials i ht).2.1
    faceStep_front := fun i => (hG.differentials i ⟨le_rfl, by norm_num⟩).2.2 }⟩

end FieldTheoryResults.Orbifold.Dual

end
