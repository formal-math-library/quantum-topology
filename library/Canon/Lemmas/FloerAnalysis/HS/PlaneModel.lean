/-
The circles of the plane model of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsNormalForm
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The plane model of a handleslide

In the normal form the pair of pants lies inside the circle of diameter `[outLeft, outRight]` and
outside those of `[oldLeft, oldRight]` (the circle replaced) and `[keptLeft, keptRight]` (the
circle kept).  All the curves of the model are circles with real centres, given by their
diameters:

* `roundCurve`: the parametrised circles, which make model M;
* `niceOuterCurve`, `niceInnerCurve`: the nice model N, in which the first leaves out a thin cap
  of each hole and the second, inside it, contains a thin cap of the old hole and leaves out a
  wider cap of the kept one.

On a circle with real centre the form of another is an affine function of the real part, so its
bounds are attained on the axis: containment and disjointness are read on the diameters.

## Main results

* `FloerAnalysis.HS.roundForm_mem_uIcc`: the bounds on the axis.
* `FloerAnalysis.HS.PantsShape.exists_margin`: circles nearly inside the pants lie in the chart.
-/

noncomputable section

open Set Complex

namespace FloerAnalysis.HS

/-- The parametrised circle with diameter `[a, b]`. -/
def roundCurve (a b : ℝ) (u : Circle) : ℂ :=
  ((a + b) / 2 : ℝ) + ((b - a) / 2 : ℝ) * (u : ℂ)

/-- The parametrised circle lies on the zero set of its form. -/
theorem roundForm_roundCurve (a b : ℝ) (u : Circle) : roundForm a b (roundCurve a b u) = 0 := by
  rw [roundForm_eq_norm, roundCurve, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    norm_real, Real.norm_eq_abs, sq_abs, sub_self]

/-- The parametrised circle covers the zero set of its form. -/
theorem range_roundCurve {a b : ℝ} (h : a < b) : range (roundCurve a b) = roundCircle a b := by
  refine Subset.antisymm (range_subset_iff.2 fun u => roundForm_roundCurve a b u) fun z hz => ?_
  have hr : 0 < (b - a) / 2 := by linarith
  have hnorm : ‖z - ((a + b) / 2 : ℝ)‖ = (b - a) / 2 :=
    mem_sphere_iff_norm.1 ((roundForm_eq_zero_iff h.le z).1 hz)
  refine ⟨⟨(z - ((a + b) / 2 : ℝ)) / ((b - a) / 2 : ℝ), ?_⟩, ?_⟩
  · show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, hnorm, norm_real, Real.norm_of_nonneg hr.le,
      div_self hr.ne']
  · simp only [roundCurve]
    rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hr.ne'), add_sub_cancel]

/-- On the circle of diameter `[a, b]` the form of `[p, q]` lies between its values at `a` and
`b`. -/
theorem roundForm_mem_uIcc {a b p q : ℝ} (hab : a ≤ b) {z : ℂ} (hz : roundForm a b z = 0) :
    roundForm p q z ∈ uIcc (roundForm p q a) (roundForm p q b) := by
  rw [roundForm_eq] at hz
  have hre : a ≤ z.re ∧ z.re ≤ b := by
    constructor <;> nlinarith [sq_nonneg z.im]
  have hval : roundForm p q z = (a + b - p - q) * z.re + (p * q - a * b) := by
    rw [roundForm_eq]
    linear_combination hz
  have ha : roundForm p q a = (a + b - p - q) * a + (p * q - a * b) := by
    simp [roundForm_eq]; ring
  have hb : roundForm p q b = (a + b - p - q) * b + (p * q - a * b) := by
    simp [roundForm_eq]; ring
  rw [hval, ha, hb]
  rcases le_total 0 (a + b - p - q) with h | h
  · rw [uIcc_of_le (by nlinarith)]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [uIcc_of_ge (by nlinarith)]
    exact ⟨by nlinarith, by nlinarith⟩

/-- The ends of the three diameters of a pair of pants in normal form. -/
structure PantsShape where
  /-- Left end of the outer circle. -/
  outLeft : ℝ
  /-- Left end of the old circle. -/
  oldLeft : ℝ
  /-- Right end of the old circle. -/
  oldRight : ℝ
  /-- Left end of the kept circle. -/
  keptLeft : ℝ
  /-- Right end of the kept circle. -/
  keptRight : ℝ
  /-- Right end of the outer circle. -/
  outRight : ℝ
  outLeft_lt : outLeft < oldLeft
  old_lt : oldLeft < oldRight
  oldRight_lt : oldRight < keptLeft
  kept_lt : keptLeft < keptRight
  keptRight_lt : keptRight < outRight

namespace PantsShape

variable (p : PantsShape)

/-- The closed pair of pants. -/
def pants : Set ℂ :=
  roundPants p.outLeft p.oldLeft p.oldRight p.keptLeft p.keptRight p.outRight

/-- The outer curve of the nice model N: it leaves out caps of depth `e` of both holes. -/
def niceOuterCurve (e : ℝ) : Circle → ℂ :=
  roundCurve (p.oldLeft + e) (p.keptRight - e)

/-- The inner curve of the nice model N: it contains a cap of depth `e` of the old hole and
leaves out a cap of depth `2 e` of the kept one. -/
def niceInnerCurve (e : ℝ) : Circle → ℂ :=
  roundCurve (p.oldRight - e) (p.keptRight - 2 * e)

/-- The pants with its boundary pushed out by the margin `ε`. -/
def thickened (ε : ℝ) : Set ℂ :=
  {z | roundForm p.outLeft p.outRight z ≤ ε ∧ -ε ≤ roundForm p.oldLeft p.oldRight z ∧
    -ε ≤ roundForm p.keptLeft p.keptRight z}

/-- An open set containing the pants contains a thickening of it. -/
theorem exists_margin {V : Set ℂ} (hV : IsOpen V) (h : p.pants ⊆ V) :
    ∃ ε > 0, p.thickened ε ⊆ V := by
  set f : ℂ → ℝ := fun z => max (roundForm p.outLeft p.outRight z)
    (max (-roundForm p.oldLeft p.oldRight z) (-roundForm p.keptLeft p.keptRight z)) with hf
  have hcont : ∀ a b, Continuous (roundForm a b) := fun a b => by
    unfold roundForm; fun_prop
  have hfc : Continuous f := (hcont _ _).max ((hcont _ _).neg.max (hcont _ _).neg)
  have hmem : ∀ {ε : ℝ} {z : ℂ}, z ∈ p.thickened ε ↔ f z ≤ ε := by
    intro ε z
    simp only [thickened, mem_ofPred_eq, hf, max_le_iff, neg_le]
  have hK : IsCompact (p.thickened 1 \ V) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have heq : p.thickened 1 \ V = {z | f z ≤ (1 : ℝ)} ∩ Vᶜ := by ext z; simp [hmem]
      rw [heq]
      exact (isClosed_le hfc continuous_const).inter hV.isClosed_compl
    · refine Bornology.IsBounded.subset
        (Metric.isBounded_closedBall (x := (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
          (r := Real.sqrt (1 + ((p.outRight - p.outLeft) / 2) ^ 2))) fun z hz => ?_
      have h1 := hz.1.1
      rw [roundForm_eq_norm] at h1
      rw [mem_closedBall_iff_norm]
      exact Real.le_sqrt_of_sq_le (by linarith)
  rcases (p.thickened 1 \ V).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, sdiff_eq_empty.1 he⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hfc.continuousOn
  have hpos : 0 < f z₀ := by
    by_contra hle
    have := hmem.2 (not_lt.1 hle)
    exact hz₀.2 (h ⟨this.1, by linarith [this.2.1], by linarith [this.2.2]⟩)
  refine ⟨min 1 (f z₀ / 2), lt_min one_pos (half_pos hpos), fun z hz => ?_⟩
  by_contra hzV
  have h1 : f z ≤ min 1 (f z₀ / 2) := hmem.1 hz
  have h2 : f z₀ ≤ f z := hmin (show z ∈ p.thickened 1 \ V from
    ⟨hmem.2 (h1.trans (min_le_left _ _)), hzV⟩)
  linarith [h1.trans (min_le_right _ _)]

/-- A circle whose two points on the axis lie in the thickening lies there. -/
theorem range_roundCurve_subset {a b ε : ℝ} (hab : a < b) (ha : (a : ℂ) ∈ p.thickened ε)
    (hb : (b : ℂ) ∈ p.thickened ε) : range (roundCurve a b) ⊆ p.thickened ε := by
  rintro z hz
  rw [range_roundCurve hab] at hz
  have key : ∀ c d, roundForm c d z ∈ uIcc (roundForm c d a) (roundForm c d b) :=
    fun c d => roundForm_mem_uIcc hab.le hz
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  exact ⟨(key _ _).2.trans (max_le ha1 hb1), (le_min ha2 hb2).trans (key _ _).1,
    (le_min ha3 hb3).trans (key _ _).1⟩

end PantsShape

/-- A circle whose diameter lies strictly inside that of another is disjoint from it. -/
theorem disjoint_roundCurve {a b c d : ℝ} (hca : c < a) (hab : a < b) (hbd : b < d) :
    Disjoint (range (roundCurve a b)) (range (roundCurve c d)) := by
  rw [range_roundCurve hab, range_roundCurve (hca.trans (hab.trans hbd))]
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  have h := (roundForm_mem_uIcc (p := c) (q := d) hab.le hz).2
  rw [hz', roundForm_eq, roundForm_eq] at h
  simp only [ofReal_re, ofReal_im, zero_pow two_ne_zero, add_zero] at h
  rcases max_cases ((a - c) * (a - d)) ((b - c) * (b - d)) with ⟨h', -⟩ | ⟨h', -⟩ <;>
    rw [h'] at h <;> nlinarith

/-- Circles with separated diameters are disjoint. -/
theorem disjoint_roundCurve_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Disjoint (range (roundCurve a b)) (range (roundCurve c d)) := by
  rw [range_roundCurve hab, range_roundCurve hcd]
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  simp only [roundCircle, mem_ofPred_eq, roundForm_eq] at hz hz'
  have h1 : z.re ≤ b := by nlinarith [sq_nonneg z.im]
  have h2 : c ≤ z.re := by nlinarith [sq_nonneg z.im]
  linarith

end FloerAnalysis.HS
