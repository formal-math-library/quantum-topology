/-
Crossing charts of the real circle and the unit circle on the Riemann sphere.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleRegions

/-!
# The two crossings of two great circles

For `s = 1` and for `s = -1` the Möbius map `v ↦ (v - s) / (v + s)` carries a neighbourhood of
`s` in the Riemann sphere onto the unit disc, the real circle to the real axis and the unit
circle to the imaginary axis.  So it is a crossing chart at `s`, and the middles of its four
quarters lie in the four regions of the two circles.

## Main results

* `FloerAnalysis.GreatCircles.isCrossingChart_crossingMap`: the crossing chart.
* `FloerAnalysis.GreatCircles.crossingMap_quarter_mem`: the regions of the four quarters.
-/

open Set Topology Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

namespace FloerAnalysis

namespace GreatCircles

open HeegaardFloer HeegaardFloer.SphereMaslov

noncomputable section

/-- The Möbius map `v ↦ (v - s) / (v + s)`, from the half plane of the points nearer to `s` than
to `-s` onto the unit disc. -/
def crossingMap (s : ℂ) (hs : s ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun v := (v - s) / (v + s)
  invFun z := s * (1 + z) / (1 - z)
  source := {v | ‖v - s‖ < ‖v + s‖}
  target := ball 0 1
  map_source' v hv := by
    have h : 0 < ‖v + s‖ := (norm_nonneg _).trans_lt hv
    rw [mem_ball_zero_iff, norm_div, div_lt_one h]
    exact hv
  map_target' z hz := by
    rw [mem_ball_zero_iff] at hz
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at hz; simp at hz
    have e1 : s * (1 + z) / (1 - z) - s = 2 * s * z / (1 - z) := by
      field_simp
      ring
    have e2 : s * (1 + z) / (1 - z) + s = 2 * s / (1 - z) := by
      field_simp
      ring
    change ‖s * (1 + z) / (1 - z) - s‖ < ‖s * (1 + z) / (1 - z) + s‖
    rw [e1, e2, norm_div, norm_div, norm_mul]
    gcongr
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 (by simp [hs])) hz
  left_inv' v hv := by
    have h : v + s ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hv)
    have h' : 1 - (v - s) / (v + s) = 2 * s / (v + s) := by
      field_simp
      ring
    have h'' : 1 + (v - s) / (v + s) = 2 * v / (v + s) := by
      field_simp
      ring
    rw [h', h'']
    field_simp
  right_inv' z hz := by
    rw [mem_ball_zero_iff] at hz
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at hz; simp at hz
    have e1 : s * (1 + z) / (1 - z) - s = 2 * s * z / (1 - z) := by
      field_simp
      ring
    have e2 : s * (1 + z) / (1 - z) + s = 2 * s / (1 - z) := by
      field_simp
      ring
    rw [e1, e2]
    field_simp
  open_source := isOpen_lt (by fun_prop) (by fun_prop)
  open_target := isOpen_ball
  continuousOn_toFun := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    exact norm_pos_iff.1 ((norm_nonneg _).trans_lt hv)
  continuousOn_invFun := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    exact sub_ne_zero.2 fun h => by rw [← h] at hz; simp at hz

/-- The crossing map as a chart of the surface, the whole sphere. -/
def crossingChartAt (s : ℂ) (hs : s ≠ 0) :
    OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ :=
  ((Homeomorph.Set.univ (OnePoint ℂ)).toOpenPartialHomeomorph).trans
    (chartZero.trans (crossingMap s hs))

/-- The target of the crossing chart is the open unit disc. -/
theorem crossingChartAt_target (s : ℂ) (hs : s ≠ 0) :
    (crossingChartAt s hs).target = ball 0 1 := by
  simp [crossingChartAt, crossingMap, chartZero_target]

/-- The inverse of the crossing chart. -/
theorem crossingChartAt_symm (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    (((crossingChartAt s hs).symm z : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) =
      ((s * (1 + z) / (1 - z) : ℂ) : OnePoint ℂ) :=
  rfl

/-- The crossing map is a crossing chart at `1` and at `-1`. -/
theorem isCrossingChart_crossingMap {s : ℂ} (hs : s = 1 ∨ s = -1) :
    Manifold3.IsCrossingChart univ (realCircle 0) (unitCircle 0) (s : OnePoint ℂ)
      (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
  have h0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  refine ⟨crossingChartAt_target s h0, by rw [crossingChartAt_symm]; simp, fun z hz => ?_⟩
  rw [mem_ball_zero_iff] at hz
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at hz; simp at hz
  rw [crossingChartAt_symm, coe_mem_realCircle, coe_mem_unitCircle]
  have hN : normSq (1 - z) ≠ 0 := by simpa [normSq_eq_zero] using h1
  have him : (s * (1 + z) / (1 - z)).im = 2 * s.re * z.im / normSq (1 - z) := by
    rw [div_im, ← sub_div]
    congr 1
    rcases hs with rfl | rfl <;> simp <;> ring
  have hnorm : ‖s * (1 + z) / (1 - z)‖ = 1 ↔ z.re = 0 := by
    have hns : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [norm_div, norm_mul, hns, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1),
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
    constructor <;> intro h <;> nlinarith
  refine ⟨?_, hnorm⟩
  rw [him, div_eq_zero_iff, or_iff_left hN]
  rcases hs with rfl | rfl <;> simp

/-- The region of the middle of each quarter at `1`. -/
def quarterRegionOne : ZMod 4 → Fin 4 := ![2, 0, 1, 3]

/-- The region of the middle of each quarter at `-1`. -/
def quarterRegionNegOne : ZMod 4 → Fin 4 := ![3, 1, 0, 2]

/-- The middles of the four quarters at the two crossings lie in the four regions. -/
theorem crossingMap_quarter_mem (j : ZMod 4) :
    ((((crossingChartAt 1 one_ne_zero).symm ((1 + I) / 2 * I ^ j.val) :
        (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∈ sphereRegion (quarterRegionOne j)) ∧
      (((crossingChartAt (-1) (by simp)).symm ((1 + I) / 2 * I ^ j.val) :
        (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∈ sphereRegion (quarterRegionNegOne j) := by
  have h : ∀ (v : ℂ) (i : Fin 4) (x : OnePoint ℂ), x = (v : OnePoint ℂ) →
      v ∈ regionSet i → x ∈ sphereRegion i := fun v i x hx hv => ⟨v, hv, hx.symm⟩
  have hmem : ∀ (a b : ℝ) (i : Fin 4), b ≠ 0 → a ^ 2 + b ^ 2 ≠ 1 →
      (0 < (regionPoint i).im ↔ 0 < b) → (‖regionPoint i‖ < 1 ↔ a ^ 2 + b ^ 2 < 1) →
      (⟨a, b⟩ : ℂ) ∈ regionSet i := by
    intro a b i hb hn h1 h2
    have hsq : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_mk]; ring
    refine ⟨hb, fun h => hn (by rw [← hsq, h, one_pow]), h1, h2.trans ?_⟩
    rw [← hsq, sq_lt_one_iff₀ (norm_nonneg _)]
  have key : ∀ (σ : ℂ) (z : ℂ) (a b : ℝ) (i : Fin 4), z ≠ 1 → b ≠ 0 → a ^ 2 + b ^ 2 ≠ 1 →
      σ * (1 + z) = (⟨a, b⟩ : ℂ) * (1 - z) →
      (0 < (regionPoint i).im ↔ 0 < b) → (‖regionPoint i‖ < 1 ↔ a ^ 2 + b ^ 2 < 1) →
      ((σ * (1 + z) / (1 - z) : ℂ) : OnePoint ℂ) ∈ sphereRegion i := by
    intro σ z a b i hz hb hn he h1 h2
    refine h ⟨a, b⟩ i _ (congrArg _ ?_) (hmem a b i hb hn h1 h2)
    rw [div_eq_iff (sub_ne_zero.2 (Ne.symm hz)), he]
  have hz : ∀ k : ℕ, (1 + I) / 2 * I ^ k ≠ 1 := fun k hk => by
    have h' := congrArg normSq hk
    rw [map_mul, map_pow, normSq_I, one_pow, mul_one, map_one] at h'
    norm_num [normSq_apply] at h'
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [crossingChartAt_symm, crossingChartAt_symm]
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
  · refine ⟨key _ _ 1 2 2 (hz _) ?_ ?_ ?_ ?_ ?_, key _ _ (-1) (-2) 3 (hz _) ?_ ?_ ?_ ?_ ?_⟩ <;>
      first | ((simp [regionPoint] <;> norm_num); done) |
        (apply Complex.ext <;> norm_num)
  · refine ⟨key _ _ (1 / 5) (2 / 5) 0 (hz _) ?_ ?_ ?_ ?_ ?_,
      key _ _ (-1 / 5) (-2 / 5) 1 (hz _) ?_ ?_ ?_ ?_ ?_⟩ <;>
      first | ((simp [regionPoint, h1] <;> norm_num); done) |
        (apply Complex.ext <;> norm_num [h1])
  · refine ⟨key _ _ (1 / 5) (-2 / 5) 1 (hz _) ?_ ?_ ?_ ?_ ?_,
      key _ _ (-1 / 5) (2 / 5) 0 (hz _) ?_ ?_ ?_ ?_ ?_⟩ <;>
      first | ((simp [regionPoint, h2] <;> norm_num); done) |
        (apply Complex.ext <;> norm_num [h2, pow_two])
  · refine ⟨key _ _ 1 (-2) 3 (hz _) ?_ ?_ ?_ ?_ ?_, key _ _ (-1) 2 2 (hz _) ?_ ?_ ?_ ?_ ?_⟩ <;>
      first | ((simp [regionPoint, h3, pow_succ] <;> norm_num); done) |
        (apply Complex.ext <;> norm_num [h3, pow_succ])

/-- A further point on the imaginary axis is outside both charts, so they stay crossing charts
when it is added to both circles. -/
theorem isCrossingChart_union_point {s : ℂ} (hs : s = 1 ∨ s = -1) {p : ℂ} (hp : p.re = 0) :
    Manifold3.IsCrossingChart univ (realCircle 0 ∪ {(p : OnePoint ℂ)})
      (unitCircle 0 ∪ {(p : OnePoint ℂ)}) (s : OnePoint ℂ)
      (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
  obtain ⟨h1, h2, h3⟩ := isCrossingChart_crossingMap hs
  refine ⟨h1, h2, fun z hz => ?_⟩
  have hne : ((s * (1 + z) / (1 - z) : ℂ) : OnePoint ℂ) ≠ (p : OnePoint ℂ) := by
    intro h
    have hre := congrArg Complex.re (OnePoint.coe_injective h)
    rw [hp] at hre
    rw [mem_ball_zero_iff] at hz
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 fun h => by rw [← h] at hz; simp at hz
    have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
      have h' := (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
      rw [← normSq_eq_norm_sq, normSq_apply] at h'
      nlinarith
    rw [div_re, ← add_div, div_eq_zero_iff, or_iff_left (by simpa [normSq_eq_zero] using h1)] at hre
    rcases hs with rfl | rfl <;> simp at hre <;> nlinarith
  rw [crossingChartAt_symm, mem_union, mem_union, mem_singleton_iff, or_iff_left hne,
    or_iff_left hne, ← crossingChartAt_symm s (by rcases hs with rfl | rfl <;> simp) z]
  exact h3 z hz

/-- An isolated point added to both circles off them has no crossing chart. -/
theorem not_isCrossingChart_point {x : OnePoint ℂ} (hx : x ∈ offCircles)
    (c : OpenPartialHomeomorph (univ : Set (OnePoint ℂ)) ℂ) :
    ¬ Manifold3.IsCrossingChart univ (realCircle 0 ∪ {x}) (unitCircle 0 ∪ {x}) x c := by
  rintro ⟨h1, h2, h3⟩
  have h0 : (0 : ℂ) ∈ c.target := by rw [h1]; simp
  have hopen : IsOpen offCircles := by
    rw [← iUnion_sphereRegion]; exact isOpen_iUnion isOpen_sphereRegion
  have hcont : ContinuousAt (fun z => ((c.symm z : (univ : Set (OnePoint ℂ))) : OnePoint ℂ)) 0 :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (hopen.mem_nhds (by rw [h2]; exact hx)))
  set t : ℝ := min ε 1 / 2 with ht
  have htpos : 0 < t := by positivity
  have htε : (t : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    have := min_le_left ε 1
    linarith
  have ht1 : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg htpos.le]
    have := min_le_right ε 1
    linarith
  have hA := (h3 t ht1).1.2 (ofReal_im t)
  have hoff : ((c.symm t : (univ : Set (OnePoint ℂ))) : OnePoint ℂ) ∈ offCircles := hsub htε
  rcases hA with hA | hA
  · exact hoff.2 (Or.inl hA)
  · have heq : c.symm t = c.symm 0 := Subtype.ext (hA.trans h2.symm)
    have h' := c.symm.injOn (by rw [c.symm_source, h1]; exact ht1)
      (by rw [c.symm_source]; exact h0) heq
    exact htpos.ne' (by exact_mod_cast h')

end

end GreatCircles

end FloerAnalysis
