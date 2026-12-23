/-
A doubled truncated tetrahedron is the 3-sphere without four balls.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The blocks of fundamental shadow links

The source's blocks are two copies of a truncated tetrahedron, glued by the identity of their faces.
Topologically such a block is the 3-sphere without four open balls, and each boundary sphere is made
of the two truncation triangles of a corner.  Both are proved here for the truncated tetrahedron in
barycentric coordinates from which the library builds the manifold of a fundamental shadow link.

The doubled tetrahedron is put into `ℝ⁴` with one layer above and one below a hyperplane and
projected from the origin to the sphere.  The directions of a corner form a convex cone.

## Main results

* `Checks.ShadowLinkBlocks.toSphere_eq_iff`: the map to the 3-sphere glues the faces, nothing else.
* `Checks.ShadowLinkBlocks.exists_balls`: its image and the boundary spheres.
-/

open Metric Set Topology
open FundamentalShadowLink (Block)

noncomputable section

namespace Checks.ShadowLinkBlocks

section Size

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The mean of the coordinates. -/
def mean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- The least coordinate. -/
def low (x : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty x

/-- A size of vectors, positive and homogeneous. -/
def size (x : ι → ℝ) : ℝ := |mean x| + mean x - low x

/-- The least coordinate is below each. -/
theorem low_le (x : ι → ℝ) (i : ι) : low x ≤ x i := Finset.inf'_le _ (Finset.mem_univ i)

/-- The least coordinate is one of them. -/
theorem exists_low_eq (x : ι → ℝ) : ∃ i, low x = x i := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, h⟩

/-- What lies below the least coordinate. -/
theorem le_low_iff {x : ι → ℝ} {a : ℝ} : a ≤ low x ↔ ∀ i, a ≤ x i :=
  ⟨fun h i => h.trans (low_le x i), fun h => (exists_low_eq x).elim fun i hi => hi ▸ h i⟩

/-- The least coordinate is continuous. -/
theorem continuous_low : Continuous (low : (ι → ℝ) → ℝ) :=
  Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

omit [Nonempty ι] in
/-- The mean is continuous. -/
theorem continuous_mean : Continuous (mean : (ι → ℝ) → ℝ) :=
  (continuous_finsetSum _ fun i _ => continuous_apply i).div_const _

/-- The size is continuous. -/
theorem continuous_size : Continuous (size : (ι → ℝ) → ℝ) :=
  (continuous_mean.abs.add continuous_mean).sub continuous_low

/-- The least coordinate is positively homogeneous. -/
theorem low_smul (x : ι → ℝ) {c : ℝ} (hc : 0 < c) : low (c • x) = c * low x := by
  obtain ⟨i, hi⟩ := exists_low_eq x
  obtain ⟨j, hj⟩ := exists_low_eq (c • x)
  exact le_antisymm ((low_le _ i).trans_eq (by rw [hi]; rfl))
    (hj ▸ mul_le_mul_of_nonneg_left (low_le x j) hc.le)

omit [Nonempty ι] in
/-- The mean is homogeneous. -/
theorem mean_smul (x : ι → ℝ) (c : ℝ) : mean (c • x) = c * mean x := by
  simp [mean, ← Finset.mul_sum, mul_div_assoc]

/-- The size is positively homogeneous. -/
theorem size_smul (x : ι → ℝ) {c : ℝ} (hc : 0 < c) : size (c • x) = c * size x := by
  simp only [size, low_smul x hc, mean_smul, abs_mul, abs_of_pos hc]
  ring

/-- The deviations from the mean add up to zero. -/
theorem sum_sub_mean (x : ι → ℝ) : ∑ i, (x i - mean x) = 0 := by
  simp [mean, Finset.sum_sub_distrib, mul_div_cancel₀]

/-- The least coordinate is below the mean. -/
theorem low_le_mean (x : ι → ℝ) : low x ≤ mean x := by
  by_contra h
  have := Finset.sum_pos (fun i _ => sub_pos.2 ((not_le.1 h).trans_le (low_le x i)))
    Finset.univ_nonempty
  rw [sum_sub_mean] at this
  exact lt_irrefl _ this

/-- The size of a vector that is not zero is positive. -/
theorem size_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < size x := by
  by_contra h
  rw [not_lt, size] at h
  have habs := abs_nonneg (mean x)
  have hm := low_le_mean x
  have h0 : mean x = 0 := abs_eq_zero.1 (by linarith)
  have hs := sum_sub_mean x
  simp only [h0, sub_zero, abs_zero, zero_add, zero_sub, neg_nonpos] at h hs
  exact hx (funext fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    h.trans (low_le x i)).1 hs i (Finset.mem_univ i))

/-- No coordinate lies below the mean by more than the size. -/
theorem neg_size_le (x : ι → ℝ) (i : ι) : -size x ≤ x i - mean x := by
  have := low_le x i
  have := abs_nonneg (mean x)
  rw [size]
  linarith

/-- The size is subadditive. -/
theorem size_add_le (x y : ι → ℝ) : size (x + y) ≤ size x + size y := by
  have hm : mean (x + y) = mean x + mean y := by
    simp [mean, Finset.sum_add_distrib, add_div]
  have hl : low x + low y ≤ low (x + y) :=
    le_low_iff.2 fun i => add_le_add (low_le x i) (low_le y i)
  have := abs_add_le (mean x) (mean y)
  rw [size, size, size, hm]
  linarith

end Size

/-- The point of the unit sphere in the direction of a vector that is not zero. -/
def direction (x : EuclideanSpace ℝ (Fin 4)) (hx : x ≠ 0) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖x‖⁻¹ • x, by simp [norm_smul, norm_ne_zero_iff.2 hx]⟩

/-- Vectors with the same direction are positive multiples of each other. -/
theorem exists_eq_smul_of_direction_eq {x y : EuclideanSpace ℝ (Fin 4)} {hx : x ≠ 0} {hy : y ≠ 0}
    (h : direction x hx = direction y hy) : ∃ c : ℝ, 0 < c ∧ x = c • y := by
  refine ⟨‖x‖ * ‖y‖⁻¹, by positivity, ?_⟩
  have h' : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := congrArg Subtype.val h
  rw [mul_smul, ← h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

/-- A unit vector is the direction of its positive multiples. -/
theorem direction_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {y : EuclideanSpace ℝ (Fin 4)}
    {c : ℝ} (hc : 0 < c) (h : y = c • x.1) (hy : y ≠ 0) : direction y hy = x := by
  refine Subtype.ext ?_
  show ‖y‖⁻¹ • y = x.1
  rw [h, norm_smul, norm_eq_of_mem_sphere x, mul_one, smul_smul, Real.norm_of_nonneg hc.le,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- The direction depends continuously on the vector. -/
theorem continuous_direction {X : Type*} [TopologicalSpace X] {f : X → EuclideanSpace ℝ (Fin 4)}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) (h x) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf).subtype_mk _

/-- The height of a point of one of the two layers, zero on the faces. -/
def height (x : Block × Bool) : ℝ := if x.2 then low x.1.1 else -low x.1.1

/-- The doubled tetrahedron in four-space, one layer above and one below the hyperplane of the
vectors with the sum zero. -/
def double (x : Block × Bool) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => x.1.1 i - 1 / 4 + height x

/-- The least barycentric coordinate is not negative. -/
theorem low_nonneg (p : Block) : 0 ≤ low p.1 := le_low_iff.2 fun i => (p.2.1 i).1

/-- The height is the least barycentric coordinate, up to the sign of the layer. -/
theorem abs_height (x : Block × Bool) : |height x| = low x.1.1 := by
  rw [height]
  split_ifs
  exacts [abs_of_nonneg (low_nonneg _), by rw [abs_neg, abs_of_nonneg (low_nonneg _)]]

/-- The height is the mean of the coordinates in four-space. -/
theorem mean_double (x : Block × Bool) : mean (double x) = height x := by
  simp [mean, double, Finset.sum_add_distrib, Finset.sum_sub_distrib, x.1.2.2]

/-- The doubled tetrahedron lies in a level set of the size. -/
theorem size_double (x : Block × Bool) : size (double x) = 1 / 4 := by
  have h : low (double x) = low x.1.1 + (-1 / 4 + height x) := by
    refine le_antisymm ?_ (le_low_iff.2 fun i => ?_)
    · obtain ⟨i, hi⟩ := exists_low_eq x.1.1
      refine (low_le _ i).trans_eq ?_
      rw [hi]
      simp only [double]
      ring
    · have := low_le x.1.1 i
      simp only [double]
      linarith
  rw [size, mean_double, h, abs_height]
  ring

/-- The doubled tetrahedron avoids the origin. -/
theorem double_ne_zero (x : Block × Bool) : double x ≠ 0 := fun h => by
  have := size_double x
  rw [h] at this
  simp [size, mean, low] at this

/-- The doubled tetrahedron in the 3-sphere. -/
def toSphere (x : Block × Bool) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  direction (double x) (double_ne_zero x)

/-- Only the two layers of a face are identified. -/
theorem toSphere_eq_iff {x y : Block × Bool} :
    toSphere x = toSphere y ↔ x.1 = y.1 ∧ (x.2 = y.2 ∨ ∃ i, x.1.1 i = 0) := by
  constructor
  · intro h
    obtain ⟨c, hc, hxy⟩ := exists_eq_smul_of_direction_eq h
    have h1 : size (double x) = c * size (double y) := by
      rw [← size_smul _ hc, hxy]
      rfl
    rw [size_double, size_double] at h1
    obtain rfl : c = 1 := by linarith
    rw [one_smul] at hxy
    have h2 : height x = height y := by rw [← mean_double, hxy, mean_double]
    have h3 : x.1 = y.1 := Subtype.ext (funext fun i => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) hxy
      simp only [double, h2] at this
      linarith)
    refine ⟨h3, or_iff_not_imp_left.2 fun hne => ?_⟩
    obtain ⟨i, hi⟩ := exists_low_eq x.1.1
    refine ⟨i, hi ▸ ?_⟩
    rw [height, height, ← h3] at h2
    rcases hx : x.2 with _ | _ <;> rcases hy : y.2 with _ | _ <;>
      simp only [hx, hy, not_true_eq_false] at hne h2 <;> norm_num at h2 <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : height x = height y := by
      rw [height, height, ← h1]
      rcases h2 with h2 | ⟨i, hi⟩
      · rw [h2]
      · have : low x.1.1 = 0 := le_antisymm ((low_le _ i).trans_eq hi) (low_nonneg _)
        simp [this]
    have h4 : double x = double y := by simp only [double, h1, h3]
    simp only [toSphere, h4]

/-- The map to the 3-sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere := by
  have h1 : Continuous fun x : Block × Bool => x.1.1 := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous height := by
    have := continuous_low.comp h1
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h : ∀ᶠ y in 𝓝 x, y.2 = x.2 :=
      ((isOpen_discrete {x.2}).preimage continuous_snd).mem_nhds rfl
    refine ContinuousAt.congr (f := fun y => if x.2 then low y.1.1 else -low y.1.1) ?_
      (h.mono fun y hy => by simp only [height, hy])
    split_ifs
    exacts [this.continuousAt, this.neg.continuousAt]
  exact continuous_direction ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i =>
    (((continuous_apply i).comp h1).sub continuous_const).add h2) double_ne_zero

/-- The excess of a coordinate over the mean, compared with the size, is that of the barycentric
coordinate over one quarter. -/
theorem excess_toSphere (x : Block × Bool) : ∃ c : ℝ, 0 < c ∧ size (toSphere x).1 = c * (1 / 4) ∧
    ∀ i, (toSphere x).1 i - mean (toSphere x).1 = c * (x.1.1 i - 1 / 4) := by
  have hc : 0 < ‖double x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (double_ne_zero x))
  have h1 : ((toSphere x).1 : Fin 4 → ℝ) = ‖double x‖⁻¹ • (double x : Fin 4 → ℝ) := rfl
  refine ⟨_, hc, by rw [h1, size_smul _ hc, size_double], fun i => ?_⟩
  rw [h1, mean_smul, mean_double, Pi.smul_apply, smul_eq_mul]
  simp only [double]
  ring

/-- The block is the 3-sphere without the four corners. -/
theorem mem_range_toSphere_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ range toSphere ↔ ∀ i, x.1 i - mean x.1 ≤ 5 / 3 * size x.1 := by
  constructor
  · rintro ⟨y, rfl⟩ i
    obtain ⟨c, hc, h1, h2⟩ := excess_toSphere y
    rw [h1, h2]
    nlinarith [(y.1.2.1 i).2]
  · intro h
    have hx : (x.1 : Fin 4 → ℝ) ≠ 0 := fun h0 => by
      have : x.1 = 0 := by ext i; exact congrFun h0 i
      simpa [this] using norm_eq_of_mem_sphere x
    have hs : 0 < size x.1 := size_pos hx
    set s := size x.1 with hs'
    set μ := mean x.1 with hμ
    have hl : low x.1 = |μ| + μ - s := by rw [hs', size]; ring
    have hc : 0 < (4 * s)⁻¹ := by positivity
    let p : Fin 4 → ℝ := fun i => (4 * s)⁻¹ * (x.1 i - μ) + 1 / 4
    have hlp : low p = (4 * s)⁻¹ * |μ| := by
      have e : (4 * s)⁻¹ * |μ| = (4 * s)⁻¹ * (low x.1 - μ) + 1 / 4 := by
        rw [hl]
        field_simp
        ring
      rw [e]
      refine le_antisymm ?_ (le_low_iff.2 fun i => ?_)
      · obtain ⟨i, hi⟩ := exists_low_eq x.1
        exact (low_le _ i).trans_eq (by rw [hi])
      · have := mul_le_mul_of_nonneg_left (sub_le_sub_right (low_le x.1 i) μ) hc.le
        simp only [p]
        linarith
    have hp : (∀ i, 0 ≤ p i ∧ p i ≤ 2 / 3) ∧ ∑ i, p i = 1 := by
      refine ⟨fun i => ⟨(hlp ▸ by positivity : 0 ≤ low p).trans (low_le p i), ?_⟩, ?_⟩
      · have := mul_le_mul_of_nonneg_left (h i) hc.le
        have e : (4 * s)⁻¹ * (5 / 3 * s) = 5 / 12 := by field_simp; norm_num
        simp only [p]
        rw [e] at this
        linarith
      · simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hμ, sum_sub_mean]
        simp
    have hh : height (⟨p, hp⟩, decide (0 ≤ μ)) = (4 * s)⁻¹ * μ := by
      rw [height, hlp]
      by_cases h0 : 0 ≤ μ
      · simp [h0, abs_of_nonneg h0]
      · simp [h0, abs_of_neg (not_le.1 h0)]
    refine ⟨(⟨p, hp⟩, decide (0 ≤ μ)), direction_eq hc ?_ _⟩
    ext i
    simp only [double, hh, p, PiLp.smul_apply, smul_eq_mul]
    ring

/-- An affine hyperplane that the directions of the corner `i` meet. -/
def tangent (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (i.insertNth (3 / 4 + mean y) fun k => y k - 1 / 4)

/-- The coordinate of the corner. -/
theorem tangent_same (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) :
    tangent i y i = 3 / 4 + mean y := by simp [tangent]

/-- The other coordinates. -/
theorem tangent_succAbove (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    tangent i y (i.succAbove k) = y k - 1 / 4 := by simp [tangent]

/-- The mean is kept. -/
theorem mean_tangent (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) :
    mean (tangent i y) = mean y := by
  have h : mean y = (∑ k, y k) / 3 := by simp [mean]
  rw [mean, Fin.sum_univ_succAbove _ i, tangent_same]
  simp only [tangent_succAbove, Finset.sum_sub_distrib, h]
  simp
  ring

/-- The size grows by one quarter. -/
theorem size_tangent (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) :
    size (tangent i y) = 1 / 4 + size y := by
  have h : low (tangent i y) = low y - 1 / 4 := by
    refine le_antisymm ?_ (le_low_iff.2 fun j => ?_)
    · obtain ⟨k, hk⟩ := exists_low_eq y
      exact (low_le _ (i.succAbove k)).trans_eq (by rw [tangent_succAbove, hk])
    · rcases eq_or_ne j i with rfl | hj
      · have := low_le_mean y
        rw [tangent_same]
        linarith
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [tangent_succAbove]
        exact sub_le_sub_right (low_le y k) _
  rw [size, mean_tangent, h, size]
  ring

/-- The hyperplane avoids the origin. -/
theorem tangent_ne_zero (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) : tangent i y ≠ 0 := fun h => by
  have h1 := tangent_same i y
  rw [← mean_tangent i, h] at h1
  norm_num [mean] at h1

/-- The points of the 3-sphere near the corner `i`. -/
def corner (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  direction (tangent i y) (tangent_ne_zero i y)

/-- The chart at a corner is continuous. -/
theorem continuous_corner (i : Fin 4) : Continuous (corner i) := by
  have h : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (y : Fin 3 → ℝ) :=
    PiLp.continuous_ofLp 2 _
  refine continuous_direction ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
  rcases eq_or_ne j i with rfl | hj
  · simp only [Fin.insertNth_apply_same]
    exact continuous_const.add (continuous_mean.comp h)
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [Fin.insertNth_apply_succAbove]
    exact ((continuous_apply k).comp h).sub continuous_const

/-- The chart at a corner is injective. -/
theorem injective_corner (i : Fin 4) : Function.Injective (corner i) := fun y z h => by
  obtain ⟨c, hc, hyz⟩ := exists_eq_smul_of_direction_eq h
  have h1 : mean y = c * mean z := by
    rw [← mean_tangent i y, hyz, ← mean_tangent i z, ← mean_smul]
    rfl
  have h2 : tangent i y i = c * tangent i z i := congrArg (fun w => w i) hyz
  rw [tangent_same, tangent_same, h1] at h2
  obtain rfl : c = 1 := by linarith
  ext k
  have h3 : tangent i y (i.succAbove k) = tangent i z (i.succAbove k) := by rw [hyz, one_smul]
  rw [tangent_succAbove, tangent_succAbove] at h3
  linarith

/-- The size and the excess of the coordinate of the corner, in the chart. -/
theorem excess_corner (i : Fin 4) (y : EuclideanSpace ℝ (Fin 3)) : ∃ c : ℝ, 0 < c ∧
    size (corner i y).1 = c * (1 / 4 + size y) ∧
      (corner i y).1 i - mean (corner i y).1 = c * (3 / 4) := by
  have hc : 0 < ‖tangent i y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero i y))
  have h1 : ((corner i y).1 : Fin 4 → ℝ) = ‖tangent i y‖⁻¹ • (tangent i y : Fin 4 → ℝ) := rfl
  refine ⟨_, hc, by rw [h1, size_smul _ hc, size_tangent], ?_⟩
  rw [h1, mean_smul, mean_tangent, Pi.smul_apply, smul_eq_mul, tangent_same]
  ring

/-- The chart covers the directions whose coordinate exceeds the mean. -/
theorem exists_corner_eq {i : Fin 4} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : 0 < x.1 i - mean x.1) : ∃ y, corner i y = x := by
  set e := x.1 i - mean x.1 with he
  have hc : 0 < 3 / (4 * e) := by positivity
  set t := 3 / (4 * e) with ht
  have hte : t * e = 3 / 4 := by rw [ht]; field_simp
  have h4 : ∑ k, x.1 (i.succAbove k) = 4 * mean x.1 - x.1 i := by
    have : mean x.1 = (∑ j, x.1 j) / 4 := by simp [mean]
    rw [this, Fin.sum_univ_succAbove _ i]
    ring
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun k => t * x.1 (i.succAbove k) + 1 / 4
  have hy : mean y = t * (4 * mean x.1 - x.1 i) / 3 + 1 / 4 := by
    simp only [mean, y, Finset.sum_add_distrib, ← Finset.mul_sum, h4]
    simp
    ring
  refine ⟨y, direction_eq hc ?_ _⟩
  ext j
  rw [PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_ne j i with rfl | hj
  · rw [tangent_same, hy]
    rw [he] at hte
    linarith
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [tangent_succAbove]
    simp [y]

/-- The vectors of a size at most one fifth form a ball. -/
theorem exists_homeomorph_ball : ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
    h '' {y : EuclideanSpace ℝ (Fin 3) | size y < 1 / 5} = ball 0 1 ∧
      h '' {y : EuclideanSpace ℝ (Fin 3) | size y ≤ 1 / 5} = closedBall 0 1 := by
  have hof : Continuous fun y : EuclideanSpace ℝ (Fin 3) => size y :=
    continuous_size.comp (PiLp.continuous_ofLp 2 _)
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin 3) | size y ≤ 1 / 5} :=
    isClosed_le hof continuous_const
  have hint : interior {y : EuclideanSpace ℝ (Fin 3) | size y ≤ 1 / 5} =
      {y : EuclideanSpace ℝ (Fin 3) | size y < 1 / 5} := by
    refine subset_antisymm (fun y hy => ?_)
      (interior_maximal (fun y (hy : size y < 1 / 5) => show size y ≤ 1 / 5 from hy.le)
        (isOpen_lt hof continuous_const))
    have ht : ∀ᶠ t : ℝ in 𝓝 1, size (t • y) ≤ 1 / 5 := by
      have hc : Continuous fun t : ℝ => t • y := continuous_id.smul continuous_const
      exact (hc.tendsto' 1 y (one_smul _ _)).eventually (mem_interior_iff_mem_nhds.1 hy)
    obtain ⟨t, ht, ht1⟩ := ((ht.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    rw [WithLp.ofLp_smul, size_smul _ (zero_lt_one.trans ht1)] at ht
    show size y < 1 / 5
    by_contra h
    have : 1 * size y < t * size y := mul_lt_mul_of_pos_right ht1 (by linarith)
    linarith
  have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | size y ≤ 1 / 5} := by
    refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb hab => ?_
    show size (a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ)) ≤ 1 / 5
    refine (size_add_le _ _).trans ?_
    rw [size_smul _ ha, size_smul _ hb]
    calc a * size x + b * size y ≤ a * (1 / 5) + b * (1 / 5) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha.le) (mul_le_mul_of_nonneg_left hy hb.le)
      _ = 1 / 5 := by rw [← add_mul, hab, one_mul]
  have hbdd : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 3) | size y ≤ 1 / 5} := by
    refine ((isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
      (PiLp.continuous_toLp 2 _)).isBounded.subset
        fun y (hy : size y ≤ 1 / 5) => ⟨y, fun k _ => ?_, rfl⟩
    have h1 := neg_size_le y
    have h2 : |mean y| ≤ size y := by
      have := low_le_mean y
      rw [size]
      linarith
    have h3 := sum_sub_mean y
    have h4 := abs_le.1 h2
    have h5 := h1 0
    have h6 := h1 1
    have h7 := h1 2
    rw [Fin.sum_univ_three] at h3
    fin_cases k <;> constructor <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    (by rw [hint]; exact ⟨0, by simp [size, mean, low]⟩) hbdd
  rw [hint] at h1
  rw [hcl.closure_eq] at h2
  exact ⟨h, h1, h2⟩

/-- Unit vectors have a positive size. -/
theorem size_sphere_pos (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : 0 < size x.1 :=
  size_pos fun h0 => by
    have : x.1 = 0 := by ext i; exact congrFun h0 i
    simpa [this] using norm_eq_of_mem_sphere x

/-- Different corners are disjoint. -/
theorem eq_of_corner {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {i j : Fin 4}
    (hi : 5 / 3 * size x.1 ≤ x.1 i - mean x.1) (hj : 5 / 3 * size x.1 ≤ x.1 j - mean x.1) :
    i = j := by
  by_contra h
  have h1 := size_sphere_pos x
  have h2 := Finset.add_le_sum (f := fun k => x.1 k - mean x.1 + size x.1) (s := Finset.univ)
    (fun k _ => by linarith [neg_size_le x.1 k]) (Finset.mem_univ i) (Finset.mem_univ j) h
  rw [Finset.sum_add_distrib, sum_sub_mean] at h2
  simp at h2
  linarith

/-- **The source's block**: two copies of the truncated tetrahedron, glued along their faces, are
the 3-sphere without the interiors of four disjoint balls, and each boundary sphere consists of the
two truncation triangles of a corner. -/
theorem exists_balls : ∃ β : Fin 4 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    (∀ i, IsEmbedding (β i)) ∧ (Pairwise fun i j => Disjoint (range (β i)) (range (β j))) ∧
    range toSphere = (⋃ i, β i '' {z | ‖z.1‖ < 1})ᶜ ∧
    ∀ i, toSphere '' {x | x.1.1 i = 2 / 3} = β i '' {z | ‖z.1‖ = 1} := by
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_ball
  have h1' : ∀ y, ‖h y‖ < 1 ↔ size y < 1 / 5 := fun y => by
    rw [← mem_ball_zero_iff, ← h1, h.injective.mem_set_image]
    rfl
  have h2' : ∀ y, ‖h y‖ ≤ 1 ↔ size y ≤ 1 / 5 := fun y => by
    rw [← mem_closedBall_zero_iff, ← h2, h.injective.mem_set_image]
    rfl
  have hlt : ∀ i y, 5 / 3 * size (corner i y).1 < (corner i y).1 i - mean (corner i y).1 ↔
      ‖h y‖ < 1 := fun i y => by
    obtain ⟨c, hc, e1, e2⟩ := excess_corner i y
    rw [e1, e2, h1']
    constructor <;> intro h <;> nlinarith
  have hle : ∀ i y, 5 / 3 * size (corner i y).1 ≤ (corner i y).1 i - mean (corner i y).1 ↔
      ‖h y‖ ≤ 1 := fun i y => by
    obtain ⟨c, hc, e1, e2⟩ := excess_corner i y
    rw [e1, e2, h2']
    constructor <;> intro h <;> nlinarith
  have hex : ∀ (i : Fin 4) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      5 / 3 * size x.1 ≤ x.1 i - mean x.1 →
        ∃ z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, corner i (h.symm z) = x := by
    intro i x hx
    have := size_sphere_pos x
    obtain ⟨y, rfl⟩ := exists_corner_eq (show 0 < x.1 i - mean x.1 by linarith)
    exact ⟨⟨h y, mem_closedBall_zero_iff.2 ((hle i y).1 hx)⟩, by rw [h.symm_apply_apply]⟩
  have hball : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖h (h.symm z)‖ = ‖z.1‖ :=
    fun z => by rw [h.apply_symm_apply]
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  refine ⟨fun i z => corner i (h.symm z), fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_⟩
  · exact (((continuous_corner i).comp (h.symm.continuous.comp
      continuous_subtype_val)).isClosedEmbedding ((injective_corner i).comp
        (h.symm.injective.comp Subtype.val_injective))).isEmbedding
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    refine hij (eq_of_corner ((hle i _).2 ((hball z).trans_le (mem_closedBall_zero_iff.1 z.2))) ?_)
    rw [show corner i (h.symm z) = corner j (h.symm w) from hw.symm]
    exact (hle j _).2 ((hball w).trans_le (mem_closedBall_zero_iff.1 w.2))
  · ext x
    rw [mem_range_toSphere_iff, mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun i => ⟨?_, fun hx => ?_⟩
    · rintro hx ⟨z, hz, rfl⟩
      exact hx.not_gt ((hlt i _).2 ((hball z).trans_lt hz))
    · by_contra hx'
      obtain ⟨z, rfl⟩ := hex i x (not_le.1 hx').le
      exact hx ⟨z, (hball z).symm.trans_lt ((hlt i _).1 (not_le.1 hx')), rfl⟩
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, hc, e1, e2⟩ := excess_toSphere w
      have e3 : 5 / 3 * size (toSphere w).1 = (toSphere w).1 i - mean (toSphere w).1 := by
        rw [e1, e2, show w.1.1 i = 2 / 3 from hw]
        ring
      obtain ⟨z, hz⟩ := hex i _ e3.le
      refine ⟨z, le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 fun hlt' => ?_), hz⟩
      rw [← hz] at e3
      exact e3.not_lt ((hlt i _).2 ((hball z).trans_lt hlt'))
    · rintro ⟨z, hz, rfl⟩
      have e1 := (hle i (h.symm z)).2 ((hball z).trans_le hz.le)
      have e2 := fun e => ((hball z).trans hz).not_lt ((hlt i (h.symm z)).1 e)
      obtain ⟨w, hw⟩ := mem_range_toSphere_iff.2 fun j => by
        rcases eq_or_ne j i with rfl | hj
        · exact not_lt.1 e2
        · exact (not_le.1 fun e => hj (eq_of_corner e e1)).le
      obtain ⟨c, hc, e3, e4⟩ := excess_toSphere w
      refine ⟨w, ?_, hw⟩
      have e5 := le_antisymm e1 (not_lt.1 e2)
      rw [← hw, e3, e4] at e5
      show w.1.1 i = 2 / 3
      have : c * (w.1.1 i - 2 / 3) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hc.ne']

end Checks.ShadowLinkBlocks
