/-
Rays in the prisms of a tube.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.TubeSet
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Rays in the prisms of a tube

A point of the plane of the reference triangle has three weights, which are homogeneous of degree
one.  With the upper shares taken at a fraction `T` of the total weight the offset is homogeneous,
so the points over one height form rays.  The fraction is the height on the outer half of the tube
and, near the core, stays at the ends of the edge on its outer quarters.  The parameters of such a
thickened polygon are unique, and its torus half way out is the side of a tube.

## Main definitions

* `LowDimensionalTopology.Tower.Tube.planeGauge`, `LowDimensionalTopology.Tower.Tube.rayOffset`.
* `LowDimensionalTopology.Tower.Tube.heightBlend`, `LowDimensionalTopology.Tower.Tube.shiftPoint`.

## Main results

* `LowDimensionalTopology.Tower.Tube.eventually_shiftPoint_inj`: thin thickened polygons are embedded.
-/

open Set Filter Reidemeister
open scoped Topology

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

/-- The total weight of a point of the plane. -/
def planeGauge (y : ℝ × ℝ) : ℝ :=
  planeWeights y 0 + planeWeights y 1 + planeWeights y 2

/-- The weights are nonnegative. -/
theorem planeWeights_nonneg (y : ℝ × ℝ) (a : Fin 3) : 0 ≤ planeWeights y a := by
  have h1 := le_max_left (-y.1 / 2) (max (-y.2 / 2) (y.2 / 2))
  have h2 := (le_max_left (-y.2 / 2) (y.2 / 2)).trans
    (le_max_right (-y.1 / 2) (max (-y.2 / 2) (y.2 / 2)))
  have h3 := (le_max_right (-y.2 / 2) (y.2 / 2)).trans
    (le_max_right (-y.1 / 2) (max (-y.2 / 2) (y.2 / 2)))
  fin_cases a <;> simp [planeWeights] <;> linarith

/-- The total weight is nonnegative. -/
theorem planeGauge_nonneg (y : ℝ × ℝ) : 0 ≤ planeGauge y := by
  have := planeWeights_nonneg y 0
  have := planeWeights_nonneg y 1
  have := planeWeights_nonneg y 2
  rw [planeGauge]
  linarith

/-- The point is read off its weights. -/
theorem planeWeights_eq_point (y : ℝ × ℝ) :
    (planeWeights y 0 - planeWeights y 1 - planeWeights y 2,
      planeWeights y 1 - planeWeights y 2) = y :=
  Prod.ext (by simp [planeWeights]; ring) (by simp [planeWeights]; ring)

/-- The weights are positively homogeneous. -/
theorem planeWeights_smul {c : ℝ} (hc : 0 ≤ c) (y : ℝ × ℝ) :
    planeWeights (c • y) = c • planeWeights y := by
  have h : max (-(c * y.1) / 2) (max (-(c * y.2) / 2) (c * y.2 / 2)) =
      c * max (-y.1 / 2) (max (-y.2 / 2) (y.2 / 2)) := by
    rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
    congr 1
    · ring
    · congr 1 <;> ring
  funext a
  fin_cases a <;> simp [planeWeights, h] <;> ring

/-- The total weight is positively homogeneous. -/
theorem planeGauge_smul {c : ℝ} (hc : 0 ≤ c) (y : ℝ × ℝ) :
    planeGauge (c • y) = c * planeGauge y := by
  simp [planeGauge, planeWeights_smul hc]
  ring

/-- Only the origin has no weight. -/
theorem planeGauge_pos {y : ℝ × ℝ} (hy : y ≠ 0) : 0 < planeGauge y := by
  refine lt_of_le_of_ne (planeGauge_nonneg y) fun h => hy ?_
  have := planeWeights_nonneg y 0
  have := planeWeights_nonneg y 1
  have := planeWeights_nonneg y 2
  rw [← planeWeights_eq_point y]
  rw [planeGauge] at h
  exact Prod.ext (by show _ = (0 : ℝ); linarith) (by show _ = (0 : ℝ); linarith)

/-- The weights vary slowly. -/
theorem abs_planeWeights_sub_le (y y' : ℝ × ℝ) (a : Fin 3) :
    |planeWeights y a - planeWeights y' a| ≤ 2 * ‖y - y'‖ := by
  have hx : |y.1 - y'.1| ≤ ‖y - y'‖ := norm_fst_le (y - y')
  have hy : |y.2 - y'.2| ≤ ‖y - y'‖ := norm_snd_le (y - y')
  have ht : |max (-y.1 / 2) (max (-y.2 / 2) (y.2 / 2)) -
      max (-y'.1 / 2) (max (-y'.2 / 2) (y'.2 / 2))| ≤ ‖y - y'‖ / 2 := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ((abs_max_sub_max_le_max _ _ _ _).trans
      (max_le ?_ ?_)))
    all_goals rw [abs_le] at *; constructor <;> linarith
  rw [abs_le] at *
  fin_cases a <;> simp [planeWeights] <;> constructor <;> linarith

/-- The total weight varies slowly. -/
theorem abs_planeGauge_sub_le (y y' : ℝ × ℝ) : |planeGauge y - planeGauge y'| ≤ 6 * ‖y - y'‖ := by
  have h0 := abs_le.1 (abs_planeWeights_sub_le y y' 0)
  have h1 := abs_le.1 (abs_planeWeights_sub_le y y' 1)
  have h2 := abs_le.1 (abs_planeWeights_sub_le y y' 2)
  rw [planeGauge, planeGauge, abs_le]
  constructor <;> linarith

/-- The total weight is continuous. -/
theorem continuous_planeGauge : Continuous planeGauge := by
  unfold planeGauge planeWeights
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The offset of a point of the plane when the upper shares are taken at the fraction `T` of its
weight. -/
def rayOffset (o o' : Fin 3 → E) (T : ℝ) (y : ℝ × ℝ) : E :=
  ∑ a, ((planeWeights y a - upperShare (T * planeGauge y, planeWeights y) a) • o a +
    upperShare (T * planeGauge y, planeWeights y) a • o' a)

/-- The upper shares are positively homogeneous. -/
theorem upperShare_smul {c : ℝ} (hc : 0 ≤ c) (h : ℝ) (w : Fin 3 → ℝ) (a : Fin 3) :
    upperShare (c * h, c • w) a = c * upperShare (h, w) a := by
  simp only [upperShare, mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc, mul_zero,
    Pi.smul_apply, smul_eq_mul]
  congr 2
  fin_cases a <;> simp [shareRest] <;> ring

/-- The offset is positively homogeneous. -/
theorem rayOffset_smul (o o' : Fin 3 → E) (T : ℝ) {c : ℝ} (hc : 0 ≤ c) (y : ℝ × ℝ) :
    rayOffset o o' T (c • y) = c • rayOffset o o' T y := by
  simp only [rayOffset, planeWeights_smul hc, planeGauge_smul hc, Pi.smul_apply, smul_eq_mul,
    show T * (c * planeGauge y) = c * (T * planeGauge y) by ring, upperShare_smul hc,
    Finset.smul_sum, smul_add, smul_smul, mul_sub]

/-- With all of the weight below. -/
theorem rayOffset_zero (o o' : Fin 3 → E) (y : ℝ × ℝ) :
    rayOffset o o' 0 y = ∑ a, planeWeights y a • o a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 := planeWeights_nonneg y 0
  have h1 := planeWeights_nonneg y 1
  have h2 := planeWeights_nonneg y 2
  have : upperShare (0 * planeGauge y, planeWeights y) a = 0 := by
    rw [upperShare, zero_mul]
    refine le_antisymm ((min_le_right _ _).trans (le_of_eq (max_eq_left ?_)))
      (le_min (planeWeights_nonneg y a) (le_max_left _ _))
    fin_cases a <;> simp [shareRest] <;> linarith
  rw [this, sub_zero, zero_smul, add_zero]

/-- With all of the weight above. -/
theorem rayOffset_one (o o' : Fin 3 → E) (y : ℝ × ℝ) :
    rayOffset o o' 1 y = ∑ a, planeWeights y a • o' a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 := planeWeights_nonneg y 0
  have h1 := planeWeights_nonneg y 1
  have h2 := planeWeights_nonneg y 2
  have : upperShare (1 * planeGauge y, planeWeights y) a = planeWeights y a := by
    rw [upperShare, one_mul]
    refine min_eq_left (le_max_of_le_right ?_)
    fin_cases a <;> simp [shareRest, planeGauge] <;> linarith
  rw [this, sub_self, zero_smul, zero_add]

/-- The offset depends continuously on its arguments. -/
theorem continuous_rayOffset (o o' : Fin 3 → E) :
    Continuous fun p : ℝ × (ℝ × ℝ) => rayOffset o o' p.1 p.2 := by
  have hw : Continuous fun p : ℝ × (ℝ × ℝ) => planeWeights p.2 := by
    unfold planeWeights
    fun_prop
  have hh : Continuous fun p : ℝ × (ℝ × ℝ) => (p.1 * planeGauge p.2, planeWeights p.2) :=
    (continuous_fst.mul (continuous_planeGauge.comp continuous_snd)).prodMk hw
  have hup : ∀ a, Continuous fun q : ℝ × (Fin 3 → ℝ) => upperShare q a := fun a => by
    fin_cases a <;> simp [upperShare, shareRest] <;> fun_prop
  exact continuous_finsetSum _ fun a _ =>
    ((((continuous_apply a).comp hw).sub ((hup a).comp hh)).smul continuous_const).add
      (((hup a).comp hh).smul continuous_const)

/-- In the tube the upper shares take the fraction `T` of the weight. -/
theorem sum_upperShare_ray {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ} (hy : planeGauge y ≤ 1) :
    upperShare (T * planeGauge y, planeWeights y) 0 +
      upperShare (T * planeGauge y, planeWeights y) 1 +
      upperShare (T * planeGauge y, planeWeights y) 2 = T * planeGauge y := by
  have hp : (T * planeGauge y, planeWeights y) ∈ PrismParam :=
    ⟨⟨mul_nonneg hT.1 (planeGauge_nonneg y),
      (mul_le_of_le_one_left (planeGauge_nonneg y) hT.2).trans hy⟩, planeWeights_mem hy⟩
  rw [sum_upperShare hp]
  exact min_eq_right (mul_le_of_le_one_left (planeGauge_nonneg y) hT.2)

/-- A functional at an offset is at most its bounds on the corners times the weights below and
above. -/
theorem abs_map_rayOffset_le (ν : E →ₗ[ℝ] ℝ) {o o' : Fin 3 → E} {K K' : ℝ}
    (ho : ∀ a, |ν (o a)| ≤ K) (ho' : ∀ a, |ν (o' a)| ≤ K') {T : ℝ} (hT : T ∈ Icc (0 : ℝ) 1)
    {y : ℝ × ℝ} (hy : planeGauge y ≤ 1) :
    |ν (rayOffset o o' T y)| ≤ (1 - T) * planeGauge y * K + T * planeGauge y * K' := by
  set u := upperShare (T * planeGauge y, planeWeights y) with hu
  have hs := sum_upperShare_ray hT hy
  rw [← hu] at hs
  have hu01 : ∀ a, 0 ≤ u a ∧ u a ≤ planeWeights y a := fun a =>
    ⟨le_min (planeWeights_nonneg y a) (le_max_left _ _), min_le_left _ _⟩
  have hb : ∀ a, |(planeWeights y a - u a) * ν (o a) + u a * ν (o' a)| ≤
      (planeWeights y a - u a) * K + u a * K' := fun a => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 (hu01 a).2), abs_of_nonneg (hu01 a).1]
    exact add_le_add (mul_le_mul_of_nonneg_left (ho a) (sub_nonneg.2 (hu01 a).2))
      (mul_le_mul_of_nonneg_left (ho' a) (hu01 a).1)
  have h0 := abs_le.1 (hb 0)
  have h1 := abs_le.1 (hb 1)
  have h2 := abs_le.1 (hb 2)
  have hg : planeWeights y 0 + planeWeights y 1 + planeWeights y 2 = planeGauge y := rfl
  have e1 : (planeWeights y 0 - u 0 + (planeWeights y 1 - u 1) + (planeWeights y 2 - u 2)) * K =
      (1 - T) * planeGauge y * K := by congr 1; linarith
  have e2 : (u 0 + u 1 + u 2) * K' = T * planeGauge y * K' := by rw [hs]
  rw [rayOffset, map_sum, Fin.sum_univ_three]
  simp only [map_add, map_smul, smul_eq_mul, ← hu]
  rw [abs_le]
  constructor <;> linarith

/-- A ramp between nought and one. -/
def unitRamp (x : ℝ) : ℝ :=
  max 0 (min 1 x)

/-- The fraction of the weight that goes up: the height on the outer half, and near the core the
height squashed to the middle half of the edge. -/
def heightBlend (t σ : ℝ) : ℝ :=
  t + unitRamp (2 - 4 * σ) * (unitRamp (2 * t - 1 / 2) - t)

/-- On the outer half the fraction is the height. -/
theorem heightBlend_of_half_le {t σ : ℝ} (hσ : 1 / 2 ≤ σ) : heightBlend t σ = t := by
  rw [heightBlend, unitRamp, min_eq_right (by linarith : (2 - 4 * σ) ≤ 1),
    max_eq_left (by linarith), zero_mul, add_zero]

/-- Near the core the fraction is squashed. -/
theorem heightBlend_of_le_quarter {t σ : ℝ} (hσ : σ ≤ 1 / 4) :
    heightBlend t σ = unitRamp (2 * t - 1 / 2) := by
  rw [heightBlend, show unitRamp (2 - 4 * σ) = 1 by
    rw [unitRamp, min_eq_left (by linarith), max_eq_right zero_le_one]]
  ring

/-- The fraction is between nought and one, and near an end of the edge it is near that end. -/
theorem heightBlend_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ : ℝ) :
    heightBlend t σ ∈ Icc (0 : ℝ) 1 ∧ heightBlend t σ ≤ 2 * t ∧
      1 - heightBlend t σ ≤ 2 * (1 - t) := by
  set l := unitRamp (2 - 4 * σ) with hl
  have hl0 : 0 ≤ l := le_max_left _ _
  have hl1 : l ≤ 1 := max_le zero_le_one (min_le_left _ _)
  set τ := unitRamp (2 * t - 1 / 2) with hτ
  have h0 : 0 ≤ τ := le_max_left _ _
  have h1 : τ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h2 : τ ≤ 2 * t := max_le (by linarith [ht.1]) ((min_le_right _ _).trans (by linarith))
  have h3 : 2 * t - 1 ≤ τ := le_max_of_le_right (le_min (by linarith [ht.2]) (by linarith))
  rw [heightBlend, ← hl, ← hτ]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg hl0 h0, mul_le_mul_of_nonneg_left h1 hl0,
      mul_le_mul_of_nonneg_left h2 hl0, mul_le_mul_of_nonneg_left h3 hl0,
      mul_nonneg (sub_nonneg.2 hl1) ht.1, mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 ht.2)]

/-- The ramp varies slowly. -/
theorem abs_unitRamp_sub_le (x x' : ℝ) : |unitRamp x - unitRamp x'| ≤ |x - x'| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- The fraction varies slowly. -/
theorem abs_heightBlend_sub_le {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (σ σ' : ℝ) :
    |heightBlend t σ - heightBlend t' σ'| ≤ 4 * |t - t'| + |σ - σ'| := by
  set l := unitRamp (2 - 4 * σ) with hl
  set l' := unitRamp (2 - 4 * σ') with hl'
  set τ := unitRamp (2 * t - 1 / 2) with hτ
  set τ' := unitRamp (2 * t' - 1 / 2) with hτ'
  have hd : |τ - t| ≤ 1 / 4 + 0 := by
    rw [hτ, unitRamp, abs_le, add_zero]
    obtain ⟨h0, h1⟩ := ht
    rcases min_cases (1 : ℝ) (2 * t - 1 / 2) with ⟨e', h'⟩ | ⟨e', h'⟩ <;> rw [e'] <;>
      rcases max_cases (0 : ℝ) _ with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> constructor <;> linarith
  have hll : |l - l'| ≤ 4 * |σ - σ'| := by
    refine (abs_unitRamp_sub_le _ _).trans (le_of_eq ?_)
    rw [show 2 - 4 * σ - (2 - 4 * σ') = -(4 * (σ - σ')) by ring, abs_neg, abs_mul]
    norm_num
  have hττ : |τ - τ'| ≤ 2 * |t - t'| := by
    refine (abs_unitRamp_sub_le _ _).trans (le_of_eq ?_)
    rw [show 2 * t - 1 / 2 - (2 * t' - 1 / 2) = 2 * (t - t') by ring, abs_mul]
    norm_num
  have hl0 : |l'| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [show (0 : ℝ) ≤ l' from le_max_left _ _],
      max_le zero_le_one (min_le_left _ _)⟩
  rw [show heightBlend t σ - heightBlend t' σ' =
      (t - t') + (l - l') * (τ - t) + l' * ((τ - τ') - (t - t')) by
    simp only [heightBlend, ← hl, ← hl', ← hτ, ← hτ']; ring]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hll hd (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hl0 (abs_sub (τ - τ') (t - t')) (abs_nonneg _) zero_le_one
  nlinarith [abs_nonneg (σ - σ'), abs_nonneg (t - t')]

variable {ι : Type*}

/-- The parameters of the thickened polygon over one edge. -/
def RayParam : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ planeGauge p.2 ≤ 1}

/-- The point of the thickened polygon with the given parameters. -/
def shiftPoint (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    (p : ℝ × ℝ × ℝ) : E :=
  v a + p.1 • (v (next a) - v a) +
    ε • rayOffset (o a) (o (next a)) (heightBlend p.1 (planeGauge p.2)) p.2

/-- Consecutive edges meet. -/
theorem shiftPoint_one (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    (y : ℝ × ℝ) : shiftPoint next v o ε a (1, y) = shiftPoint next v o ε (next a) (0, y) := by
  have h1 : heightBlend 1 (planeGauge y) = 1 := by norm_num [heightBlend, unitRamp]
  have h0 : heightBlend 0 (planeGauge y) = 0 := by norm_num [heightBlend, unitRamp]
  simp [shiftPoint, h1, h0, rayOffset_one, rayOffset_zero]

/-- **Half way out is the side of the tube of half the thickness.** -/
theorem shiftPoint_half (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι)
    {p : ℝ × (Fin 3 → ℝ)} (hw : p.2 ∈ weightSet) (hsum : p.2 0 + p.2 1 + p.2 2 = 1) :
    shiftPoint next v o ε a (p.1, (2 : ℝ)⁻¹ • (p.2 0 - p.2 1 - p.2 2, p.2 1 - p.2 2)) =
      tubePoint next v o (ε / 2) a p := by
  set z : ℝ × ℝ := (p.2 0 - p.2 1 - p.2 2, p.2 1 - p.2 2)
  have hz : planeWeights z = p.2 := planeWeights_point hw
  have hg : planeGauge z = 1 := by rw [planeGauge, hz, hsum]
  rw [shiftPoint, heightBlend_of_half_le (by rw [planeGauge_smul (by norm_num), hg]; norm_num),
    rayOffset_smul _ _ _ (by norm_num), smul_smul, ← div_eq_mul_inv, tubePoint, prismPoint,
    rayOffset, hg, hz, mul_one, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [smul_add, smul_comm (ε / 2), smul_comm (ε / 2)]

/-- The thickened polygon depends continuously on its parameters. -/
theorem continuous_shiftPoint (next : ι → ι) (v : ι → E) (o : ι → Fin 3 → E) (ε : ℝ) (a : ι) :
    Continuous (shiftPoint next v o ε a) := by
  have h : Continuous fun p : ℝ × ℝ × ℝ => (heightBlend p.1 (planeGauge p.2), p.2) := by
    refine Continuous.prodMk ?_ continuous_snd
    have := continuous_planeGauge.comp (continuous_snd : Continuous fun p : ℝ × ℝ × ℝ => p.2)
    unfold heightBlend unitRamp
    fun_prop
  exact (continuous_const.add (continuous_fst.smul continuous_const)).add
    (((continuous_rayOffset (o a) (o (next a))).comp h).const_smul ε)

/-- **One thickened edge is injective.** -/
theorem shiftPoint_injOn {next : ι → ι} {v : ι → E} {o : ι → Fin 3 → E} {ε : ℝ} (hε : ε ≠ 0)
    {a : ι} {α : E →ₗ[ℝ] ℝ} {π : E →ₗ[ℝ] ℝ × ℝ} (hα : α (v (next a) - v a) = 1)
    (hπ : π (v (next a) - v a) = 0) (hπo : ∀ i, π (o a i) = refTriangle i)
    (hπo' : ∀ i, ‖π (o (next a) i) - refTriangle i‖ ≤ 1 / 500)
    (hαo : ∀ i, |ε * α (o a i)| ≤ 1 / 500) (hαo' : ∀ i, |ε * α (o (next a) i)| ≤ 1 / 500) :
    InjOn (shiftPoint next v o ε a) RayParam := by
  rintro ⟨t, y⟩ ⟨ht, hy⟩ ⟨t', y'⟩ ⟨ht', hy'⟩ heq
  simp only at ht hy ht' hy'
  set σ := planeGauge y
  set σ' := planeGauge y'
  set T := heightBlend t σ
  set T' := heightBlend t' σ'
  set S := |t - t'| with hS
  set W := ‖y - y'‖ with hW
  have hS0 : 0 ≤ S := abs_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  set u := upperShare (T * σ, planeWeights y) with hu
  set u' := upperShare (T' * σ', planeWeights y') with hu'
  have hh : |T * σ - T' * σ'| ≤ 4 * S + 12 * W := by
    have h1 := abs_heightBlend_sub_le (t' := t') ht σ σ'
    have h2 := abs_planeGauge_sub_le y y'
    have hσ : |σ| ≤ 1 := abs_le.2 ⟨by linarith [planeGauge_nonneg y], hy⟩
    have hT' : |T'| ≤ 1 := by
      obtain ⟨⟨h0, h1⟩, -⟩ := heightBlend_mem ht' σ'
      exact abs_le.2 ⟨by linarith, h1⟩
    rw [show T * σ - T' * σ' = (T - T') * σ + T' * (σ - σ') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul h1 hσ (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul hT' h2 (abs_nonneg _) zero_le_one
    rw [← hS, ← hW] at *
    linarith
  have hw : ∀ i, |planeWeights y i - planeWeights y' i| ≤ 2 * W := abs_planeWeights_sub_le y y'
  have hD : ∀ i, |u i - u' i| ≤ 4 * S + 18 * W := fun i => by
    refine (abs_upperShare_sub_le _ _ i).trans ?_
    linarith [hw 0, hw 1, hw 2]
  have key : ∀ ν : E →ₗ[ℝ] ℝ, (t - t') * ν (v (next a) - v a) + ε *
      ∑ i, ((planeWeights y i - planeWeights y' i - (u i - u' i)) * ν (o a i) +
        (u i - u' i) * ν (o (next a) i)) = 0 := fun ν => by
    have h := congrArg ν heq
    simp only [shiftPoint, rayOffset, map_add, map_smul, smul_eq_mul,
      Fin.sum_univ_three] at h
    simp only [Fin.sum_univ_three, hu, hu']
    linear_combination h
  have hax : S ≤ (1 / 500) * (24 * S + 114 * W) := by
    have h := key α
    rw [hα, mul_one, Fin.sum_univ_three] at h
    have hb : ∀ i, |ε * ((planeWeights y i - planeWeights y' i - (u i - u' i)) * α (o a i) +
        (u i - u' i) * α (o (next a) i))| ≤ (1 / 500) * (8 * S + 38 * W) := fun i => by
      rw [mul_add, mul_left_comm ε, mul_left_comm ε]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (_ - _) (ε * _), abs_mul (_ - _) (ε * _)]
      have h₁ : |planeWeights y i - planeWeights y' i - (u i - u' i)| ≤
          2 * W + (4 * S + 18 * W) := (abs_sub _ _).trans (add_le_add (hw i) (hD i))
      have := mul_le_mul h₁ (hαo i) (abs_nonneg _) (by linarith)
      have := mul_le_mul (hD i) (hαo' i) (abs_nonneg _) (by linarith)
      linarith
    have := abs_le.1 (hb 0)
    have := abs_le.1 (hb 1)
    have := abs_le.1 (hb 2)
    rw [hS, abs_le]
    constructor <;> linarith
  have hcross : ∀ ν : ℝ × ℝ →ₗ[ℝ] ℝ, (∀ z, |ν z| ≤ ‖z‖) →
      |ν (y - y')| ≤ (1 / 500) * (12 * S + 54 * W) := fun ν hν => by
    have h := key (ν ∘ₗ π)
    simp only [LinearMap.comp_apply, hπ, map_zero, mul_zero, zero_add, hπo,
      Fin.sum_univ_three] at h
    have h' := (mul_eq_zero.1 h).resolve_left hε
    have hνy : ν (y - y') = ∑ i, (planeWeights y i - planeWeights y' i) * ν (refTriangle i) := by
      have e : y - y' = ∑ i, (planeWeights y i - planeWeights y' i) • refTriangle i := by
        conv_lhs => rw [← planeWeights_eq_point y, ← planeWeights_eq_point y']
        simp [Fin.sum_univ_three, refTriangle]
        constructor <;> ring
      rw [e, map_sum]
      simp
    rw [hνy, Fin.sum_univ_three]
    have hb : ∀ i, |(u i - u' i) * (ν (refTriangle i) - ν (π (o (next a) i)))| ≤
        (4 * S + 18 * W) * (1 / 500) := fun i => by
      rw [abs_mul, ← map_sub]
      refine mul_le_mul (hD i) ((hν _).trans ?_) (abs_nonneg _) (by linarith)
      rw [norm_sub_rev]
      exact hπo' i
    have := abs_le.1 (hb 0)
    have := abs_le.1 (hb 1)
    have := abs_le.1 (hb 2)
    rw [abs_le]
    constructor <;> linarith
  have hWle : W ≤ (1 / 500) * (12 * S + 54 * W) := by
    rw [hW, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hcross (LinearMap.fst ℝ ℝ ℝ) fun z => norm_fst_le z,
      hcross (LinearMap.snd ℝ ℝ ℝ) fun z => norm_snd_le z⟩
  have hS' : S = 0 := by linarith
  have hW' : W = 0 := by linarith
  exact Prod.ext (sub_eq_zero.1 (abs_eq_zero.1 hS')) (sub_eq_zero.1 (norm_eq_zero.1 hW'))

variable [Finite ι]

/-- **Thin thickened polygons are embedded.** -/
theorem eventually_shiftPoint_inj {next : ι → ι} (hnext : Function.Injective next) {v : ι → E}
    (hv : IsEmbedded next v) {n : ι → E →ₗ[ℝ] ℝ} {o : ι → Fin 3 → E}
    (hfr : IsTubeFrame next v n o) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b, ∀ p ∈ RayParam, ∀ q ∈ RayParam, p.1 < 1 → q.1 < 1 →
      shiftPoint next v o ε a p = shiftPoint next v o ε b q → a = b ∧ p = q := by
  classical
  have hself : ∀ a, ∀ᶠ ε in 𝓝[>] (0 : ℝ), InjOn (shiftPoint next v o ε a) RayParam := fun a => by
    obtain ⟨α, π, hα, hπ, hπo⟩ := hfr.across a
    have h₁ := fun i => eventually_mul_lt (K := |α (o a i)|) (show (0 : ℝ) < 1 / 500 by norm_num)
    have h₂ := fun i => eventually_mul_lt (K := |α (o (next a) i)|)
      (show (0 : ℝ) < 1 / 500 by norm_num)
    filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂, self_mem_nhdsWithin]
      with ε hε₁ hε₂ hε
    exact shiftPoint_injOn (mem_Ioi.1 hε).ne' hα hπ (fun i => (hπo i).1) (fun i => (hπo i).2)
      (fun i => by rw [abs_mul]; exact (hε₁ i).le) fun i => by rw [abs_mul]; exact (hε₂ i).le
  -- near an end of an edge a point is on the near side of the plane there
  have hside : ∀ a, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ RayParam,
      (0 ≤ n a (shiftPoint next v o ε a p) - n a (v a)) ∧
      (p.1 < 1 → n (next a) (shiftPoint next v o ε a p) - n (next a) (v (next a)) < 0) :=
    fun a => by
    have h₁ := fun i => eventually_mul_lt (K := 2 * |n a (o (next a) i)|) (hfr.out a)
    have h₂ := fun i => eventually_mul_lt (K := 2 * |n (next a) (o a i)|) (hfr.into a)
    filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂] with ε hε₁ hε₂
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    simp only at ht hy ⊢
    obtain ⟨hT, hT0, hT1⟩ := heightBlend_mem ht (planeGauge y)
    set T := heightBlend t (planeGauge y)
    have hg0 := planeGauge_nonneg y
    obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i => |n a (o (next a) i)|
    obtain ⟨i₂, hi₂⟩ := Finite.exists_max fun i => |n (next a) (o a i)|
    constructor
    · have hb := abs_map_rayOffset_le (n a) (K := 0) (o := o a) (o' := o (next a))
        (fun i => by rw [hfr.flat, abs_zero]) hi₁ hT hy
      have hlt := hε₁ i₁
      have hm : |ε| * (T * planeGauge y * |n a (o (next a) i₁)|) ≤
          t * (|ε| * (2 * |n a (o (next a) i₁)|)) := by
        have : T * planeGauge y ≤ t * 2 := (mul_le_of_le_one_right hT.1 hy).trans (by linarith)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this
          (abs_nonneg (n a (o (next a) i₁)))) (abs_nonneg ε)
        linarith
      have h3 : |ε * n a (rayOffset (o a) (o (next a)) T y)| ≤
          |ε| * (T * planeGauge y * |n a (o (next a) i₁)|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using hb) (abs_nonneg ε)
      have h4 := neg_abs_le (ε * n a (rayOffset (o a) (o (next a)) T y))
      have h5 := mul_le_mul_of_nonneg_left hlt.le ht.1
      have e : n a (shiftPoint next v o ε a (t, y)) = n a (v a) +
          t * n a (v (next a) - v a) + ε * n a (rayOffset (o a) (o (next a)) T y) := by
        simp only [shiftPoint, map_add, map_smul, smul_eq_mul]
        rfl
      rw [e]
      linarith
    · intro ht1
      have hb := abs_map_rayOffset_le (n (next a)) (K' := 0) (o := o a) (o' := o (next a))
        hi₂ (fun i => by rw [hfr.flat, abs_zero]) hT hy
      have hlt := hε₂ i₂
      have hm : |ε| * ((1 - T) * planeGauge y * |n (next a) (o a i₂)|) ≤
          (1 - t) * (|ε| * (2 * |n (next a) (o a i₂)|)) := by
        have : (1 - T) * planeGauge y ≤ (1 - t) * 2 :=
          (mul_le_of_le_one_right (sub_nonneg.2 hT.2) hy).trans (by linarith)
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this
          (abs_nonneg (n (next a) (o a i₂)))) (abs_nonneg ε)
        linarith
      have h3 : |ε * n (next a) (rayOffset (o a) (o (next a)) T y)| ≤
          |ε| * ((1 - T) * planeGauge y * |n (next a) (o a i₂)|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa using hb) (abs_nonneg ε)
      have h4 := le_abs_self (ε * n (next a) (rayOffset (o a) (o (next a)) T y))
      have h5 := mul_lt_mul_of_pos_left hlt (sub_pos.2 ht1)
      have e : n (next a) (shiftPoint next v o ε a (t, y)) = n (next a) (v (next a)) -
          (1 - t) * n (next a) (v (next a) - v a) +
            ε * n (next a) (rayOffset (o a) (o (next a)) T y) := by
        simp only [shiftPoint, map_add, map_smul, map_sub, smul_eq_mul]
        show _ = n (next a) (v (next a)) - (1 - t) * (n (next a) (v (next a)) - n (next a) (v a)) +
          ε * n (next a) (rayOffset (o a) (o (next a)) T y)
        ring
      rw [e]
      linarith
  have hfar : ∀ a b, ∀ᶠ ε in 𝓝[>] (0 : ℝ), a ≠ b → next a ≠ b → next b ≠ a →
      ∀ p ∈ RayParam, ∀ q ∈ RayParam,
        shiftPoint next v o ε a p ≠ shiftPoint next v o ε b q := fun a b => by
    by_cases h : a ≠ b ∧ next a ≠ b ∧ next b ≠ a
    swap
    · exact Eventually.of_forall fun ε h₀ h₁ h₂ => absurd ⟨h₀, h₁, h₂⟩ h
    have hc : ∀ c, IsCompact (segment ℝ (v c) (v (next c))) := fun c => by
      rw [← convexHull_pair]
      exact (toFinite _).isCompact_convexHull ℝ
    obtain ⟨δ, hδ, hdist⟩ := Metric.exists_pos_forall_lt_edist (hc a) (hc b).isClosed
      (((isEmbedded_iff hnext v).1 hv).2.1 a b h.1 h.2.1 h.2.2)
    have hnear : ∀ c, ∃ K, ∀ (ε : ℝ), ∀ p ∈ RayParam,
        ‖shiftPoint next v o ε c p - edgePoint next v c p.1‖ ≤ |ε| * K := fun c => by
      refine ⟨3 * ∑ i, (‖o c i‖ + ‖o (next c) i‖), fun ε p hp => ?_⟩
      rw [edgePoint_eq_add, shiftPoint, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
      rw [rayOffset, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hu : upperShare (heightBlend p.1 (planeGauge p.2) * planeGauge p.2,
          planeWeights p.2) i ∈ Icc 0 (planeWeights p.2 i) :=
        ⟨le_min (planeWeights_nonneg _ i) (le_max_left _ _), min_le_left _ _⟩
      have hwi : planeWeights p.2 i ≤ 1 := by
        have := hp.2
        have := planeWeights_nonneg p.2 0
        have := planeWeights_nonneg p.2 1
        have := planeWeights_nonneg p.2 2
        rw [planeGauge] at *
        fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;> linarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1,
        abs_of_nonneg (sub_nonneg.2 hu.2)]
      nlinarith [norm_nonneg (o c i), norm_nonneg (o (next c) i), hu.1, hu.2]
    obtain ⟨Ka, hKa⟩ := hnear a
    obtain ⟨Kb, hKb⟩ := hnear b
    filter_upwards [eventually_mul_lt (K := Ka + Kb) (NNReal.coe_pos.2 hδ)]
      with ε hε _ _ _ p hp q hq heq
    have hd := hdist _ (edgePoint_mem_segment next v a hp.1) _
      (edgePoint_mem_segment next v b hq.1)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg δ.coe_nonneg, dist_eq_norm] at hd
    have hA := hKa ε p hp
    have hB := hKb ε q hq
    rw [heq, norm_sub_rev] at hA
    have := norm_sub_le_norm_sub_add_norm_sub (edgePoint next v a p.1)
      (shiftPoint next v o ε b q) (edgePoint next v b q.1)
    rw [mul_add] at hε
    linarith
  filter_upwards [eventually_all.2 hself, eventually_all.2 hside,
    eventually_all.2 fun a => eventually_all.2 (hfar a)]
    with ε h1 h2 h3 a b p hp q hq hp1 hq1 heq
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, h1 a hp hq heq⟩
  by_cases hb : next a = b
  · subst hb
    have hlo := (h2 a p hp).2 hp1
    have hup := (h2 (next a) q hq).1
    rw [heq] at hlo
    linarith
  by_cases ha : next b = a
  · subst ha
    have hlo := (h2 b q hq).2 hq1
    have hup := (h2 (next b) p hp).1
    rw [heq] at hup
    linarith
  exact absurd heq (h3 a b hab hb ha p hp q hq)

end LowDimensionalTopology.Tower.Tube
