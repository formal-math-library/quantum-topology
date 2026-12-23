import Canon.Agreement.Mostow.QuasiConformal
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Tests for quasi-conformal homeomorphisms

* A map of the line with slopes `2` and `1` on the two sides of `0` has dilatation `2` there.
* A map that is quadratic on one side of `0` is not quasi-conformal, and neither is one whose
  dilatation is finite everywhere but not bounded.
* Where every small sphere has at most one point, every homeomorphism has dilatation `1`.
-/

noncomputable section

namespace RefAgreement.Mostow.QuasiConformalTests

open scoped ENNReal Topology
open Filter MeasureTheory

/-- The dilatation of a homeomorphism of the line is read off from two displacements. -/
theorem linearDilatation_line (f : ℝ ≃ₜ ℝ) (x a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), |f x - f (x - t)| = a * t ∧ |f x - f (x + t)| = b * t) :
    linearDilatation f x = ENNReal.ofReal (max a b / min a b) := by
  refine (Tendsto.congr' ?_ tendsto_const_nhds).limsup_eq
  filter_upwards [h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [Real.sphere_eq_pair _ ht0.le, iSup_pair, iInf_pair, edist_dist, edist_dist, Real.dist_eq,
    Real.dist_eq, ht.1, ht.2, ← ENNReal.ofReal_max, ← ENNReal.ofReal_min,
    ← max_mul_of_nonneg _ _ ht0.le, ← min_mul_of_nonneg _ _ ht0.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos (lt_min ha hb) ht0), mul_div_mul_right _ _ ht0.ne']

/-- Slope 2 to the left of 0, slope 1 to the right. -/
def twoSlopes : ℝ ≃ₜ ℝ where
  toFun x := max x 0 + 2 * min x 0
  invFun y := max y 0 + min y 0 / 2
  left_inv x := by
    rcases le_total x 0 with h | h
    · have h2 : 2 * x ≤ 0 := by linarith
      simp [h, h2]
    · simp [h]
  right_inv y := by
    rcases le_total y 0 with h | h
    · have h2 : y / 2 ≤ 0 := by linarith
      simp [h, h2]
      ring
    · simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- At the corner the dilatation is `2`. -/
theorem linearDilatation_twoSlopes_zero : linearDilatation twoSlopes 0 = ENNReal.ofReal 2 := by
  rw [linearDilatation_line twoSlopes 0 2 1 two_pos one_pos]
  · norm_num
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    constructor <;> simp [twoSlopes, ht.le, abs_of_pos ht]

/-- The dilatation is at most `2` everywhere. -/
theorem linearDilatation_twoSlopes_le (x : ℝ) :
    linearDilatation twoSlopes x ≤ ENNReal.ofReal 2 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [linearDilatation_line twoSlopes x 2 2 two_pos two_pos]
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 h)] with t ⟨ht, ht'⟩
      have h1 : x - t ≤ 0 := by linarith
      have h2 : x + t ≤ 0 := by linarith
      constructor <;> simp [twoSlopes, h.le, h1, h2, ← mul_sub, abs_mul, abs_of_pos ht]
  · exact linearDilatation_twoSlopes_zero.le
  · rw [linearDilatation_line twoSlopes x 1 1 one_pos one_pos]
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · filter_upwards [Ioo_mem_nhdsGT h] with t ⟨ht, ht'⟩
      have h1 : 0 ≤ x - t := by linarith
      have h2 : 0 ≤ x + t := by linarith
      constructor <;> simp [twoSlopes, h.le, h1, h2, abs_of_pos ht]

/-- For the measure at the corner the map with two slopes is `2`-quasi-conformal, but not
`1`-quasi-conformal. -/
theorem isKQuasiConformal_twoSlopes_dirac :
    IsKQuasiConformal (Measure.dirac (0 : ℝ)) 2 twoSlopes ∧
      ¬ IsKQuasiConformal (Measure.dirac (0 : ℝ)) 1 twoSlopes := by
  have h : (linearDilatation twoSlopes 0 : EReal) = (2 : ℝ) := by
    rw [linearDilatation_twoSlopes_zero, EReal.coe_ennreal_ofReal, max_eq_left two_pos.le]
  refine ⟨⟨⟨2, linearDilatation_twoSlopes_le⟩, ?_⟩, fun h₁ => ?_⟩
  · rw [ae_dirac_eq, eventually_pure, h]
  · have h₂ := h₁.2
    rw [ae_dirac_eq, eventually_pure, h, EReal.coe_le_coe_iff] at h₂
    norm_num at h₂

/-- Squares to the right of 0, the identity to the left. -/
def squareRight : ℝ ≃ₜ ℝ where
  toFun x := min x 0 + max x 0 ^ 2
  invFun y := min y 0 + √(max y 0)
  left_inv x := by rcases le_total x 0 with h | h <;> simp [h, Real.sqrt_sq]
  right_inv y := by rcases le_total y 0 with h | h <;> simp [h, Real.sq_sqrt]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A map that is quadratic on one side of `0` has infinite dilatation there. -/
theorem linearDilatation_squareRight_zero : linearDilatation squareRight 0 = ⊤ := by
  refine (Tendsto.congr' ?_ (ENNReal.tendsto_ofReal_atTop.comp tendsto_inv_nhdsGT_zero)).limsup_eq
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ⟨ht, ht'⟩
  have hl : |squareRight 0 - squareRight (0 - t)| = t := by
    simp [squareRight, ht.le, abs_of_pos ht]
  have hr : |squareRight 0 - squareRight (0 + t)| = t ^ 2 := by
    simp [squareRight, ht.le]
  have hle : t ^ 2 ≤ t := by nlinarith
  rw [Real.sphere_eq_pair _ ht.le, iSup_pair, iInf_pair, edist_dist, edist_dist, Real.dist_eq,
    Real.dist_eq, hl, hr, max_eq_left (ENNReal.ofReal_le_ofReal hle),
    min_eq_right (ENNReal.ofReal_le_ofReal hle), ← ENNReal.ofReal_div_of_pos (by positivity),
    Function.comp_apply]
  congr 1
  field_simp

/-- A map that is quadratic on one side of a point is not quasi-conformal. -/
theorem not_isQuasiConformal_squareRight : ¬ IsQuasiConformal squareRight := fun ⟨_, h⟩ =>
  ENNReal.ofReal_ne_top (top_le_iff.1 (linearDilatation_squareRight_zero ▸ h 0))

/-- It is not `K`-quasi-conformal, whatever the measure is. -/
theorem not_isKQuasiConformal_squareRight (μ : Measure ℝ) (K : ℝ) :
    ¬ IsKQuasiConformal μ K squareRight :=
  fun h => not_isQuasiConformal_squareRight h.1

/-- The map of `ℕ × ℝ`, a row of lines at distance 1, which on the `k`-th line has slope `k + 1`
to the left of 0 and slope 1 to the right. -/
def cornerRow : ℕ × ℝ ≃ₜ ℕ × ℝ where
  toFun q := (q.1, max q.2 0 + (q.1 + 1) * min q.2 0)
  invFun q := (q.1, max q.2 0 + min q.2 0 * ((q.1 : ℝ) + 1)⁻¹)
  left_inv q := by
    obtain ⟨k, x⟩ := q
    have hk : (0 : ℝ) < k + 1 := by positivity
    rcases le_total x 0 with h | h
    · simp [h, mul_nonpos_of_nonneg_of_nonpos hk.le h]
      field_simp
    · simp [h]
  right_inv q := by
    obtain ⟨k, x⟩ := q
    have hk : (0 : ℝ) < k + 1 := by positivity
    rcases le_total x 0 with h | h
    · have h2 : x * ((k : ℝ) + 1)⁻¹ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (inv_nonneg.2 hk.le)
      simp [h, h2]
      field_simp
    · simp [h]
  continuous_toFun := continuous_prod_of_discrete_left.2 fun k => by simp only; fun_prop
  continuous_invFun := continuous_prod_of_discrete_left.2 fun k => by simp only; fun_prop

/-- A sphere of radius below 1 in the row of lines is a pair of points of one line. -/
theorem sphere_row (k : ℕ) (x t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.sphere (k, x) t = {(k, x - t), (k, x + t)} := by
  ext ⟨j, y⟩
  simp only [Metric.mem_sphere, Prod.dist_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · intro h
    have hj : j = k := by
      by_contra hne
      have h1 : 1 ≤ dist j k := Nat.pairwise_one_le_dist hne
      linarith [h1.trans (le_max_left _ (dist y x)), ht.2]
    subst hj
    rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_eq ht.1.le] at h
    rcases h with h | h
    · exact Or.inr ⟨rfl, by linarith⟩
    · exact Or.inl ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rw [dist_self, max_eq_right dist_nonneg, Real.dist_eq] <;> simp [abs_of_pos ht.1]

/-- The dilatation in the row is read off from two displacements of one line. -/
theorem linearDilatation_row (k : ℕ) (x a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(cornerRow (k, x)).2 - (cornerRow (k, x - t)).2| = a * t ∧
      |(cornerRow (k, x)).2 - (cornerRow (k, x + t)).2| = b * t) :
    linearDilatation cornerRow (k, x) = ENNReal.ofReal (max a b / min a b) := by
  refine (Tendsto.congr' ?_ tendsto_const_nhds).limsup_eq
  filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht ht0
  have e : ∀ y, edist (cornerRow (k, x)) (cornerRow (k, y)) =
      ENNReal.ofReal |(cornerRow (k, x)).2 - (cornerRow (k, y)).2| := fun y => by
    rw [edist_dist, Prod.dist_eq, show (cornerRow (k, y)).1 = (cornerRow (k, x)).1 from rfl,
      dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  rw [sphere_row k x t ht0, iSup_pair, iInf_pair, e, e, ht.1, ht.2, ← ENNReal.ofReal_max,
    ← ENNReal.ofReal_min, ← max_mul_of_nonneg _ _ ht0.1.le, ← min_mul_of_nonneg _ _ ht0.1.le,
    ← ENNReal.ofReal_div_of_pos (mul_pos (lt_min ha hb) ht0.1), mul_div_mul_right _ _ ht0.1.ne']

/-- At the corner of the `k`-th line its dilatation is `k + 1`. -/
theorem linearDilatation_cornerRow_zero (k : ℕ) :
    linearDilatation cornerRow (k, 0) = ENNReal.ofReal (k + 1) := by
  rw [linearDilatation_row k 0 (k + 1) 1 (by positivity) one_pos]
  · simp
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hk : (0 : ℝ) < k + 1 := by positivity
    constructor <;> simp [cornerRow, ht.le, abs_of_pos ht, abs_of_pos hk]

/-- A homeomorphism with unbounded dilatation is not quasi-conformal. -/
theorem not_isQuasiConformal_cornerRow : ¬ IsQuasiConformal cornerRow := fun ⟨C, h⟩ => by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h' := h (k, 0)
  rw [linearDilatation_cornerRow_zero, ENNReal.ofReal_le_ofReal_iff'] at h'
  have hk' : (0 : ℝ) < k + 1 := by positivity
  rcases h' with h' | h' <;> linarith

/-- It is not `K`-quasi-conformal, whatever the measure is. -/
theorem not_isKQuasiConformal_cornerRow [MeasurableSpace (ℕ × ℝ)] (μ : Measure (ℕ × ℝ)) (K : ℝ) :
    ¬ IsKQuasiConformal μ K cornerRow :=
  fun h => not_isQuasiConformal_cornerRow h.1

/-- The points 0 and 2⁻ⁿ. -/
abbrev Geometric : Type := {x : ℝ // x = 0 ∨ ∃ n : ℕ, x = (1 / 2) ^ n}

/-- Two different points of `Geometric` are at least half as far apart as the greater is from
0. -/
theorem le_two_mul_dist (x y : Geometric) (h : x ≠ y) : max x.1 y.1 ≤ 2 * dist x y := by
  have key : ∀ m n : ℕ, m < n → ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ m / 2 := fun m n hmn => by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn).trans_eq ?_
    rw [pow_succ]; ring
  rcases x with ⟨x, rfl | ⟨m, rfl⟩⟩ <;> rcases y with ⟨y, rfl | ⟨n, rfl⟩⟩
  · exact absurd rfl h
  · have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    simp [Subtype.dist_eq, Real.dist_eq]
  · have : (0 : ℝ) < (1 / 2) ^ m := by positivity
    simp [Subtype.dist_eq]
  · rw [Subtype.dist_eq, Real.dist_eq]
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · have := key m n hmn
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · exact absurd rfl h
    · have := key n m hmn
      have : (0 : ℝ) < (1 / 2) ^ m := by positivity
      rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]
      linarith

open Classical in
/-- The map that exchanges `2^(-2k)` and `2^(-2k-1)` and fixes 0. -/
def swapPoint (x : Geometric) : Geometric :=
  if h : ∃ k : ℕ, x.1 = (1 / 4) ^ k then
    ⟨x.1 / 2, Or.inr <| by
      obtain ⟨k, hk⟩ := h
      exact ⟨2 * k + 1, by rw [hk, pow_succ, pow_mul]; norm_num; ring⟩⟩
  else ⟨2 * x.1, by
    obtain h0 | ⟨n, hn⟩ := x.2
    · exact Or.inl (by rw [h0, mul_zero])
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, by rw [hn, pow_mul]; norm_num⟩ h
      · exact Or.inr ⟨2 * k, by rw [hn, pow_succ]; ring⟩⟩

/-- A power of 1/4 is half of no power of 1/4. -/
theorem quarter_ne_half (i j : ℕ) : ((1 : ℝ) / 4) ^ i ≠ (1 / 4) ^ j / 2 := fun h => by
  have h2 : ((1 : ℝ) / 2) ^ (2 * i) = (1 / 2) ^ (2 * j + 1) := by
    rw [pow_succ, pow_mul, pow_mul]; norm_num at h ⊢; linarith
  have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h2
  omega

/-- A power of 1/4 is halved. -/
theorem swapPoint_of_exists {x : Geometric} (h : ∃ k : ℕ, x.1 = (1 / 4) ^ k) :
    (swapPoint x).1 = x.1 / 2 := by
  simp only [swapPoint, dif_pos h]

/-- Any other point is doubled. -/
theorem swapPoint_of_not_exists {x : Geometric} (h : ¬ ∃ k : ℕ, x.1 = (1 / 4) ^ k) :
    (swapPoint x).1 = 2 * x.1 := by
  simp only [swapPoint, dif_neg h]

/-- Exchanging twice gives the point back. -/
theorem swapPoint_swapPoint (x : Geometric) : swapPoint (swapPoint x) = x := by
  apply Subtype.ext
  by_cases h : ∃ k : ℕ, x.1 = (1 / 4) ^ k
  · have h2 : ¬ ∃ k : ℕ, (swapPoint x).1 = (1 / 4) ^ k := by
      rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := h
      rw [swapPoint_of_exists ⟨k, hk⟩, hk] at hj
      exact quarter_ne_half j k hj.symm
    rw [swapPoint_of_not_exists h2, swapPoint_of_exists h]
    ring
  · have hx := swapPoint_of_not_exists h
    obtain h0 | ⟨n, hn⟩ := x.2
    · have h2 : ¬ ∃ k : ℕ, (swapPoint x).1 = (1 / 4) ^ k := by
        rintro ⟨j, hj⟩
        rw [hx, h0, mul_zero] at hj
        exact (pow_ne_zero j (by norm_num)) hj.symm
      rw [swapPoint_of_not_exists h2, hx, h0, mul_zero, mul_zero]
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact absurd ⟨k, by rw [hn, pow_mul]; norm_num⟩ h
      · have h2 : ∃ j : ℕ, (swapPoint x).1 = (1 / 4) ^ j :=
          ⟨k, by rw [hx, hn, pow_succ, pow_mul]; norm_num; ring⟩
        rw [swapPoint_of_exists h2, hx]
        ring

/-- The exchange is at most twice as large as its argument. -/
theorem swapPoint_le (x : Geometric) : 0 ≤ (swapPoint x).1 ∧ (swapPoint x).1 ≤ 2 * x.1 := by
  have h0 : 0 ≤ x.1 := by
    obtain h | ⟨n, h⟩ := x.2 <;> rw [h]; positivity
  by_cases h : ∃ k : ℕ, x.1 = (1 / 4) ^ k
  · rw [swapPoint_of_exists h]; constructor <;> linarith
  · rw [swapPoint_of_not_exists h]; constructor <;> linarith

/-- The exchange is Lipschitz. -/
theorem lipschitzWith_swapPoint : LipschitzWith 4 swapPoint :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rcases eq_or_ne x y with rfl | h
    · simp
    · have hx := swapPoint_le x
      have hy := swapPoint_le y
      calc dist (swapPoint x) (swapPoint y) ≤ max (swapPoint x).1 (swapPoint y).1 := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
            constructor <;>
              linarith [hx.1, hy.1, le_max_left (swapPoint x).1 (swapPoint y).1,
                le_max_right (swapPoint x).1 (swapPoint y).1]
        _ ≤ 2 * max x.1 y.1 := max_le (by linarith [hx.2, le_max_left x.1 y.1])
              (by linarith [hy.2, le_max_right x.1 y.1])
        _ ≤ 4 * dist x y := by linarith [le_two_mul_dist x y h]

/-- The exchange as a homeomorphism. -/
def exchange : Geometric ≃ₜ Geometric where
  toFun := swapPoint
  invFun := swapPoint
  left_inv := swapPoint_swapPoint
  right_inv := swapPoint_swapPoint
  continuous_toFun := lipschitzWith_swapPoint.continuous
  continuous_invFun := lipschitzWith_swapPoint.continuous

/-- Every sphere about `0` in `Geometric` has at most one point, so every homeomorphism has
dilatation `1` there. -/
theorem linearDilatation_zero (f : Geometric ≃ₜ Geometric) :
    linearDilatation f ⟨0, Or.inl rfl⟩ = 1 := by
  let o : Geometric := ⟨0, Or.inl rfl⟩
  have hpos (x : Geometric) : 0 ≤ x.1 := by
    obtain h | ⟨n, h⟩ := x.2 <;> rw [h]
    positivity
  have hmem {x : Geometric} {t : ℝ} (hx : x ∈ Metric.sphere o t) : x.1 = t := by
    rwa [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hpos x)] at hx
  refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun t => ?_)) ?_
  · refine ENNReal.div_le_of_le_mul ((iSup₂_le fun q hq => le_iInf₂ fun r hr => ?_).trans_eq
      (one_mul _).symm)
    rw [Subtype.ext ((hmem hq).trans (hmem hr).symm)]
  · have ht : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => by simp⟩
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine ht.frequently (Eventually.of_forall fun k => ?_).frequently
    let q : Geometric := ⟨(1 / 2) ^ k, Or.inr ⟨k, rfl⟩⟩
    have hq : q ∈ Metric.sphere o ((1 / 2) ^ k) := by
      rw [Metric.mem_sphere, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hpos q)]
    have hne : edist (f o) (f q) ≠ 0 := by
      rw [Ne, edist_eq_zero, f.injective.eq_iff, Subtype.ext_iff]
      exact (pow_ne_zero k (by norm_num : (1 : ℝ) / 2 ≠ 0)).symm
    rw [← ENNReal.div_self hne (edist_ne_top _ _)]
    exact ENNReal.div_le_div (le_iSup₂ (f := fun x (_ : x ∈ Metric.sphere o ((1 / 2) ^ k)) =>
      edist (f o) (f x)) q hq) (iInf₂_le q hq)

/-- The identity has dilatation `1`, although most small spheres are empty. -/
theorem linearDilatation_geometric :
    linearDilatation (Homeomorph.refl Geometric) ⟨0, Or.inl rfl⟩ = 1 :=
  linearDilatation_zero _

/-- The exchange has dilatation `1` as well. -/
theorem linearDilatation_exchange : linearDilatation exchange ⟨0, Or.inl rfl⟩ = 1 :=
  linearDilatation_zero _

end RefAgreement.Mostow.QuasiConformalTests

end
