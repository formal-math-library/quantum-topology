/-
Domains of the ball given by four kinds of slices, and surfaces matched by two maps of the slices.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SlicedDomain

/-!
# Tower domains of the ball

Four functions of the direction, `e`, `k`, `g`, `h` from the middle of the ball outwards, and a
profile of the radius give a function whose negative set in the ball consists of a slab `e < 2`,
a column `k < 1`, a slab `g < 2` and a column `h < 1` up to the sphere.  The domain where it is
nonnegative is regular.  A map of the directions on `e < 2` and one on `g < 2` that agree on the
middle column, the latter being the identity on the outer column, match the outsides of two such
domains radius by radius.

## Main definitions and results

* `FarFloer.HaydenSundberg.towerFun`: the function of a tower domain.
* `FarFloer.HaydenSundberg.IsTowerPair`, `FarFloer.HaydenSundberg.towerMap`: the matching.
* `FarFloer.HaydenSundberg.IsTowerPair.topologicallyIsotopicRelBoundary`.
-/

open AlgebraicTopology Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

open SimplyConnectedFour.Forms (H₂)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The value cut out at each radius: `-1` inside, `2` on `[58, 62]`, `1` on `[64, 70]`, `2` on
`[72, 78]`, `1` on `[80, 88]` and `4` beyond `95`, in hundredths. -/
def towerLevel (r : ℝ) : ℝ :=
  -1 + 3 * sliceStep (55/100) (58/100) r - sliceStep (62/100) (64/100) r +
    sliceStep (70/100) (72/100) r - sliceStep (78/100) (80/100) r +
    3 * sliceStep (88/100) (95/100) r

/-- The mean with weight `t` of the second value. -/
def blend (t a b : ℝ) : ℝ :=
  (1 - t) * a + t * b

/-- The function of the direction used at each radius. -/
def towerMix (e k g h : E4 → ℝ) (r : ℝ) (u : E4) : ℝ :=
  blend (sliceStep (81/100) (87/100) r) (blend (sliceStep (73/100) (77/100) r)
    (blend (sliceStep (65/100) (69/100) r) (e u) (k u)) (g u)) (h u)

/-- The function of the tower domain of `e`, `k`, `g` and `h`. -/
def towerFun (e k g h : E4 → ℝ) (y : E4) : ℝ :=
  sliceStep (1/5) (3/10) ‖y‖ * towerMix e k g h ‖y‖ (sliceDir y) - towerLevel ‖y‖

section profile

variable {a b t c d r : ℝ}

/-- Nothing but the first value at weight zero. -/
@[simp] theorem blend_zero (a b : ℝ) : blend 0 a b = a := by simp [blend]

/-- Nothing but the second value at weight one. -/
@[simp] theorem blend_one (a b : ℝ) : blend 1 a b = b := by simp [blend]

/-- A mean of equal values is that value. -/
theorem blend_self (t a : ℝ) : blend t a a = a := by simp only [blend]; ring

/-- If a mean is below a bound, so is one of the values. -/
theorem lt_or_lt_of_blend_lt (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (h : blend t a b < c) :
    a < c ∨ b < c := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  simp only [blend] at h
  nlinarith [mul_le_mul_of_nonneg_left hn.1 (sub_nonneg.2 ht₁),
    mul_le_mul_of_nonneg_left hn.2 ht₀]

/-- Values on one side of a level have their mean there. -/
theorem blend_le_of_le (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : a ≤ c) (hb : b ≤ c) :
    blend t a b ≤ c := by
  simp only [blend]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht₁), mul_le_mul_of_nonneg_left hb ht₀]

/-- Values on one side of a level have their mean there. -/
theorem le_blend_of_le (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ blend t a b := by
  simp only [blend]
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht₁), mul_le_mul_of_nonneg_left hb ht₀]

/-- The step is not negative. -/
theorem sliceStep_nonneg (a b r : ℝ) : 0 ≤ sliceStep a b r :=
  Real.smoothTransition.nonneg _

/-- The step is at most one. -/
theorem sliceStep_le_one (a b r : ℝ) : sliceStep a b r ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The profile is smooth. -/
theorem contDiff_towerLevel : ContDiff ℝ ∞ towerLevel :=
  ((((contDiff_const.add (contDiff_const.mul contDiff_sliceStep)).sub contDiff_sliceStep).add
    contDiff_sliceStep).sub contDiff_sliceStep).add (contDiff_const.mul contDiff_sliceStep)

/-- The profile near the middle of the ball. -/
theorem towerLevel_inner (hr : r ≤ 55/100) : towerLevel r = -1 := by
  rw [towerLevel, sliceStep_eq_zero (by norm_num) hr,
    sliceStep_eq_zero (by norm_num) (by linarith), sliceStep_eq_zero (by norm_num) (by linarith),
    sliceStep_eq_zero (by norm_num) (by linarith), sliceStep_eq_zero (by norm_num) (by linarith)]
  norm_num

/-- The inner slab. -/
theorem towerLevel_slab_inner (h₀ : 58/100 ≤ r) (h₁ : r ≤ 62/100) : towerLevel r = 2 := by
  rw [towerLevel, sliceStep_eq_one (by norm_num) h₀, sliceStep_eq_zero (by norm_num) h₁,
    sliceStep_eq_zero (by norm_num) (by linarith), sliceStep_eq_zero (by norm_num) (by linarith),
    sliceStep_eq_zero (by norm_num) (by linarith)]
  norm_num

/-- The middle column. -/
theorem towerLevel_column_middle (h₀ : 64/100 ≤ r) (h₁ : r ≤ 70/100) : towerLevel r = 1 := by
  rw [towerLevel, sliceStep_eq_one (by norm_num) (by linarith), sliceStep_eq_one (by norm_num) h₀,
    sliceStep_eq_zero (by norm_num) h₁, sliceStep_eq_zero (by norm_num) (by linarith),
    sliceStep_eq_zero (by norm_num) (by linarith)]
  norm_num

/-- The outer slab. -/
theorem towerLevel_slab_outer (h₀ : 72/100 ≤ r) (h₁ : r ≤ 78/100) : towerLevel r = 2 := by
  rw [towerLevel, sliceStep_eq_one (by norm_num) (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), sliceStep_eq_one (by norm_num) h₀,
    sliceStep_eq_zero (by norm_num) h₁, sliceStep_eq_zero (by norm_num) (by linarith)]
  norm_num

/-- The outer column. -/
theorem towerLevel_column_outer (h₀ : 80/100 ≤ r) (h₁ : r ≤ 88/100) : towerLevel r = 1 := by
  rw [towerLevel, sliceStep_eq_one (by norm_num) (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), sliceStep_eq_one (by norm_num) (by linarith),
    sliceStep_eq_one (by norm_num) h₀, sliceStep_eq_zero (by norm_num) h₁]
  norm_num

/-- The profile near the sphere. -/
theorem towerLevel_outer (hr : 95/100 ≤ r) : towerLevel r = 4 := by
  rw [towerLevel, sliceStep_eq_one (by norm_num) (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), sliceStep_eq_one (by norm_num) (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), sliceStep_eq_one (by norm_num) hr]
  norm_num

/-- Up to the end of the outer column the profile is at most `2`. -/
theorem towerLevel_le_two (hr : r ≤ 88/100) : towerLevel r ≤ 2 := by
  rw [towerLevel, sliceStep_eq_zero (a := 88/100) (by norm_num) hr]
  have h1 := sliceStep_le_one (55/100) (58/100) r
  have h2 := sliceStep_nonneg (78/100) (80/100) r
  rcases le_total r (70/100) with h | h
  · rw [sliceStep_eq_zero (a := 70/100) (by norm_num) h]
    linarith [sliceStep_nonneg (62/100) (64/100) r]
  · rw [sliceStep_eq_one (a := 62/100) (b := 64/100) (by norm_num) (by linarith)]
    linarith [sliceStep_le_one (70/100) (72/100) r]

/-- The profile is stationary only on its plateaus, where it is `1` or `2`, and it is `1` on
them from the radius `4/5` on. -/
theorem towerLevel_of_deriv_eq_zero (h₀ : 55/100 < r) (h₁ : r < 95/100)
    (hd : deriv towerLevel r = 0) :
    (towerLevel r = 1 ∨ towerLevel r = 2) ∧ (80/100 ≤ r → towerLevel r = 1) := by
  have hs : ∀ (v w : ℝ), v ≠ 0 → ∀ {a b : ℝ}, a < r → r < b →
      (towerLevel =ᶠ[𝓝 r] fun x => w + v * sliceStep a b x) → False := fun v w hv a b ha hb he => by
    rw [he.deriv_eq, deriv_const_add, deriv_const_mul_field] at hd
    exact hv ((mul_eq_zero.1 hd).resolve_right (deriv_sliceStep_pos ha hb).ne')
  by_cases a₁ : r < 58/100
  · refine (hs 3 (-1) (by norm_num) h₀ a₁ ?_).elim
    filter_upwards [Iio_mem_nhds a₁] with x (hx : x < 58/100)
    simp only [towerLevel]
    rw [sliceStep_eq_zero (a := 62/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 70/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 78/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  by_cases a₂ : r ≤ 62/100
  · exact ⟨Or.inr (towerLevel_slab_inner (not_lt.1 a₁) a₂), fun h => by linarith⟩
  by_cases a₃ : r < 64/100
  · refine (hs (-1) 2 (by norm_num) (not_le.1 a₂) a₃ ?_).elim
    filter_upwards [Ioo_mem_nhds (not_le.1 a₂) a₃] with x ⟨hx, hx'⟩
    simp only [towerLevel]
    rw [sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 70/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 78/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  by_cases a₄ : r ≤ 70/100
  · exact ⟨Or.inl (towerLevel_column_middle (not_lt.1 a₃) a₄), fun h => by linarith⟩
  by_cases a₅ : r < 72/100
  · refine (hs 1 1 (by norm_num) (not_le.1 a₄) a₅ ?_).elim
    filter_upwards [Ioo_mem_nhds (not_le.1 a₄) a₅] with x ⟨hx, hx'⟩
    simp only [towerLevel]
    rw [sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 62/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 78/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  by_cases a₆ : r ≤ 78/100
  · exact ⟨Or.inr (towerLevel_slab_outer (not_lt.1 a₅) a₆), fun h => by linarith⟩
  by_cases a₇ : r < 80/100
  · refine (hs (-1) 2 (by norm_num) (not_le.1 a₆) a₇ ?_).elim
    filter_upwards [Ioo_mem_nhds (not_le.1 a₆) a₇] with x ⟨hx, hx'⟩
    simp only [towerLevel]
    rw [sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 62/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 70/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  by_cases a₈ : r ≤ 88/100
  · exact ⟨Or.inl (towerLevel_column_outer (not_lt.1 a₇) a₈),
      fun h => towerLevel_column_outer h a₈⟩
  refine (hs 3 1 (by norm_num) (not_le.1 a₈) h₁ ?_).elim
  filter_upwards [Ioi_mem_nhds (not_le.1 a₈)] with x (hx : 88/100 < x)
  simp only [towerLevel]
  rw [sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
    sliceStep_eq_one (a := 62/100) (by norm_num) (by linarith),
    sliceStep_eq_one (a := 70/100) (by norm_num) (by linarith),
    sliceStep_eq_one (a := 78/100) (by norm_num) (by linarith)]
  ring

variable {r' : ℝ}

/-- The step increases. -/
theorem sliceStep_mono {a b : ℝ} (hab : a < b) (h : r ≤ r') : sliceStep a b r ≤ sliceStep a b r' :=
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- Up to the inner slab the profile increases. -/
theorem towerLevel_mono_inner (h : r ≤ r') (h' : r' ≤ 62/100) : towerLevel r ≤ towerLevel r' := by
  have e : ∀ x ≤ (62/100 : ℝ),
      towerLevel x = -1 + 3 * sliceStep (55/100) (58/100) x := fun x hx => by
    rw [towerLevel, sliceStep_eq_zero (a := 62/100) (by norm_num) hx,
      sliceStep_eq_zero (a := 70/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 78/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  rw [e r (h.trans h'), e r' h']
  linarith [sliceStep_mono (show (55/100 : ℝ) < 58/100 by norm_num) h]

/-- From the inner slab to the middle column the profile decreases. -/
theorem towerLevel_anti_deep (h₀ : 58/100 ≤ r) (h : r ≤ r') (h' : r' ≤ 70/100) :
    towerLevel r' ≤ towerLevel r := by
  have e : ∀ x, (58/100 : ℝ) ≤ x → x ≤ 70/100 →
      towerLevel x = 2 - sliceStep (62/100) (64/100) x := fun x hx hx' => by
    rw [towerLevel, sliceStep_eq_one (a := 55/100) (by norm_num) hx,
      sliceStep_eq_zero (a := 70/100) (by norm_num) hx',
      sliceStep_eq_zero (a := 78/100) (by norm_num) (by linarith),
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  rw [e r h₀ (h.trans h'), e r' (h₀.trans h) h']
  linarith [sliceStep_mono (show (62/100 : ℝ) < 64/100 by norm_num) h]

/-- From the middle column to the outer slab the profile increases. -/
theorem towerLevel_mono_middle (h₀ : 64/100 ≤ r) (h : r ≤ r') (h' : r' ≤ 78/100) :
    towerLevel r ≤ towerLevel r' := by
  have e : ∀ x, (64/100 : ℝ) ≤ x → x ≤ 78/100 →
      towerLevel x = 1 + sliceStep (70/100) (72/100) x := fun x hx hx' => by
    rw [towerLevel, sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 62/100) (by norm_num) hx,
      sliceStep_eq_zero (a := 78/100) (by norm_num) hx',
      sliceStep_eq_zero (a := 88/100) (by norm_num) (by linarith)]
    ring
  rw [e r h₀ (h.trans h'), e r' (h₀.trans h) h']
  linarith [sliceStep_mono (show (70/100 : ℝ) < 72/100 by norm_num) h]

/-- From the outer slab to the outer column the profile decreases. -/
theorem towerLevel_anti_shallow (h₀ : 72/100 ≤ r) (h : r ≤ r') (h' : r' ≤ 88/100) :
    towerLevel r' ≤ towerLevel r := by
  have e : ∀ x, (72/100 : ℝ) ≤ x → x ≤ 88/100 →
      towerLevel x = 2 - sliceStep (78/100) (80/100) x := fun x hx hx' => by
    rw [towerLevel, sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 62/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 70/100) (by norm_num) hx,
      sliceStep_eq_zero (a := 88/100) (by norm_num) hx']
    ring
  rw [e r h₀ (h.trans h'), e r' (h₀.trans h) h']
  linarith [sliceStep_mono (show (78/100 : ℝ) < 80/100 by norm_num) h]

/-- From the outer column on the profile increases. -/
theorem towerLevel_mono_outer (h₀ : 80/100 ≤ r) (h : r ≤ r') : towerLevel r ≤ towerLevel r' := by
  have e : ∀ x, (80/100 : ℝ) ≤ x → towerLevel x = 1 + 3 * sliceStep (88/100) (95/100) x :=
    fun x hx => by
    rw [towerLevel, sliceStep_eq_one (a := 55/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 62/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 70/100) (by norm_num) (by linarith),
      sliceStep_eq_one (a := 78/100) (by norm_num) hx]
    ring
  rw [e r h₀, e r' (h₀.trans h)]
  linarith [sliceStep_mono (show (88/100 : ℝ) < 95/100 by norm_num) h]

/-- From the inner slab on the profile is at least one. -/
theorem one_le_towerLevel (h : 58/100 ≤ r) : 1 ≤ towerLevel r := by
  rcases le_total r (70/100) with h₁ | h₁
  · exact (towerLevel_column_middle (r := 70/100) (by norm_num) le_rfl).ge.trans
      (towerLevel_anti_deep h h₁ le_rfl)
  rcases le_total r (78/100) with h₂ | h₂
  · exact (towerLevel_column_middle (r := 70/100) (by norm_num) le_rfl).ge.trans
      (towerLevel_mono_middle (by norm_num) h₁ h₂)
  rcases le_total r (88/100) with h₃ | h₃
  · exact (towerLevel_column_outer (r := 88/100) (by norm_num) le_rfl).ge.trans
      (towerLevel_anti_shallow (by linarith) h₃ le_rfl)
  · exact (towerLevel_column_outer (r := 88/100) (by norm_num) le_rfl).ge.trans
      (towerLevel_mono_outer (by norm_num) h₃)

variable {e k g h : E4 → ℝ} {u : E4}

/-- Below the radius `0.73` only the first two functions are used. -/
theorem towerMix_deep (hr : r ≤ 73/100) :
    towerMix e k g h r u = blend (sliceStep (65/100) (69/100) r) (e u) (k u) := by
  rw [towerMix, sliceStep_eq_zero (a := 81/100) (by norm_num) (by linarith),
    sliceStep_eq_zero (a := 73/100) (by norm_num) hr, blend_zero, blend_zero]

/-- Between the radii `0.69` and `0.81` only the second and third functions are used. -/
theorem towerMix_middle (h₀ : 69/100 ≤ r) (h₁ : r ≤ 81/100) :
    towerMix e k g h r u = blend (sliceStep (73/100) (77/100) r) (k u) (g u) := by
  rw [towerMix, sliceStep_eq_zero (a := 81/100) (by norm_num) h₁,
    sliceStep_eq_one (a := 65/100) (by norm_num) h₀, blend_zero, blend_one]

/-- Above the radius `0.77` only the last two functions are used. -/
theorem towerMix_shallow (hr : 77/100 ≤ r) :
    towerMix e k g h r u = blend (sliceStep (81/100) (87/100) r) (g u) (h u) := by
  rw [towerMix, sliceStep_eq_one (a := 73/100) (by norm_num) hr, blend_one]

/-- Off the middle of the ball the function is the one in use less the profile. -/
theorem towerFun_eq {y : E4} (hy : 3/10 ≤ ‖y‖) :
    towerFun e k g h y = towerMix e k g h ‖y‖ (sliceDir y) - towerLevel ‖y‖ := by
  rw [towerFun, sliceStep_eq_one (by norm_num) hy, one_mul]

end profile

/-- Two tower domains with the same outer columns and two maps of the directions matching the
slices below them. -/
structure IsTowerPair (δ : ℝ) (e e' k k' g g' h : E4 → ℝ) (χ χ' ψ ψ' : E4 → E4) : Prop where
  /-- The margin is positive. -/
  pos : 0 < δ
  /-- The functions are smooth along the sphere. -/
  contDiff : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, e', k, k', g, g', h], ContDiffAt ℝ ∞ F u
  /-- The values lie between `0` and `4`. -/
  range : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, e', k, k', g, g', h], F u ∈ Ioo (0 : ℝ) 4
  /-- The levels `1` and `2` are regular. -/
  regular : ∀ u, ‖u‖ = 1 → ∀ F ∈ [e, e', k, k', g, g'], F u = 1 ∨ F u = 2 →
    fderiv ℝ (F ∘ sliceDir) u ≠ 0
  /-- The outer column is regular. -/
  regular_top : ∀ u, ‖u‖ = 1 → h u = 1 → fderiv ℝ (h ∘ sliceDir) u ≠ 0
  /-- On the middle column the inner functions and the maps agree. -/
  low : ∀ u, ‖u‖ = 1 → e u < 1 + δ ∨ k u < 1 + δ → e u = k u ∧ χ u = ψ u
  /-- The same on the other side. -/
  low' : ∀ u, ‖u‖ = 1 → e' u < 1 + δ ∨ k' u < 1 + δ → e' u = k' u ∧ χ' u = ψ' u
  /-- Near the boundary of the outer slab the two functions of it agree. -/
  mid : ∀ u, ‖u‖ = 1 →
    g u = k u ∨ (g u ≤ 2 - δ ∧ k u ≤ 2 - δ) ∨ (2 + δ ≤ g u ∧ 2 + δ ≤ k u)
  /-- The same on the other side. -/
  mid' : ∀ u, ‖u‖ = 1 →
    g' u = k' u ∨ (g' u ≤ 2 - δ ∧ k' u ≤ 2 - δ) ∨ (2 + δ ≤ g' u ∧ 2 + δ ≤ k' u)
  /-- On the outer column nothing moves. -/
  top : ∀ u, ‖u‖ = 1 → g u < 1 + δ ∨ g' u < 1 + δ ∨ h u < 1 + δ →
    g u = h u ∧ g' u = h u ∧ ψ u = u ∧ ψ' u = u
  /-- The inner map carries the one function to the other. -/
  map : ∀ u, ‖u‖ = 1 → e u < 2 + δ →
    ‖χ u‖ = 1 ∧ e' (χ u) = e u ∧ χ' (χ u) = u ∧ ContDiffAt ℝ ∞ χ u
  /-- Its inverse carries back. -/
  map' : ∀ u, ‖u‖ = 1 → e' u < 2 + δ →
    ‖χ' u‖ = 1 ∧ e (χ' u) = e' u ∧ χ (χ' u) = u ∧ ContDiffAt ℝ ∞ χ' u
  /-- The outer map carries both functions of the outer slab. -/
  map_mid : ∀ u, ‖u‖ = 1 → g u < 2 + δ ∨ k u < 2 + δ →
    ‖ψ u‖ = 1 ∧ g' (ψ u) = g u ∧ k' (ψ u) = k u ∧ ψ' (ψ u) = u ∧ ContDiffAt ℝ ∞ ψ u
  /-- Its inverse carries back. -/
  map_mid' : ∀ u, ‖u‖ = 1 → g' u < 2 + δ ∨ k' u < 2 + δ →
    ‖ψ' u‖ = 1 ∧ g (ψ' u) = g' u ∧ k (ψ' u) = k' u ∧ ψ (ψ' u) = u ∧ ContDiffAt ℝ ∞ ψ' u

/-- The map of the ball that moves the spheres inside the radius `0.66` by the inner map and
those inside `0.84` by the outer one. -/
def towerMap (χ ψ : E4 → E4) (y : E4) : E4 :=
  if ‖y‖ < 66/100 then ‖y‖ • χ (sliceDir y)
  else if ‖y‖ < 84/100 then ‖y‖ • ψ (sliceDir y) else y

namespace IsTowerPair

variable {δ : ℝ} {e e' k k' g g' h : E4 → ℝ} {χ χ' ψ ψ' : E4 → E4}

/-- The conditions are symmetric. -/
theorem symm (H : IsTowerPair δ e e' k k' g g' h χ χ' ψ ψ') :
    IsTowerPair δ e' e k' k g' g h χ' χ ψ' ψ where
  pos := H.pos
  contDiff u hu F hF := H.contDiff u hu F (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; tauto)
  range u hu F hF := H.range u hu F (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; tauto)
  regular u hu F hF := H.regular u hu F (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF ⊢; tauto)
  regular_top := H.regular_top
  low := H.low'
  low' := H.low
  mid := H.mid'
  mid' := H.mid
  top u hu hd := by
    obtain ⟨a, b, c, d⟩ := H.top u hu (by tauto)
    exact ⟨b, a, d, c⟩
  map := H.map'
  map' := H.map
  map_mid := H.map_mid'
  map_mid' := H.map_mid

variable (H : IsTowerPair δ e e' k k' g g' h χ χ' ψ ψ')

include H in
/-- A mean of the inner functions is at least `1` exactly where the middle column is absent. -/
theorem one_le_blend_inner_iff {u : E4} (hu : ‖u‖ = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 ≤ blend t (e u) (k u) ↔ 1 ≤ k u := by
  have hp := H.pos
  constructor
  · intro hb
    by_contra hk
    rw [(H.low u hu (Or.inr (by linarith [not_le.1 hk]))).1, blend_self] at hb
    exact hk hb
  · intro hk
    refine le_blend_of_le ht₀ ht₁ ?_ hk
    rcases lt_or_ge (e u) (1 + δ) with he | he
    · rw [(H.low u hu (Or.inl he)).1]; exact hk
    · linarith

include H in
/-- A mean of the outer functions is at least `1` exactly where the outer column is absent. -/
theorem one_le_blend_outer_iff {u : E4} (hu : ‖u‖ = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 ≤ blend t (g u) (h u) ↔ 1 ≤ h u := by
  have hp := H.pos
  constructor
  · intro hb
    by_contra hh
    rw [(H.top u hu (Or.inr (Or.inr (by linarith [not_le.1 hh])))).1, blend_self] at hb
    exact hh hb
  · intro hh
    refine le_blend_of_le ht₀ ht₁ ?_ hh
    rcases lt_or_ge (g u) (1 + δ) with hg | hg
    · rw [(H.top u hu (Or.inl hg)).1]; exact hh
    · linarith

include H in
/-- A mean of the functions of the outer slab is at least `2` exactly off the slab, where both
functions are. -/
theorem two_le_blend_middle_iff {u : E4} (hu : ‖u‖ = 1) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (2 ≤ blend t (k u) (g u) ↔ 2 ≤ g u) ∧ (2 ≤ g u ↔ 2 ≤ k u) := by
  have hp := H.pos
  rcases H.mid u hu with he | ⟨a, b⟩ | ⟨a, b⟩
  · rw [he, blend_self]; exact ⟨Iff.rfl, Iff.rfl⟩
  · refine ⟨⟨fun hb => ?_, fun hg => by linarith⟩, ⟨fun hg => by linarith, fun hk => by linarith⟩⟩
    linarith [blend_le_of_le ht₀ ht₁ b a]
  · exact ⟨⟨fun _ => by linarith, fun _ => le_blend_of_le ht₀ ht₁ (by linarith) (by linarith)⟩,
      ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

include H in
/-- In the middle of the ball the function is positive. -/
theorem towerFun_inner {y : E4} (hy : ‖y‖ ≤ 55/100) : 0 < towerFun e k g h y := by
  rw [towerFun, towerLevel_inner hy]
  rcases eq_or_ne y 0 with rfl | h0
  · rw [sliceStep_eq_zero (by norm_num) (by simp)]
    norm_num
  · rw [towerMix_deep (by linarith)]
    have hu := norm_sliceDir h0
    have h2 := le_blend_of_le (sliceStep_nonneg (65/100) (69/100) ‖y‖)
      (sliceStep_le_one (65/100) (69/100) ‖y‖) (H.range _ hu e (by simp)).1.le
      (H.range _ hu k (by simp)).1.le
    linarith [mul_nonneg (sliceStep_nonneg (1/5) (3/10) ‖y‖) h2]

include H in
/-- Near the sphere the function is negative. -/
theorem towerFun_outer {y : E4} (hy : 95/100 ≤ ‖y‖) : towerFun e k g h y < 0 := by
  have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [towerFun_eq (by linarith), towerLevel_outer hy, towerMix_shallow (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), blend_one]
  linarith [(H.range _ (norm_sliceDir h0) h (by simp)).2]

include H in
/-- In the middle column the outside is where the inner functions agree. -/
theorem column_middle {y : E4} (h₀ : 64/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 70/100)
    (hy : towerFun e k g h y < δ) :
    e (sliceDir y) = k (sliceDir y) ∧ k (sliceDir y) < 1 + δ ∧ χ (sliceDir y) = ψ (sliceDir y) ∧
      towerFun e k g h y = k (sliceDir y) - towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rw [towerFun_eq (by linarith), towerMix_deep (by linarith)] at hy ⊢
  rw [towerLevel_column_middle h₀ h₁] at hy
  obtain ⟨he, hm⟩ := H.low _ hu (lt_or_lt_of_blend_lt (sliceStep_nonneg _ _ _)
    (sliceStep_le_one _ _ _) (show blend _ _ _ < 1 + δ by linarith))
  rw [he, blend_self] at hy ⊢
  exact ⟨rfl, by linarith, hm, rfl⟩

include H in
/-- In the outer column the outside is where the outer functions agree and nothing moves. -/
theorem column_outer {y : E4} (h₀ : 80/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 88/100)
    (hy : towerFun e k g h y < δ) :
    g (sliceDir y) = h (sliceDir y) ∧ g' (sliceDir y) = h (sliceDir y) ∧
      ψ (sliceDir y) = sliceDir y ∧ h (sliceDir y) < 1 + δ ∧
      towerFun e k g h y = h (sliceDir y) - towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rw [towerFun_eq (by linarith), towerMix_shallow (by linarith)] at hy ⊢
  rw [towerLevel_column_outer h₀ h₁] at hy
  obtain ⟨hg, hg', hm, -⟩ := H.top _ hu ((lt_or_lt_of_blend_lt (sliceStep_nonneg _ _ _)
    (sliceStep_le_one _ _ _) (show blend _ _ _ < 1 + δ by linarith)).imp id Or.inr)
  rw [hg, blend_self] at hy ⊢
  exact ⟨rfl, hg', hm, by linarith, rfl⟩

include H in
/-- Near the boundary of the outer slab its two functions are one. -/
theorem slab_outer {y : E4} (h₀ : 72/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 78/100)
    (hy : |towerFun e k g h y| < δ) :
    towerFun e k g h y = k (sliceDir y) - towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rw [towerFun_eq (by linarith), towerMix_middle (by linarith) (by linarith)] at hy ⊢
  rw [towerLevel_slab_outer h₀ h₁] at hy
  obtain ⟨hy₀, hy₁⟩ := abs_lt.1 hy
  rcases H.mid _ hu with he | ⟨a, b⟩ | ⟨a, b⟩
  · rw [he, blend_self]
  · linarith [blend_le_of_le (sliceStep_nonneg (73/100) (77/100) ‖y‖)
      (sliceStep_le_one (73/100) (77/100) ‖y‖) b a]
  · linarith [le_blend_of_le (sliceStep_nonneg (73/100) (77/100) ‖y‖)
      (sliceStep_le_one (73/100) (77/100) ‖y‖) b a]

include H in
/-- The function is smooth. -/
theorem contDiff_towerFun : ContDiff ℝ ∞ (towerFun e k g h) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | h0
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E4) (show (0 : ℝ) < 1/5 by norm_num)] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [towerFun, sliceStep_eq_zero (by norm_num) hz.le, towerLevel_inner (by linarith)]
    norm_num
  · have hs : ∀ a b, ContDiffAt ℝ ∞ (fun z : E4 => sliceStep a b ‖z‖) y := fun a b =>
      contDiff_sliceStep.contDiffAt.comp y (contDiffAt_norm ℝ h0)
    have hF : ∀ F ∈ [e, e', k, k', g, g', h], ContDiffAt ℝ ∞ (fun z => F (sliceDir z)) y :=
      fun F hF => (H.contDiff _ (norm_sliceDir h0) F hF).comp y (contDiffAt_sliceDir h0)
    have hb : ∀ {t a b : E4 → ℝ}, ContDiffAt ℝ ∞ t y → ContDiffAt ℝ ∞ a y → ContDiffAt ℝ ∞ b y →
        ContDiffAt ℝ ∞ (fun z => blend (t z) (a z) (b z)) y := fun ht ha hb =>
      ((contDiffAt_const.sub ht).mul ha).add (ht.mul hb)
    exact ((hs _ _).mul (hb (hs _ _) (hb (hs _ _) (hb (hs _ _) (hF e (by simp)) (hF k (by simp)))
      (hF g (by simp))) (hF h (by simp)))).sub
      (contDiff_towerLevel.contDiffAt.comp y (contDiffAt_norm ℝ h0))

include H in
/-- **The tower domain is regular.** -/
theorem fderiv_towerFun_ne_zero {y : E4} (hy : towerFun e k g h y = 0) :
    fderiv ℝ (towerFun e k g h) y ≠ 0 := by
  have h0 : 55/100 < ‖y‖ := lt_of_not_ge fun h' => (H.towerFun_inner h').ne' hy
  have h1 : ‖y‖ < 95/100 := lt_of_not_ge fun h' => (H.towerFun_outer h').ne hy
  have hne : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu := norm_sliceDir hne
  have hnear : ∀ᶠ z in 𝓝 y, |towerFun e k g h z| < δ :=
    H.contDiff_towerFun.continuous.abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |towerFun e k g h y| < δ by rw [hy, abs_zero]; exact H.pos))
  have hn : ∀ {a b : ℝ}, a < ‖y‖ → ‖y‖ < b → ∀ᶠ z in 𝓝 y, ‖z‖ ∈ Ioo a b := fun ha hb =>
    continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha hb)
  have hc : DifferentiableAt ℝ towerLevel ‖y‖ := contDiff_towerLevel.differentiable (by simp) _
  -- the function in use near the point
  have key : ∀ F ∈ [e, e', k, k', g, g', h],
      (towerFun e k g h =ᶠ[𝓝 y] fun z => F (sliceDir z) - towerLevel ‖z‖) →
      ((F (sliceDir y) = 1 ∨ F (sliceDir y) = 2) → (80/100 ≤ ‖y‖ → F (sliceDir y) = 1) →
        fderiv ℝ (F ∘ sliceDir) (sliceDir y) ≠ 0) →
      fderiv ℝ (towerFun e k g h) y ≠ 0 := fun F hF he hreg => by
    rw [he.fderiv_eq]
    refine fderiv_radial_ne_zero hne (H.contDiff _ hu F hF) hc fun hd => ?_
    have hv : F (sliceDir y) = towerLevel ‖y‖ := by linarith [he.eq_of_nhds]
    obtain ⟨h3, h4⟩ := towerLevel_of_deriv_eq_zero h0 h1 hd
    exact hreg (by rw [hv]; exact h3) fun h' => by rw [hv]; exact h4 h'
  by_cases b₁ : ‖y‖ < 65/100
  · refine key e (by simp) ?_ fun h' _ => H.regular _ hu e (by simp) h'
    filter_upwards [hn (show 3/10 < ‖y‖ by linarith) b₁] with z hz
    rw [towerFun_eq hz.1.le, towerMix_deep (by linarith [hz.2]),
      sliceStep_eq_zero (by norm_num) hz.2.le, blend_zero]
  by_cases b₂ : ‖y‖ < 81/100
  · by_cases b₃ : ‖y‖ ≤ 77/100
    · refine key k (by simp) ?_ fun h' _ => H.regular _ hu k (by simp) h'
      by_cases b₄ : ‖y‖ ≤ 69/100
      · filter_upwards [hn (show 64/100 < ‖y‖ by linarith) (show ‖y‖ < 70/100 by linarith),
          hnear] with z hz hz'
        exact (H.column_middle hz.1.le hz.2.le (abs_lt.1 hz').2).2.2.2
      by_cases b₅ : ‖y‖ < 73/100
      · filter_upwards [hn (not_le.1 b₄) b₅] with z hz
        rw [towerFun_eq (by linarith [hz.1]), towerMix_middle hz.1.le (by linarith [hz.2]),
          sliceStep_eq_zero (by norm_num) hz.2.le, blend_zero]
      · filter_upwards [hn (show 72/100 < ‖y‖ by linarith) (show ‖y‖ < 78/100 by linarith),
          hnear] with z hz hz'
        exact H.slab_outer hz.1.le hz.2.le hz'
    · refine key g (by simp) ?_ fun h' _ => H.regular _ hu g (by simp) h'
      filter_upwards [hn (not_le.1 b₃) b₂] with z hz
      rw [towerFun_eq (by linarith [hz.1]), towerMix_shallow hz.1.le,
        sliceStep_eq_zero (by norm_num) hz.2.le, blend_zero]
  · refine key h (by simp) ?_ fun _ h' => H.regular_top _ hu (h' (by linarith))
    by_cases b₆ : ‖y‖ ≤ 87/100
    · filter_upwards [hn (show 80/100 < ‖y‖ by linarith) (show ‖y‖ < 88/100 by linarith), hnear]
        with z hz hz'
      exact (H.column_outer hz.1.le hz.2.le (abs_lt.1 hz').2).2.2.2.2
    · filter_upwards [hn (not_le.1 b₆) (show ‖y‖ < 2 by linarith)] with z hz
      rw [towerFun_eq (by linarith [hz.1]), towerMix_shallow (by linarith [hz.1]),
        sliceStep_eq_one (by norm_num) hz.1.le, blend_one]

include H in
/-- Outside the domain and below the radius `0.66` the direction is where the inner map is
defined. -/
theorem lt_two_of_nonpos_deep {y : E4} (hy : towerFun e k g h y ≤ 0) (h₁ : ‖y‖ ≤ 66/100) :
    y ≠ 0 ∧ e (sliceDir y) < 2 + δ := by
  have h₀ : 55/100 < ‖y‖ := lt_of_not_ge fun h' => not_le.2 (H.towerFun_inner h') hy
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  by_cases hc : ‖y‖ ≤ 65/100
  · rw [towerFun_eq (by linarith), towerMix_deep (by linarith),
      sliceStep_eq_zero (by norm_num) hc, blend_zero] at hy
    linarith [towerLevel_le_two (r := ‖y‖) (by linarith), H.pos]
  · obtain ⟨he, hk, -⟩ := H.column_middle (by linarith) (by linarith)
      (hy.trans_lt H.pos : towerFun e k g h y < δ)
    linarith

include H in
/-- Outside the domain and between the radii `0.64` and `0.88` the direction is where the outer
map is defined. -/
theorem lt_two_of_nonpos_middle {y : E4} (hy : towerFun e k g h y ≤ 0) (h₀ : 64/100 ≤ ‖y‖)
    (h₁ : ‖y‖ ≤ 88/100) : g (sliceDir y) < 2 + δ ∨ k (sliceDir y) < 2 + δ := by
  have hp := H.pos
  have hlt : towerFun e k g h y < δ := hy.trans_lt hp
  by_cases b₁ : ‖y‖ ≤ 70/100
  · exact Or.inr (by linarith [(H.column_middle h₀ b₁ hlt).2.1])
  by_cases b₂ : ‖y‖ ≤ 81/100
  · rw [towerFun_eq (by linarith), towerMix_middle (by linarith) b₂] at hy
    exact (lt_or_lt_of_blend_lt (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)
      (show blend _ _ _ < 2 + δ by linarith [towerLevel_le_two (r := ‖y‖) (by linarith)])).symm
  · obtain ⟨hg, -, -, hh, -⟩ := H.column_outer (by linarith) h₁ hlt
    exact Or.inl (by linarith)

/-- A radial move has the radius of the point and the moved direction. -/
theorem radial_move {y : E4} (hy : y ≠ 0) {v : E4} (hv : ‖v‖ = 1) :
    ‖‖y‖ • v‖ = ‖y‖ ∧ sliceDir (‖y‖ • v) = v :=
  ⟨by rw [norm_smul, norm_norm, hv, mul_one],
    by rw [sliceDir_smul (norm_pos_iff.2 hy), sliceDir_of_norm hv]⟩

/-- A point is its radius times its direction. -/
theorem norm_smul_sliceDir_self {y : E4} (hy : y ≠ 0) : ‖y‖ • sliceDir y = y := by
  rw [sliceDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

include H in
/-- The map is smooth at the points outside the domain. -/
theorem contDiffAt_towerMap {y : E4} (hy : towerFun e k g h y ≤ 0) :
    ContDiffAt ℝ ∞ (towerMap χ ψ) y := by
  have h₀ : 55/100 < ‖y‖ := lt_of_not_ge fun h' => not_le.2 (H.towerFun_inner h') hy
  have hne : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu := norm_sliceDir hne
  have hnear : ∀ᶠ z in 𝓝 y, towerFun e k g h z < δ :=
    H.contDiff_towerFun.continuous.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (hy.trans_lt H.pos))
  have hrad : ∀ {m : E4 → E4}, ContDiffAt ℝ ∞ m (sliceDir y) →
      ContDiffAt ℝ ∞ (fun z => ‖z‖ • m (sliceDir z)) y := fun hm =>
    (contDiffAt_norm ℝ (n := ∞) hne).smul (hm.comp y (contDiffAt_sliceDir hne))
  by_cases b₁ : ‖y‖ < 66/100
  · refine (hrad (H.map _ hu (H.lt_two_of_nonpos_deep hy b₁.le).2).2.2.2).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds b₁)]
      with z (hz : ‖z‖ < 66/100)
    exact if_pos hz
  by_cases b₂ : ‖y‖ < 84/100
  · refine (hrad (H.map_mid _ hu (H.lt_two_of_nonpos_middle hy (by linarith)
      (by linarith))).2.2.2.2).congr_of_eventuallyEq ?_
    filter_upwards [hnear, continuous_norm.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show 64/100 < ‖y‖ by linarith) b₂)] with z hz hz'
    show towerMap χ ψ z = ‖z‖ • ψ (sliceDir z)
    unfold towerMap
    split_ifs with c₁ c₂
    · rw [(H.column_middle hz'.1.le (by linarith) hz).2.2.1]
    · rfl
    · exact absurd hz'.2 c₂
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hnear, continuous_norm.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (show 80/100 < ‖y‖ by linarith))] with z hz (hz' : 80/100 < ‖z‖)
    show towerMap χ ψ z = z
    unfold towerMap
    split_ifs with c₁ c₂
    · exact absurd c₁ (by linarith)
    · rw [(H.column_outer hz'.le (by linarith) hz).2.2.1,
        norm_smul_sliceDir_self (norm_pos_iff.1 (by linarith))]
    · rfl

include H in
/-- The map keeps the radius, carries the one function to the other and is undone by the
inverse. -/
theorem towerMap_spec {y : E4} (hy : towerFun e k g h y ≤ 0) :
    ‖towerMap χ ψ y‖ = ‖y‖ ∧ towerFun e' k' g' h (towerMap χ ψ y) = towerFun e k g h y ∧
      towerMap χ' ψ' (towerMap χ ψ y) = y := by
  have h₀ : 55/100 < ‖y‖ := lt_of_not_ge fun h' => not_le.2 (H.towerFun_inner h') hy
  have hne : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hu := norm_sliceDir hne
  have hlt : towerFun e k g h y < δ := hy.trans_lt H.pos
  by_cases b₁ : ‖y‖ < 66/100
  · obtain ⟨hn, he, hi, -⟩ := H.map _ hu (H.lt_two_of_nonpos_deep hy b₁.le).2
    obtain ⟨r₁, r₂⟩ := radial_move hne hn
    rw [show towerMap χ ψ y = ‖y‖ • χ (sliceDir y) from if_pos b₁]
    refine ⟨r₁, ?_, ?_⟩
    · rw [towerFun_eq (by rw [r₁]; linarith), towerFun_eq (by linarith), r₁, r₂,
        towerMix_deep (by linarith), towerMix_deep (by linarith)]
      by_cases c : ‖y‖ ≤ 65/100
      · rw [sliceStep_eq_zero (by norm_num) c, blend_zero, blend_zero, he]
      · obtain ⟨hek, hk, hm, -⟩ := H.column_middle (by linarith) (by linarith) hlt
        have hmid := H.map_mid _ hu (Or.inr (show k (sliceDir y) < 2 + δ by linarith))
        rw [he, hm, hmid.2.2.1, hek]
    · rw [towerMap, if_pos (by rw [r₁]; exact b₁), r₁, r₂, hi, norm_smul_sliceDir_self hne]
  by_cases b₂ : ‖y‖ < 84/100
  · obtain ⟨hn, hg, hk, hi, -⟩ :=
      H.map_mid _ hu (H.lt_two_of_nonpos_middle hy (by linarith) (by linarith))
    obtain ⟨r₁, r₂⟩ := radial_move hne hn
    rw [show towerMap χ ψ y = ‖y‖ • ψ (sliceDir y) from by rw [towerMap, if_neg b₁, if_pos b₂]]
    refine ⟨r₁, ?_, ?_⟩
    · rw [towerFun_eq (by rw [r₁]; linarith), towerFun_eq (by linarith), r₁, r₂]
      by_cases c₁ : ‖y‖ ≤ 69/100
      · rw [towerMix_deep (by linarith), towerMix_deep (by linarith)]
        obtain ⟨hek, hk', hm, -⟩ := H.column_middle (by linarith) (by linarith) hlt
        have he := (H.map _ hu (show e (sliceDir y) < 2 + δ by linarith)).2.1
        rw [hm] at he
        rw [he, hk, hek]
      by_cases c₂ : ‖y‖ ≤ 81/100
      · rw [towerMix_middle (by linarith) c₂, towerMix_middle (by linarith) c₂, hk, hg]
      · obtain ⟨hgh, hgh', hm, -⟩ := H.column_outer (by linarith) (by linarith) hlt
        rw [towerMix_shallow (by linarith), towerMix_shallow (by linarith), hg, hm, hgh]
    · rw [towerMap, if_neg (by rw [r₁]; exact b₁), if_pos (by rw [r₁]; exact b₂), r₁, r₂, hi,
        norm_smul_sliceDir_self hne]
  · have hm : ∀ a b : E4 → E4, towerMap a b y = y := fun a b => by
      rw [towerMap, if_neg b₁, if_neg b₂]
    rw [hm]
    refine ⟨rfl, ?_, hm _ _⟩
    rw [towerFun_eq (by linarith), towerFun_eq (by linarith), towerMix_shallow (by linarith),
      towerMix_shallow (by linarith)]
    by_cases c : ‖y‖ ≤ 87/100
    · obtain ⟨hgh, hgh', -⟩ := H.column_outer (by linarith) (by linarith) hlt
      rw [hgh, hgh']
    · rw [sliceStep_eq_one (by norm_num) (not_le.1 c).le, blend_one, blend_one]

include H in
/-- The domain lies in the open ball. -/
theorem setOf_towerFun_subset : {y | 0 ≤ towerFun e k g h y} ⊆ ball 0 1 := fun y hy =>
  mem_ball_zero_iff.2 (lt_of_not_ge fun h' => not_lt.2 hy (H.towerFun_outer (by linarith)))

include H in
/-- **Surfaces matched slice by slice are topologically isotopic rel boundary**, when the two
tower domains are simply connected, without second homology, and bounded by homology spheres. -/
theorem topologicallyIsotopicRelBoundary
    [SimplyConnectedSpace {y | 0 ≤ towerFun e k g h y}]
    [Subsingleton (H₂ {y | 0 ≤ towerFun e k g h y})]
    [SimplyConnectedSpace {y | 0 ≤ towerFun e' k' g' h y}]
    [Subsingleton (H₂ {y | 0 ≤ towerFun e' k' g' h y})]
    [ConnectedSpace {y | towerFun e k g h y = 0}] [ConnectedSpace {y | towerFun e' k' g' h y = 0}]
    (hM : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {y | towerFun e k g h y = 0})))
    (hN : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of {y | towerFun e' k' g' h y = 0})))
    {S : Set E4} (hS : S ⊆ closedBall 0 1 ∩ {y | towerFun e k g h y ≤ 0}) :
    Knot.TopologicallyIsotopicRelBoundary S (towerMap χ ψ '' S) := by
  refine topologicallyIsotopicRelBoundary_of_domains H.contDiff_towerFun H.symm.contDiff_towerFun
    (fun _ => H.fderiv_towerFun_ne_zero) (fun _ => H.symm.fderiv_towerFun_ne_zero)
    H.setOf_towerFun_subset H.symm.setOf_towerFun_subset hM hN (Φ := towerMap χ ψ)
    (Ψ := towerMap χ' ψ') (fun y hy => (H.contDiffAt_towerMap hy.2).continuousAt.continuousWithinAt)
    (fun y hy => (H.symm.contDiffAt_towerMap hy.2).continuousAt.continuousWithinAt)
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => (H.towerMap_spec hy.2).2.2)
    (fun y hy => (H.symm.towerMap_spec hy.2).2.2)
    (fun y hy => ⟨(H.towerMap_spec hy.le).2.1.trans hy, H.contDiffAt_towerMap hy.le⟩)
    (fun y hy => ⟨(H.symm.towerMap_spec hy.le).2.1.trans hy, H.symm.contDiffAt_towerMap hy.le⟩)
    (fun y hy => by
      rw [towerMap, mem_sphere_zero_iff_norm.1 hy, if_neg (by norm_num), if_neg (by norm_num)]) hS
  · obtain ⟨a, b, -⟩ := H.towerMap_spec hy.2
    exact ⟨mem_closedBall_zero_iff.2 (a.trans_le (mem_closedBall_zero_iff.1 hy.1)),
      b.trans_le hy.2⟩
  · obtain ⟨a, b, -⟩ := H.symm.towerMap_spec hy.2
    exact ⟨mem_closedBall_zero_iff.2 (a.trans_le (mem_closedBall_zero_iff.1 hy.1)),
      b.trans_le hy.2⟩

end IsTowerPair

end FarFloer.HaydenSundberg

end
