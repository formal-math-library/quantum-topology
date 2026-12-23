/-
The radial picture: an annulus with radial strands.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.RegionRadial

/-!
# The radial picture

The annulus between the circles of radius `1 / 2` and `1`, with radial strands at the marked points,
is a picture of the radial planar arc diagram.

## Main definitions and results

* `RefinedNotions.radialPicture`: the picture.
* `RefinedNotions.shows_radialPicture`: the planar arc diagram of the picture.
-/

open Set Metric BarNatan CylinderCobordism
open scoped Topology Real ContDiff

noncomputable section

namespace RefinedNotions

/-! ### Polar coordinates from the marked points -/

/-- The point at the distance `x.1` from `0` whose direction is that of the marked point `j`, turned
counterclockwise by `x.2`. -/
def polarPoint (k : ℕ) (j : Fin k) (x : ℝ × ℝ) : ℂ :=
  x.1 * markedPoint k j * Complex.exp (x.2 * Complex.I)

theorem continuous_polarPoint (k : ℕ) (j : Fin k) : Continuous (polarPoint k j) := by
  unfold polarPoint
  fun_prop

theorem polarPoint_eq (k : ℕ) (j : Fin k) (x : ℝ × ℝ) : polarPoint k j x =
    x.1 * Complex.exp (((((2 * j + 1) / k - 1) * π + x.2 : ℝ) : ℂ) * Complex.I) := by
  rw [polarPoint, markedPoint, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

theorem norm_polarPoint {k : ℕ} (j : Fin k) {x : ℝ × ℝ} (hx : 0 ≤ x.1) :
    ‖polarPoint k j x‖ = x.1 := by
  rw [polarPoint_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hx]

theorem polarPoint_zero {k : ℕ} (j : Fin k) (r : ℝ) :
    polarPoint k j (r, 0) = r * markedPoint k j := by
  simp [polarPoint]

/-- The coordinates of a point are unique. -/
theorem eq_of_polarPoint_eq {k : ℕ} {i j : Fin k} {x y : ℝ × ℝ} (hx : 0 < x.1) (hy : 0 < y.1)
    (hx' : x.2 ∈ Ico 0 (2 * π / k)) (hy' : y.2 ∈ Ico 0 (2 * π / k))
    (h : polarPoint k i x = polarPoint k j y) : i = j ∧ x = y := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 i.pos
  have hπ := Real.pi_pos
  have h1 : x.1 = y.1 := by
    rw [← norm_polarPoint i hx.le, h, norm_polarPoint j hy.le]
  have h2 := h
  rw [polarPoint_eq, polarPoint_eq, h1] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hy.ne') h2)
  have h3 : ((2 * i + 1) / k - 1) * π + x.2 = ((2 * j + 1) / k - 1) * π + y.2 + n * (2 * π) := by
    have : ((((2 * i + 1) / k - 1) * π + x.2 : ℝ) : ℂ) =
        ((((2 * j + 1) / k - 1) * π + y.2 + n * (2 * π) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
      push_cast
      ring
    exact_mod_cast this
  have h4 : ((i : ℝ) - j - n * k) * (2 * π / k) = y.2 - x.2 := by
    field_simp at h3 ⊢
    linarith
  have hw : 0 < 2 * π / k := by positivity
  have h5 : |(i : ℝ) - j - n * k| < 1 := by
    rw [abs_lt]
    constructor <;> by_contra h' <;> nlinarith [hx'.1, hx'.2, hy'.1, hy'.2]
  have h6 : (i : ℤ) - j - n * k = 0 := by
    have : |((i : ℤ) - j - n * k : ℤ)| < 1 := by exact_mod_cast h5
    exact Int.abs_lt_one_iff.1 this
  have h7 : n = 0 := by
    have hi := i.2
    have hj := j.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · nlinarith
    · nlinarith
  subst h7
  have hij : i = j := Fin.ext (by omega)
  subst hij
  refine ⟨rfl, Prod.ext h1 ?_⟩
  simp at h4
  linarith

/-- Every point has coordinates. -/
theorem exists_polarPoint_eq {k : ℕ} (hk : k ≠ 0) (z : ℂ) :
    ∃ (j : Fin k), ∃ θ ∈ Ico 0 (2 * π / k), polarPoint k j (‖z‖, θ) = z := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hπ := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  set y := (z.arg / π + 1) * k / 2 - 1 / 2 with hy
  have hy1 : -1 ≤ y := by
    have : 0 ≤ z.arg / π + 1 := by
      rw [← neg_le_iff_add_nonneg, le_div_iff₀ hπ]
      linarith
    have : 0 ≤ (z.arg / π + 1) * k / 2 := by positivity
    linarith
  have hy2 : y < k := by
    have : z.arg / π ≤ 1 := (div_le_one hπ).2 h2
    nlinarith
  have hfl := Int.floor_le y
  have hfl' := Int.lt_floor_add_one y
  have hm1 : -1 ≤ ⌊y⌋ := Int.le_floor.2 (by exact_mod_cast hy1)
  have hm2 : ⌊y⌋ < k := Int.floor_lt.2 (by exact_mod_cast hy2)
  have hθ : (y - ⌊y⌋) * (2 * π / k) ∈ Ico 0 (2 * π / k) := by
    have hw : 0 < 2 * π / k := by positivity
    exact ⟨mul_nonneg (by linarith) hw.le, by nlinarith⟩
  have key : ∀ (j : Fin k) (n : ℤ), ((j : ℕ) : ℤ) = ⌊y⌋ + n * k →
      polarPoint k j (‖z‖, (y - ⌊y⌋) * (2 * π / k)) = z := fun j n hj => by
    have h3 : ((j : ℕ) : ℝ) = ⌊y⌋ + n * k := by exact_mod_cast hj
    have h4 : ((2 * (j : ℕ) + 1) / k - 1) * π + (y - ⌊y⌋) * (2 * π / k) =
        z.arg + n * (2 * π) := by
      rw [h3, hy]
      field_simp
      ring
    rw [polarPoint_eq, h4]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    push_cast
    ring
  rcases hm1.eq_or_lt with h | h
  · exact ⟨⟨k - 1, by omega⟩, _, hθ, key _ 1 (by push_cast; omega)⟩
  · exact ⟨⟨⌊y⌋.toNat, by omega⟩, _, hθ, key _ 0 (by simp; omega)⟩

/-- The sector after a marked point ends at the next marked point. -/
theorem polarPoint_finRotate {k : ℕ} (j : Fin k) (r θ : ℝ) :
    polarPoint k (finRotate k j) (r, θ) = polarPoint k j (r, 2 * π / k + θ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  rw [polarPoint_eq, polarPoint_eq]
  congr 1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ((finRotate k j : ℕ) : ℤ) = j + 1 + n * k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := j.pos; omega⟩
    rcases eq_or_ne j (Fin.last m) with rfl | h
    · exact ⟨-1, by rw [finRotate_last]; simp⟩
    · exact ⟨0, by rw [coe_finRotate_of_ne_last h]; simp⟩
  have h3 : ((finRotate k j : ℕ) : ℝ) = j + 1 + n * k := by exact_mod_cast hn
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  rw [h3]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp
  ring

/-! ### Rays and sectors of the annulus -/

/-- The components of a set that consists of finitely many disjoint connected pieces, each of them
closed in the set. -/
theorem connectedComponentIn_eq_inter {κ : Type*} [Finite κ] {X : Set ℂ} {K : κ → Set ℂ}
    (hK : ∀ i, IsClosed (K i)) (hc : ∀ i, IsPreconnected (X ∩ K i)) (hX : X ⊆ ⋃ i, K i)
    (hd : ∀ i j, i ≠ j → Disjoint (X ∩ K i) (K j)) {i : κ} {z : ℂ} (hz : z ∈ X ∩ K i) :
    connectedComponentIn X z = X ∩ K i := by
  refine Subset.antisymm (fun w hw => ⟨connectedComponentIn_subset X z hw, ?_⟩)
    ((hc i).subset_connectedComponentIn hz inter_subset_left)
  by_contra hwi
  have hcl : IsClosed (⋃ j : {j // j ≠ i}, K j) := isClosed_iUnion_of_finite fun j => hK j
  have hmem : ∀ v ∈ X, v ∉ K i → v ∈ ⋃ j : {j // j ≠ i}, K j := fun v hv hvi => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hX hv)
    exact mem_iUnion.2 ⟨⟨j, fun h => hvi (h ▸ hj)⟩, hj⟩
  obtain ⟨v, hv, hvi, hv'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := X) (x := z)) (K i) _ (hK i) hcl
    (fun v hv => or_iff_not_imp_left.2 (hmem v (connectedComponentIn_subset X z hv)))
    ⟨z, mem_connectedComponentIn hz.1, hz.2⟩
    ⟨w, hw, hmem w (connectedComponentIn_subset X z hw) hwi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hv'
  exact disjoint_left.1 (hd i j j.2.symm) ⟨connectedComponentIn_subset X z hv, hvi⟩ hj

/-- The radial strand at the marked point `j`. -/
def ray (k : ℕ) (j : Fin k) : Set ℂ :=
  (fun r : ℝ => polarPoint k j (r, 0)) '' Icc (1 / 2) 1

/-- The radial strands. -/
def rays (k : ℕ) : Set ℂ :=
  ⋃ j, ray k j

/-- The rest of the annulus. -/
def betweenRays (k : ℕ) : Set ℂ :=
  {z | ‖z‖ ∈ Icc (1 / 2) 1 ∧ z ∉ rays k}

/-- The closed sector of the annulus after the marked point `j`. -/
def sector (k : ℕ) (j : Fin k) : Set ℂ :=
  polarPoint k j '' (Icc (1 / 2) 1 ×ˢ Icc 0 (2 * π / k))

theorem isClosed_ray (k : ℕ) (j : Fin k) : IsClosed (ray k j) :=
  (isCompact_Icc.image ((continuous_polarPoint k j).comp (by fun_prop))).isClosed

theorem isClosed_rays (k : ℕ) : IsClosed (rays k) :=
  isClosed_iUnion_of_finite (isClosed_ray k)

theorem isClosed_sector (k : ℕ) (j : Fin k) : IsClosed (sector k j) :=
  ((isCompact_Icc.prod isCompact_Icc).image (continuous_polarPoint k j)).isClosed

theorem two_pi_div_pos {k : ℕ} (j : Fin k) : 0 < 2 * π / k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 j.pos
  positivity

/-- The points of the strands. -/
theorem polarPoint_mem_ray_iff {k : ℕ} {i j : Fin k} {r θ : ℝ} (hr : r ∈ Icc (1 / 2) 1)
    (hθ : θ ∈ Ico 0 (2 * π / k)) : polarPoint k i (r, θ) ∈ ray k j ↔ i = j ∧ θ = 0 := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨h1, h2⟩ := eq_of_polarPoint_eq (x := (s, 0)) (y := (r, θ)) (by linarith [hs.1])
      (by linarith [hr.1]) ⟨le_rfl, two_pi_div_pos i⟩ hθ h
    exact ⟨h1.symm, (congrArg Prod.snd h2).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨r, hr, rfl⟩

/-- The open sectors. -/
theorem polarPoint_mem_betweenRays {k : ℕ} (j : Fin k) {x : ℝ × ℝ} (hr : x.1 ∈ Icc (1 / 2) 1)
    (hθ : x.2 ∈ Ioo 0 (2 * π / k)) : polarPoint k j x ∈ betweenRays k := by
  refine ⟨by rwa [norm_polarPoint j (by linarith [hr.1])], fun h => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact hθ.1.ne' ((polarPoint_mem_ray_iff hr (Ioo_subset_Ico_self hθ)).1 hi).2

theorem betweenRays_inter_sector (k : ℕ) (j : Fin k) : betweenRays k ∩ sector k j =
    polarPoint k j '' (Icc (1 / 2) 1 ×ˢ Ioo 0 (2 * π / k)) := by
  ext z
  constructor
  · rintro ⟨⟨-, hz⟩, ⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    refine ⟨(r, θ), ⟨hr, lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, rfl⟩
    · rintro h
      obtain rfl : θ = 0 := h.symm
      exact hz (mem_iUnion.2 ⟨j, r, hr, rfl⟩)
    · rintro h
      obtain rfl : θ = 2 * π / k := h
      refine hz (mem_iUnion.2 ⟨finRotate k j, r, hr, ?_⟩)
      show polarPoint k (finRotate k j) (r, 0) = _
      rw [polarPoint_finRotate, add_zero]
  · rintro ⟨x, ⟨hr, hθ⟩, rfl⟩
    exact ⟨polarPoint_mem_betweenRays j hr hθ, x, ⟨hr, Ioo_subset_Icc_self hθ⟩, rfl⟩

/-- **The components of the rest of the annulus** are the open sectors. -/
theorem connectedComponentIn_betweenRays {k : ℕ} {j : Fin k} {z : ℂ}
    (hz : z ∈ betweenRays k ∩ sector k j) :
    connectedComponentIn (betweenRays k) z = betweenRays k ∩ sector k j := by
  refine connectedComponentIn_eq_inter (isClosed_sector k) (fun i => ?_) (fun w hw => ?_)
    (fun i l hil => disjoint_left.2 ?_) hz
  · rw [betweenRays_inter_sector]
    exact (isPreconnected_Icc.prod isPreconnected_Ioo).image _
      (continuous_polarPoint k i).continuousOn
  · obtain ⟨i, θ, hθ, h⟩ := exists_polarPoint_eq j.pos.ne' w
    exact mem_iUnion.2 ⟨i, _, ⟨hw.1, Ico_subset_Icc_self hθ⟩, h⟩
  · rw [betweenRays_inter_sector]
    rintro _ ⟨x, ⟨hr, hθ⟩, rfl⟩ ⟨y, ⟨hr', hθ'⟩, h⟩
    have hr0 : 0 < x.1 := by linarith [hr.1]
    have hr0' : 0 < y.1 := by linarith [hr'.1]
    rcases hθ'.2.lt_or_eq with h' | h'
    · exact hil (eq_of_polarPoint_eq hr0' hr0 ⟨hθ'.1, h'⟩ (Ioo_subset_Ico_self hθ) h).1.symm
    · have h1 : polarPoint k (finRotate k l) (y.1, 0) = polarPoint k i x := by
        rw [polarPoint_finRotate, add_zero, ← h', ← h]
      exact hθ.1.ne (congrArg Prod.snd (eq_of_polarPoint_eq (x := (y.1, 0)) hr0' hr0
        ⟨le_rfl, two_pi_div_pos i⟩ (Ioo_subset_Ico_self hθ) h1).2)

/-- **The components of the radial strands.** -/
theorem connectedComponentIn_rays {k : ℕ} {j : Fin k} {z : ℂ} (hz : z ∈ ray k j) :
    connectedComponentIn (rays k) z = ray k j := by
  have h : ∀ i, rays k ∩ ray k i = ray k i := fun i => inter_eq_right.2 (subset_iUnion _ i)
  refine (connectedComponentIn_eq_inter (X := rays k) (isClosed_ray k) (fun i => ?_) Subset.rfl
    (fun i l hil => disjoint_left.2 ?_) ((h j).symm ▸ hz)).trans (h j)
  · rw [h]
    exact isPreconnected_Icc.image _ ((continuous_polarPoint k i).comp (by fun_prop)).continuousOn
  · rw [h]
    rintro _ ⟨r, hr, rfl⟩ h'
    exact hil ((polarPoint_mem_ray_iff hr ⟨le_rfl, two_pi_div_pos i⟩).1 h').1

/-! ### The picture -/

/-- The radial strands are smooth curves, transverse to the unit circle. -/
theorem isNeatCurve_rays (k : ℕ) : IsNeatCurve (rays k \ closedBall 0 (1 / 2)) := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hz
  have hn : ‖polarPoint k j (r, 0)‖ = r := norm_polarPoint j (by linarith [hr.1])
  rw [mem_closedBall_zero_iff, not_le] at hz'
  rw [hn] at hz'
  set m := starRingEnd ℂ (markedPoint k j) with hm
  have hmm : markedPoint k j * m = 1 := by
    rw [hm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_markedPoint]
    norm_num
  set g : ℂ → ℝ := fun q => (q * m).im with hg
  have hgL : g = Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip m) := by
    ext q
    simp [hg, mul_comm m]
  have hgd : ∀ q v, fderiv ℝ g q v = (v * m).im := fun q v => by
    rw [hgL, ContinuousLinearMap.fderiv]
    simp [mul_comm m]
  refine ⟨{q | 1 / 2 < ‖q‖ ∧ 0 < (q * m).re} \ ⋃ i : {i // i ≠ j}, ray k i, g,
    IsOpen.sdiff ?_ (isClosed_iUnion_of_finite fun i => isClosed_ray k i), ⟨⟨?_, ?_⟩, ?_⟩, ?_,
    fun q hq => ⟨Complex.I * q, fun _ => by simp; ring, ?_⟩, ?_⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop)))
  · show 1 / 2 < ‖polarPoint k j (r, 0)‖
    rwa [hn]
  · show 0 < (polarPoint k j (r, 0) * m).re
    rw [polarPoint_zero, mul_assoc, hmm, mul_one, Complex.ofReal_re]
    linarith
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact i.2 ((polarPoint_mem_ray_iff hr ⟨le_rfl, two_pi_div_pos j⟩).1 hi).1.symm
  · rw [hgL]
    exact ContinuousLinearMap.contDiff _
  · rw [hgd, mul_assoc, Complex.I_mul_im]
    exact hq.1.2.ne'
  · ext q
    constructor
    · rintro ⟨⟨hq, -⟩, hq'⟩
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hq
      obtain rfl : i = j := by
        by_contra hij
        exact hq'.2 (mem_iUnion.2 ⟨⟨i, hij⟩, s, hs, rfl⟩)
      refine ⟨hq', ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_polarPoint i (by linarith [hs.1])]
        exact hs.2
      · simp only [hg, polarPoint_zero, mul_assoc, hmm, mul_one, Complex.ofReal_im]
    · rintro ⟨hq, hq1, hq0⟩
      rw [mem_closedBall_zero_iff] at hq1
      have h1 : q * m = ((q * m).re : ℂ) := Complex.ext (by simp) hq0
      have h2 : q = (q * m).re * markedPoint k j := by
        rw [← h1, mul_assoc, mul_comm m, hmm, mul_one]
      have h3 : ‖q‖ = (q * m).re := by
        conv_lhs => rw [h2]
        rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.1.2.le]
      refine ⟨⟨mem_iUnion.2 ⟨j, (q * m).re, ⟨?_, ?_⟩, ?_⟩, ?_⟩, hq⟩
      · rw [← h3]
        exact hq.1.1.le
      · rwa [← h3]
      · show polarPoint k j ((q * m).re, 0) = q
        rw [polarPoint_zero, ← h2]
      · rw [mem_closedBall_zero_iff, not_le]
        exact hq.1.1

/-- **The radial picture**: an annulus with radial strands at the marked points. -/
def radialPicture (k : ℕ) : ArcPicture (fun _ : Fin 1 => k) (markedPoint k) where
  center _ := 0
  axis _ := 1 / 4
  strands := rays k
  strictMono_arg := strictMono_arg_markedPoint k
  axis_ne_zero _ := by norm_num
  closedBall_subset _ := closedBall_subset_ball (by norm_num)
  disjoint i j h := absurd (Subsingleton.elim i j) h
  mem_strands_iff i w hw := by
    constructor
    · intro h
      obtain ⟨j, r, hr, h⟩ := mem_iUnion.1 h
      refine ⟨j, 4 * r, by linarith [hr.1], ?_⟩
      simp only [polarPoint_zero] at h
      push_cast
      linear_combination -4 * h
    · rintro ⟨j, r, hr, rfl⟩
      rw [norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)] at hw
      refine mem_iUnion.2 ⟨j, r / 4, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [polarPoint_zero]
      push_cast
      ring
  isClosed_strands := isClosed_rays k
  isNeatCurve := by
    have : ⋃ _ : Fin 1, closedBall (0 : ℂ) (2 * ‖(1 / 4 : ℂ)‖) = closedBall 0 (1 / 2) := by
      rw [iUnion_const]
      norm_num
    rw [this]
    exact isNeatCurve_rays k
  strands_inter_sphere := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h1
      rw [mem_sphere_zero_iff_norm, norm_polarPoint j (by linarith [hr.1])] at h2
      exact ⟨j, by simp [polarPoint_zero, show r = 1 from h2]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨mem_iUnion.2 ⟨j, 1, ⟨by norm_num, le_rfl⟩, by simp [polarPoint_zero]⟩,
        mem_sphere_zero_iff_norm.2 (norm_markedPoint j)⟩

theorem hole_radialPicture {k : ℕ} (i : Fin 1) (w : ℂ) : (radialPicture k).hole i w = w / 4 := by
  simp only [ArcPicture.hole, radialPicture]
  ring

theorem field_radialPicture (k : ℕ) : (radialPicture k).field = betweenRays k := by
  have h2 : ∀ z, z ∈ ⋃ i, (radialPicture k).hole i '' ball 0 2 ↔ ‖z‖ < 1 / 2 := fun z => by
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, w, hw, rfl⟩
      rw [mem_ball_zero_iff] at hw
      rw [hole_radialPicture, norm_div, Complex.norm_ofNat]
      linarith
    · intro h
      refine ⟨0, 4 * z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_ofNat]
        linarith
      · rw [hole_radialPicture]
        ring
  ext z
  rw [ArcPicture.field, mem_sdiff, mem_union, h2, mem_closedBall_zero_iff, not_or, not_lt]
  exact ⟨fun h => ⟨⟨h.2.2, h.1⟩, h.2.1⟩, fun h => ⟨h.1.2, h.2, h.1.1⟩⟩

/-- The marked points lie on their strands. -/
theorem point_radialPicture_mem {k : ℕ} (x : ArcEnd (Fin 1) (fun _ => k) k) :
    (radialPicture k).point x ∈ ray k (Sum.elim id (fun x => x.2) x) := by
  rcases x with j | ⟨i, j⟩
  · exact ⟨1, by norm_num, by simp [polarPoint_zero, ArcPicture.point]⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    simp only [polarPoint_zero, ArcPicture.point, Sum.elim_inr, hole_radialPicture]
    push_cast
    ring

/-- **The strands of the radial picture** are those of the radial diagram. -/
theorem isPictureOf_radialPicture (k : ℕ) : (radialPicture k).IsPictureOf (.radial k) := by
  refine ⟨fun x y => ?_, encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)⟩
  · have h1 : connectedComponentIn (radialPicture k).strands ((radialPicture k).point x) = _ :=
      connectedComponentIn_rays (point_radialPicture_mem x)
    rw [h1]
    have h2 : (radialPicture k).point y ∈ ray k (Sum.elim id (fun x => x.2) x) ↔
        Sum.elim id (fun x => x.2) y = Sum.elim id (fun x => x.2) x := by
      constructor
      · intro h
        obtain ⟨r, hr, hr'⟩ := point_radialPicture_mem y
        rw [← hr'] at h
        exact ((polarPoint_mem_ray_iff hr
          ⟨le_rfl, two_pi_div_pos (Sum.elim id (fun x => x.2) y)⟩).1 h).1
      · intro h
        exact h ▸ point_radialPicture_mem y
    rw [h2]
    rcases x with j | ⟨i, j⟩ <;> rcases y with l | ⟨i', l⟩
    · simp [ArcDiagram.radial]
    · obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp [ArcDiagram.radial]
    · simp [ArcDiagram.radial]
    · obtain rfl : i' = i := Subsingleton.elim _ _
      simp [ArcDiagram.radial]
  · rintro _ ⟨⟨z, hz, rfl⟩, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    refine h (Sum.inl j) ?_
    have h1 : connectedComponentIn (radialPicture k).strands z = _ := connectedComponentIn_rays hj
    rw [h1]
    exact point_radialPicture_mem (Sum.inl j)

/-- The annulus without strands is connected. -/
theorem isPreconnected_betweenRays_zero : IsPreconnected (betweenRays 0) := by
  have h : betweenRays 0 = (fun x : ℝ × ℝ => (x.1 * Complex.exp (x.2 * Complex.I) : ℂ)) ''
      (Icc (1 / 2) 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, -⟩
      exact ⟨(‖z‖, z.arg), ⟨h1, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      refine ⟨?_, fun h => ?_⟩
      · rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hx.1])]
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
  rw [h]
  exact (isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop)

/-- Directions near the base point `-1`. -/
theorem neg_exp_eq_polarPoint {k : ℕ} {j : Fin k} (hj : (j : ℕ) + 1 = k) (r θ : ℝ) :
    (r * -Complex.exp (θ * Complex.I) : ℂ) = polarPoint k j (r, π / k + θ) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 j.pos.ne'
  have h3 : ((j : ℕ) : ℝ) + 1 = k := by exact_mod_cast hj
  have h4 : ((2 * (j : ℕ) + 1) / k - 1) * π + (π / k + θ) = π + θ := by
    rw [← h3] at hk ⊢
    field_simp
    ring
  rw [polarPoint_eq, h4]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

/-- **The radial picture shows the radial diagram.** -/
theorem shows_radialPicture {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (hD : D.toArcDiagram = .radial k) : (radialPicture k).Shows D := by
  have hl : IsEmpty (Fin D.toArcDiagram.loops) := by
    rw [hD]
    exact Fin.isEmpty
  have hpic : (radialPicture k).IsPictureOf D.toArcDiagram := hD ▸ isPictureOf_radialPicture k
  have hL : range (fun l : Fin D.toArcDiagram.loops => hl.elim l) =
      {K ∈ connectedComponentIn (radialPicture k).strands '' (radialPicture k).strands |
        ∀ x, (radialPicture k).point x ∉ K} := by
    rw [range_eq_empty]
    refine (encard_eq_zero.1 ?_).symm
    rw [hpic.encard_eq, hD]
    rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Subsingleton (Fin D.regions) := ⟨fun r r' => by
      have h := D.connected (fun s => decide (s = r)) (fun x => by rcases x with j | j <;>
        [exact j.elim0; exact j.2.elim0]) (fun l => hl.elim l) r r'
      simpa [eq_comm] using h⟩
    have hmem : ∀ z : ℂ, ‖z‖ ∈ Icc (1 / 2) 1 → z ∈ betweenRays 0 := fun z hz =>
      ⟨hz, fun h => (mem_iUnion.1 h).choose.elim0⟩
    refine ⟨hpic, fun _ => betweenRays 0, _, fun r r' _ => Subsingleton.elim r r', ?_,
      fun l => hl.elim l, hL, fun x => ?_, ?_, fun i => hmem _ ?_, fun l => hl.elim l⟩
    · have : Nonempty (Fin D.regions) := ⟨D.base none⟩
      rw [range_const, field_radialPicture]
      have h1 := hmem 1 (by norm_num)
      refine (Subset.antisymm ?_ ?_)
      · rintro _ rfl
        exact ⟨1, h1, isPreconnected_betweenRays_zero.connectedComponentIn h1⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact isPreconnected_betweenRays_zero.connectedComponentIn hz
    · rcases x with j | j
      exacts [j.elim0, j.2.elim0]
    · refine Filter.Eventually.of_forall fun ε => hmem _ ?_
      rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
      norm_num
    · rw [hole_radialPicture]
      norm_num
  · have hface : ∀ j : Fin k, D.region (Sum.inr ⟨0, finRotate k j⟩) = D.region (Sum.inl j) :=
      fun j => by
        have h := D.region_face (Sum.inl j)
        rwa [hD] at h
    have hbij : Function.Bijective fun j : Fin k => D.region (Sum.inl j) := by
      refine ⟨fun i j hij => ?_, fun r => ?_⟩
      · refine (finRotate k).injective (D.eq_of_region_eq_of_radial hD _ _ ?_)
        rw [hface, hface]
        exact hij
      · obtain ⟨x, rfl⟩ := D.region_surjective_of_loops_eq_zero (by rw [hD]; rfl)
          (Sum.inl ⟨0, hk⟩) r
        rcases x with j | ⟨i, j⟩
        · exact ⟨j, rfl⟩
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          refine ⟨(finRotate k).symm j, (hface _).symm.trans ?_⟩
          rw [Equiv.apply_symm_apply]
    set e : Fin k ≃ Fin D.regions := Equiv.ofBijective _ hbij with he
    have hC : ∀ {j : Fin k} {r : Fin D.regions} {x : ℝ × ℝ}, D.region (Sum.inl j) = r →
        x.1 ∈ Icc (1 / 2) 1 → x.2 ∈ Ioo 0 (2 * π / k) →
        polarPoint k j x ∈ betweenRays k ∩ sector k (e.symm r) := by
      rintro j _ x rfl hx hx'
      have : e.symm (D.region (Sum.inl j)) = j := e.symm_apply_apply j
      rw [this, betweenRays_inter_sector]
      exact ⟨x, ⟨hx, hx'⟩, rfl⟩
    have hw := two_pi_div_pos (⟨0, hk⟩ : Fin k)
    have hw2 : 2 * π / k = π / k + π / k := by ring
    have hw' : π / k ∈ Ioo 0 (2 * π / k) := ⟨by linarith, by linarith⟩
    have hlast : ∀ {j : Fin k}, (j : ℕ) + 1 = k → finRotate k j = ⟨0, hk⟩ := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      intro j hj
      obtain rfl : j = Fin.last m := Fin.ext (by simpa using hj)
      exact finRotate_last
    refine ⟨hpic, fun r => betweenRays k ∩ sector k (e.symm r), _, fun r r' h => ?_, ?_,
      fun l => hl.elim l, hL, fun x => ?_, ?_, fun i => ?_, fun l => hl.elim l⟩
    · have h1 := hC (x := (1, π / k)) (e.apply_symm_apply r) (by norm_num) hw'
      have h2 : _ ∈ betweenRays k ∩ sector k (e.symm r') := h.subset h1
      rw [betweenRays_inter_sector] at h2
      obtain ⟨y, ⟨hy, hy'⟩, h3⟩ := h2
      exact e.symm.injective (eq_of_polarPoint_eq (by linarith [hy.1]) (by norm_num)
        (Ioo_subset_Ico_self hy') (Ioo_subset_Ico_self hw') h3).1.symm
    · rw [field_radialPicture]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨r, rfl⟩
        have h1 := hC (x := (1, π / k)) (e.apply_symm_apply r) (by norm_num) hw'
        exact ⟨_, h1.1, connectedComponentIn_betweenRays h1⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨j, θ, hθ, h⟩ := exists_polarPoint_eq hk.ne' z
        refine ⟨e j, ?_⟩
        show betweenRays k ∩ sector k (e.symm (e j)) = _
        rw [e.symm_apply_apply]
        exact (connectedComponentIn_betweenRays
          ⟨hz, _, ⟨hz.1, Ico_subset_Icc_self hθ⟩, h⟩).symm
    · filter_upwards [Ioo_mem_nhdsGT hw] with ε hε
      rcases x with j | ⟨i, j⟩
      · convert hC (x := (1, ε)) rfl (by norm_num) hε using 1
        simp [ArcPicture.nextTo, polarPoint]
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨j, rfl⟩ := (finRotate k).surjective j
        convert hC (x := (1 / 2, 2 * π / k + -ε)) (hface j).symm (by norm_num)
          ⟨by linarith [hε.2], by linarith [hε.1]⟩ using 1
        rw [← polarPoint_finRotate]
        simp only [ArcPicture.nextTo, Sum.elim_inr, hole_radialPicture, polarPoint]
        push_cast
        ring
    · have hj : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
        show k - 1 + 1 = k
        omega
      filter_upwards [Ioo_mem_nhdsGT (half_pos hw)] with ε hε
      convert hC (x := (1, π / k + ε)) (D.region_base.1 _ hj) (by norm_num)
        ⟨by linarith [hε.1], by linarith [hε.2]⟩ using 1
      rw [← neg_exp_eq_polarPoint hj]
      simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have hj : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
        show k - 1 + 1 = k
        omega
      have h1 : D.region (Sum.inl ⟨k - 1, by omega⟩) = D.base (some 0) := by
        rw [← hface, hlast hj]
        exact D.region_base.2 0 _ rfl
      convert hC (x := (1 / 2, π / k + 0)) h1 (by norm_num)
        ⟨by linarith, by linarith⟩ using 1
      rw [← neg_exp_eq_polarPoint hj, hole_radialPicture]
      norm_num

end RefinedNotions
