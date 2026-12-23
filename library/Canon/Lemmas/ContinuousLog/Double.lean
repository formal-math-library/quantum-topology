/-
The double of the unit disc with holes as a surface in three-space, and the nowhere vanishing
functions on it modulo exponentials.
-/
import Canon.Lemmas.ContinuousLog.HoleDomain
import Canon.Lemmas.ContinuousLog.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The double of a disc with holes

For hole data `c r : Fin g → ℝ` the set `doubleSet c r ⊆ ℝ³` of points `(x, y, z)` with
`z² = (1 - x² - y²) ∏ i, ((x - c i)² + y² - (r i)²)` consists of two sheets `z = ± √…` over the
disc with holes, glued along the boundary circles: a closed surface of genus `g`.

The main results describe the continuous nowhere vanishing complex functions on it modulo
exponentials of continuous functions: they form a free abelian group on the `2 g` classes of
the functions `doubleAngle c i` (the point `x + i y - c i`) and `doubleHeight c r j`
(the point `holeHeight c r j (x + i y) + i z`).

* `ContinuousLog.exists_zpow_mul_exp_double`: every such function is a product of integer powers
  of these `2 g` functions times an exponential.
* `ContinuousLog.eq_zero_of_prod_zpow_eq_exp_double`: such a product is an exponential only if
  all exponents vanish.
* `ContinuousLog.isLogBasis_double`: so these functions form a logarithmic basis.
* `ContinuousLog.eq_of_homeomorph_doubleSet`: the doubles of discs with different numbers of
  holes are not homeomorphic.
-/

open Set Complex Metric

namespace ContinuousLog

variable {g : ℕ}

/-- The double of the unit disc with holes: the points `(x, y, z)` of `ℝ³` with
`z² = (1 - x² - y²) ∏ i, ((x - c i)² + y² - (r i)²)`. -/
def doubleSet (c r : Fin g → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * ∏ i, ((q 0 - c i) ^ 2 + q 1 ^ 2 - r i ^ 2)}

/-- The projection of `ℝ³` to the plane of the first two coordinates, as a complex number. -/
def planeProj (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨q 0, q 1⟩

/-- The point of the upper sheet over `p`. -/
noncomputable def liftUpper (c r : Fin g → ℝ) (p : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.re, p.im, Real.sqrt (heightSq c r p)]

/-- The point of the lower sheet over `p`. -/
noncomputable def liftLower (c r : Fin g → ℝ) (p : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.re, p.im, -Real.sqrt (heightSq c r p)]

theorem mem_doubleSet_iff {c r : Fin g → ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ doubleSet c r ↔ q 2 ^ 2 = heightSq c r (planeProj q) := Iff.rfl

theorem continuous_planeProj : Continuous planeProj := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 := PiLp.continuous_apply 2 _ 1
  have : planeProj = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I := by
    funext q
    apply Complex.ext <;> simp [planeProj]
  rw [this]
  fun_prop

theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous fun x => (!₂[f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

theorem continuous_liftUpper (c r : Fin g → ℝ) : Continuous (liftUpper c r) :=
  continuous_vec3 Complex.continuous_re Complex.continuous_im
    (Real.continuous_sqrt.comp (continuous_heightSq c r))

theorem continuous_liftLower (c r : Fin g → ℝ) : Continuous (liftLower c r) :=
  continuous_vec3 Complex.continuous_re Complex.continuous_im
    (Real.continuous_sqrt.comp (continuous_heightSq c r)).neg

@[simp] theorem planeProj_liftUpper (c r : Fin g → ℝ) (p : ℂ) :
    planeProj (liftUpper c r p) = p := by
  apply Complex.ext <;> simp [planeProj, liftUpper]

@[simp] theorem planeProj_liftLower (c r : Fin g → ℝ) (p : ℂ) :
    planeProj (liftLower c r p) = p := by
  apply Complex.ext <;> simp [planeProj, liftLower]

@[simp] theorem liftUpper_apply_two (c r : Fin g → ℝ) (p : ℂ) :
    liftUpper c r p 2 = Real.sqrt (heightSq c r p) := by
  simp [liftUpper]

@[simp] theorem liftLower_apply_two (c r : Fin g → ℝ) (p : ℂ) :
    liftLower c r p 2 = -Real.sqrt (heightSq c r p) := by
  simp [liftLower]

theorem liftUpper_mem {c r : Fin g → ℝ} (h : IsHoleData c r) {p : ℂ} (hp : p ∈ holeDomain c r) :
    liftUpper c r p ∈ doubleSet c r := by
  rw [mem_doubleSet_iff, planeProj_liftUpper, liftUpper_apply_two,
    Real.sq_sqrt ((heightSq_nonneg_iff h).2 hp)]

theorem liftLower_mem {c r : Fin g → ℝ} (h : IsHoleData c r) {p : ℂ} (hp : p ∈ holeDomain c r) :
    liftLower c r p ∈ doubleSet c r := by
  rw [mem_doubleSet_iff, planeProj_liftLower, liftLower_apply_two, neg_sq,
    Real.sq_sqrt ((heightSq_nonneg_iff h).2 hp)]

theorem planeProj_mem {c r : Fin g → ℝ} (h : IsHoleData c r) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ doubleSet c r) : planeProj q ∈ holeDomain c r := by
  rw [← heightSq_nonneg_iff h, ← mem_doubleSet_iff.1 hq]
  exact sq_nonneg _

theorem ext_vec3 {q q' : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = q' 0) (h1 : q 1 = q' 1)
    (h2 : q 2 = q' 2) : q = q' := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem liftUpper_planeProj {c r : Fin g → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ doubleSet c r) (h2 : 0 ≤ q 2) : liftUpper c r (planeProj q) = q := by
  refine ext_vec3 (by simp [liftUpper, planeProj]) (by simp [liftUpper, planeProj]) ?_
  rw [liftUpper_apply_two, ← mem_doubleSet_iff.1 hq, Real.sqrt_sq h2]

theorem liftLower_planeProj {c r : Fin g → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ doubleSet c r) (h2 : q 2 ≤ 0) : liftLower c r (planeProj q) = q := by
  refine ext_vec3 (by simp [liftLower, planeProj]) (by simp [liftLower, planeProj]) ?_
  rw [liftLower_apply_two, ← mem_doubleSet_iff.1 hq, Real.sqrt_sq_eq_abs, abs_of_nonpos h2,
    neg_neg]

theorem liftUpper_eq_liftLower {c r : Fin g → ℝ} {p : ℂ} (hp : heightSq c r p = 0) :
    liftUpper c r p = liftLower c r p := by
  simp [liftUpper, liftLower, hp]

section Sheets

/-- The function `x + i y - c i` on `ℝ³`: its class is the angle around the `i`-th hole. -/
def doubleAngle (c : Fin g → ℝ) (i : Fin g) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  planeProj q - c i

/-- The function `holeHeight c r j (x + i y) + i z` on `ℝ³`: on the double its class is dual to
the circle of the `j`-th hole. -/
def doubleHeight (c r : Fin g → ℝ) (j : Fin g) (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨holeHeight c r j (planeProj q), q 2⟩

/-- The function `doubleHeight c r j` read on the upper sheet, as a function on the plane. -/
noncomputable def upperHeight (c r : Fin g → ℝ) (j : Fin g) (p : ℂ) : ℂ :=
  ⟨holeHeight c r j p, Real.sqrt (heightSq c r p)⟩

/-- The function `doubleHeight c r j` read on the lower sheet, as a function on the plane. -/
noncomputable def lowerHeight (c r : Fin g → ℝ) (j : Fin g) (p : ℂ) : ℂ :=
  ⟨holeHeight c r j p, -Real.sqrt (heightSq c r p)⟩

theorem continuous_doubleAngle (c : Fin g → ℝ) (i : Fin g) : Continuous (doubleAngle c i) :=
  continuous_planeProj.sub continuous_const

theorem continuous_mk_complex {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => (⟨a x, b x⟩ : ℂ) := by
  have : (fun x => (⟨a x, b x⟩ : ℂ)) = fun x => (a x : ℂ) + (b x : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [this]
  fun_prop

theorem continuous_doubleHeight (c r : Fin g → ℝ) (j : Fin g) :
    Continuous (doubleHeight c r j) :=
  continuous_mk_complex ((continuous_holeHeight c r j).comp continuous_planeProj)
    (PiLp.continuous_apply 2 _ 2)

theorem continuous_upperHeight (c r : Fin g → ℝ) (j : Fin g) : Continuous (upperHeight c r j) :=
  continuous_mk_complex (continuous_holeHeight c r j)
    (Real.continuous_sqrt.comp (continuous_heightSq c r))

theorem continuous_lowerHeight (c r : Fin g → ℝ) (j : Fin g) : Continuous (lowerHeight c r j) :=
  continuous_mk_complex (continuous_holeHeight c r j)
    (Real.continuous_sqrt.comp (continuous_heightSq c r)).neg

@[simp] theorem doubleHeight_liftUpper (c r : Fin g → ℝ) (j : Fin g) (p : ℂ) :
    doubleHeight c r j (liftUpper c r p) = upperHeight c r j p := by
  simp [doubleHeight, upperHeight]

@[simp] theorem doubleHeight_liftLower (c r : Fin g → ℝ) (j : Fin g) (p : ℂ) :
    doubleHeight c r j (liftLower c r p) = lowerHeight c r j p := by
  simp [doubleHeight, lowerHeight]

@[simp] theorem doubleAngle_liftUpper (c r : Fin g → ℝ) (i : Fin g) (p : ℂ) :
    doubleAngle c i (liftUpper c r p) = p - c i := by
  simp [doubleAngle]

@[simp] theorem doubleAngle_liftLower (c r : Fin g → ℝ) (i : Fin g) (p : ℂ) :
    doubleAngle c i (liftLower c r p) = p - c i := by
  simp [doubleAngle]

/-- On the disc with holes the points `p - c i` do not vanish. -/
theorem sub_ne_zero_of_mem_holeDomain {c r : Fin g → ℝ} (h : IsHoleData c r) {p : ℂ}
    (hp : p ∈ holeDomain c r) (i : Fin g) : p - c i ≠ 0 := by
  intro h0
  have h1 := (mem_holeDomain_iff.1 hp).2 i
  rw [h0, norm_zero] at h1
  have := h.1 i
  linarith

/-- A boundary point of the disc with holes (a zero of `heightSq`) is not a zero of
`holeHeight`. -/
theorem holeHeight_ne_zero_of_heightSq_eq_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g)
    {p : ℂ} (hz : heightSq c r p = 0) : holeHeight c r j p ≠ 0 := by
  rcases (heightSq_eq_zero_iff h.1).1 hz with h1 | ⟨k, hk⟩
  · exact (holeHeight_pos_of_norm_eq_one h j h1).ne'
  · by_cases hkj : k = j
    · subst hkj
      exact (holeHeight_neg_of_mem_sphere h hk).ne
    · exact (holeHeight_pos_of_mem_sphere_ne h hkj hk).ne'

theorem upperHeight_ne_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g) {p : ℂ}
    (hp : p ∈ holeDomain c r) : upperHeight c r j p ≠ 0 := by
  intro h0
  have hre : holeHeight c r j p = 0 := congrArg Complex.re h0
  have him : Real.sqrt (heightSq c r p) = 0 := congrArg Complex.im h0
  have hz : heightSq c r p = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.1 him) ((heightSq_nonneg_iff h).2 hp)
  exact holeHeight_ne_zero_of_heightSq_eq_zero h j hz hre

theorem lowerHeight_ne_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g) {p : ℂ}
    (hp : p ∈ holeDomain c r) : lowerHeight c r j p ≠ 0 := by
  intro h0
  have hre : holeHeight c r j p = 0 := congrArg Complex.re h0
  have him : -Real.sqrt (heightSq c r p) = 0 := congrArg Complex.im h0
  have hz : heightSq c r p = 0 :=
    le_antisymm (Real.sqrt_eq_zero'.1 (neg_eq_zero.1 him)) ((heightSq_nonneg_iff h).2 hp)
  exact holeHeight_ne_zero_of_heightSq_eq_zero h j hz hre

/-- The sum of the upper-branch logarithms of the functions `upperHeight c r j`, with integer
weights. -/
noncomputable def upperSum (c r : Fin g → ℝ) (m : Fin g → ℤ) (p : ℂ) : ℂ :=
  ∑ j, (m j : ℂ) * logUpper 0 (upperHeight c r j p)

/-- The sum of the lower-branch logarithms of the functions `lowerHeight c r j`, with integer
weights. -/
noncomputable def lowerSum (c r : Fin g → ℝ) (m : Fin g → ℤ) (p : ℂ) : ℂ :=
  ∑ j, (m j : ℂ) * logLower 0 (lowerHeight c r j p)

theorem continuousOn_upperSum {c r : Fin g → ℝ} (h : IsHoleData c r) (m : Fin g → ℤ) :
    ContinuousOn (upperSum c r m) (holeDomain c r) := by
  unfold upperSum
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
  refine (continuousOn_logUpper 0).comp (continuous_upperHeight c r j).continuousOn ?_
  intro p hp
  refine ⟨?_, upperHeight_ne_zero h j hp⟩
  simp [upperHeight]

theorem continuousOn_lowerSum {c r : Fin g → ℝ} (h : IsHoleData c r) (m : Fin g → ℤ) :
    ContinuousOn (lowerSum c r m) (holeDomain c r) := by
  unfold lowerSum
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
  refine (continuousOn_logLower 0).comp (continuous_lowerHeight c r j).continuousOn ?_
  intro p hp
  refine ⟨?_, lowerHeight_ne_zero h j hp⟩
  simp [lowerHeight]

theorem exp_upperSum {c r : Fin g → ℝ} (h : IsHoleData c r) (m : Fin g → ℤ) {p : ℂ}
    (hp : p ∈ holeDomain c r) :
    Complex.exp (upperSum c r m p) = ∏ j, upperHeight c r j p ^ m j := by
  unfold upperSum
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_int_mul, exp_logUpper (upperHeight_ne_zero h j hp), sub_zero]

theorem exp_lowerSum {c r : Fin g → ℝ} (h : IsHoleData c r) (m : Fin g → ℤ) {p : ℂ}
    (hp : p ∈ holeDomain c r) :
    Complex.exp (lowerSum c r m p) = ∏ j, lowerHeight c r j p ^ m j := by
  unfold lowerSum
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_int_mul, exp_logLower (lowerHeight_ne_zero h j hp), sub_zero]

theorem lowerHeight_eq_upperHeight {c r : Fin g → ℝ} (j : Fin g) {p : ℂ}
    (hz : heightSq c r p = 0) : lowerHeight c r j p = upperHeight c r j p := by
  simp [lowerHeight, upperHeight, hz]

/-- On the unit circle the two sums of sheet logarithms agree. -/
theorem upperSum_eq_lowerSum_of_unit {c r : Fin g → ℝ} (h : IsHoleData c r) (m : Fin g → ℤ)
    {p : ℂ} (hp : ‖p‖ = 1) : upperSum c r m p = lowerSum c r m p := by
  have hz : heightSq c r p = 0 := (heightSq_eq_zero_iff h.1).2 (Or.inl hp)
  unfold upperSum lowerSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lowerHeight_eq_upperHeight j hz]
  congr 1
  refine logUpper_eq_logLower_of_pos ?_ ?_
  · simp [upperHeight, hz]
  · simpa [upperHeight] using holeHeight_pos_of_norm_eq_one h j hp

/-- On the circle of the `k`-th hole the two sums of sheet logarithms differ by
`m k · 2 π i`. -/
theorem upperSum_eq_lowerSum_add_of_sphere {c r : Fin g → ℝ} (h : IsHoleData c r)
    (m : Fin g → ℤ) {k : Fin g} {p : ℂ} (hp : ‖p - c k‖ = r k) :
    upperSum c r m p = lowerSum c r m p + m k * (2 * Real.pi * Complex.I) := by
  classical
  have hz : heightSq c r p = 0 := (heightSq_eq_zero_iff h.1).2 (Or.inr ⟨k, hp⟩)
  have hterm : ∀ j, (m j : ℂ) * logUpper 0 (upperHeight c r j p)
      = (m j : ℂ) * logLower 0 (lowerHeight c r j p)
        + if j = k then (m k : ℂ) * (2 * Real.pi * Complex.I) else 0 := by
    intro j
    rw [lowerHeight_eq_upperHeight j hz]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, logUpper_eq_logLower_add_of_neg (c := 0) (p := upperHeight c r j p)
        (by simp [upperHeight, hz])
        (by simpa [upperHeight] using holeHeight_neg_of_mem_sphere h hp)]
      ring
    · rw [if_neg hjk, add_zero, logUpper_eq_logLower_of_pos (c := 0) (p := upperHeight c r j p)
        (by simp [upperHeight, hz])
        (by simpa [upperHeight] using holeHeight_pos_of_mem_sphere_ne h (Ne.symm hjk) hp)]
  unfold upperSum lowerSum
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]

open Classical in
/-- A function on the double, read on the upper sheet as a function on the plane (with the
value `1` off the disc with holes). -/
noncomputable def pullUpper (c r : Fin g → ℝ) (F : doubleSet c r → ℂ) (p : ℂ) : ℂ :=
  if hp : liftUpper c r p ∈ doubleSet c r then F ⟨liftUpper c r p, hp⟩ else 1

open Classical in
/-- A function on the double, read on the lower sheet as a function on the plane (with the
value `1` off the disc with holes). -/
noncomputable def pullLower (c r : Fin g → ℝ) (F : doubleSet c r → ℂ) (p : ℂ) : ℂ :=
  if hp : liftLower c r p ∈ doubleSet c r then F ⟨liftLower c r p, hp⟩ else 1

theorem pullUpper_apply {c r : Fin g → ℝ} (h : IsHoleData c r) (F : doubleSet c r → ℂ) {p : ℂ}
    (hp : p ∈ holeDomain c r) :
    pullUpper c r F p = F ⟨liftUpper c r p, liftUpper_mem h hp⟩ :=
  dif_pos (liftUpper_mem h hp)

theorem pullLower_apply {c r : Fin g → ℝ} (h : IsHoleData c r) (F : doubleSet c r → ℂ) {p : ℂ}
    (hp : p ∈ holeDomain c r) :
    pullLower c r F p = F ⟨liftLower c r p, liftLower_mem h hp⟩ :=
  dif_pos (liftLower_mem h hp)

theorem continuousOn_pullUpper {c r : Fin g → ℝ} (h : IsHoleData c r) {F : doubleSet c r → ℂ}
    (hF : Continuous F) : ContinuousOn (pullUpper c r F) (holeDomain c r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (holeDomain c r).domRestrict (pullUpper c r F)
      = fun p => F ⟨liftUpper c r p.1, liftUpper_mem h p.2⟩ := by
    funext p
    exact pullUpper_apply h F p.2
  rw [this]
  exact hF.comp (((continuous_liftUpper c r).comp continuous_subtype_val).subtype_mk _)

theorem continuousOn_pullLower {c r : Fin g → ℝ} (h : IsHoleData c r) {F : doubleSet c r → ℂ}
    (hF : Continuous F) : ContinuousOn (pullLower c r F) (holeDomain c r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (holeDomain c r).domRestrict (pullLower c r F)
      = fun p => F ⟨liftLower c r p.1, liftLower_mem h p.2⟩ := by
    funext p
    exact pullLower_apply h F p.2
  rw [this]
  exact hF.comp (((continuous_liftLower c r).comp continuous_subtype_val).subtype_mk _)

theorem pullUpper_planeProj {c r : Fin g → ℝ} (h : IsHoleData c r) (F : doubleSet c r → ℂ)
    (q : doubleSet c r) (h2 : 0 ≤ q.1 2) : pullUpper c r F (planeProj q.1) = F q := by
  rw [pullUpper_apply h F (planeProj_mem h q.2)]
  congr 1
  exact Subtype.ext (liftUpper_planeProj q.2 h2)

theorem pullLower_planeProj {c r : Fin g → ℝ} (h : IsHoleData c r) (F : doubleSet c r → ℂ)
    (q : doubleSet c r) (h2 : q.1 2 ≤ 0) : pullLower c r F (planeProj q.1) = F q := by
  rw [pullLower_apply h F (planeProj_mem h q.2)]
  congr 1
  exact Subtype.ext (liftLower_planeProj q.2 h2)

theorem pullUpper_eq_pullLower {c r : Fin g → ℝ} (F : doubleSet c r → ℂ) {p : ℂ}
    (hz : heightSq c r p = 0) : pullUpper c r F p = pullLower c r F p := by
  classical
  have key : ∀ x y : EuclideanSpace ℝ (Fin 3), x = y →
      (if hp : x ∈ doubleSet c r then F ⟨x, hp⟩ else (1 : ℂ))
        = if hp : y ∈ doubleSet c r then F ⟨y, hp⟩ else 1 := by
    rintro x y rfl
    rfl
  exact key _ _ (liftUpper_eq_liftLower hz)

theorem doubleHeight_eq_upperHeight {c r : Fin g → ℝ} (j : Fin g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ doubleSet c r) (h2 : 0 ≤ q 2) :
    doubleHeight c r j q = upperHeight c r j (planeProj q) := by
  conv_lhs => rw [← liftUpper_planeProj hq h2]
  rw [doubleHeight_liftUpper]

theorem doubleHeight_eq_lowerHeight {c r : Fin g → ℝ} (j : Fin g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ doubleSet c r) (h2 : q 2 ≤ 0) :
    doubleHeight c r j q = lowerHeight c r j (planeProj q) := by
  conv_lhs => rw [← liftLower_planeProj hq h2]
  rw [doubleHeight_liftLower]

theorem doubleAngle_ne_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (i : Fin g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ doubleSet c r) : doubleAngle c i q ≠ 0 :=
  sub_ne_zero_of_mem_holeDomain h (planeProj_mem h hq) i

theorem doubleHeight_ne_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (j : Fin g)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ doubleSet c r) : doubleHeight c r j q ≠ 0 := by
  rcases le_total 0 (q 2) with h2 | h2
  · rw [doubleHeight_eq_upperHeight j hq h2]
    exact upperHeight_ne_zero h j (planeProj_mem h hq)
  · rw [doubleHeight_eq_lowerHeight j hq h2]
    exact lowerHeight_ne_zero h j (planeProj_mem h hq)

end Sheets

section Main

/-- Membership in the disc with holes in terms of the signs of the factors. -/
theorem mem_holeDomain_iff_factors {c r : Fin g → ℝ} (hr : ∀ i, 0 < r i) {p : ℂ} :
    p ∈ holeDomain c r ↔ 0 ≤ outerFactor p ∧ ∀ i, 0 ≤ holeFactor c r i p := by
  rw [mem_holeDomain_iff, outerFactor_nonneg_iff]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  rw [holeFactor_nonneg_iff (hr i), mem_ball, not_lt, dist_eq_norm]

/-- On the disc with holes, a product of integer powers of the `p - c i` does not vanish. -/
theorem prod_zpow_sub_ne_zero {c r : Fin g → ℝ} (h : IsHoleData c r) (d : Fin g → ℤ) {p : ℂ}
    (hp : p ∈ holeDomain c r) : ∏ i, (p - c i) ^ d i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (sub_ne_zero_of_mem_holeDomain h hp i)

/-- The circles in the complex plane are preconnected. -/
theorem isPreconnected_sphere_complex (z : ℂ) (ρ : ℝ) : IsPreconnected (sphere z ρ) := by
  refine isPreconnected_sphere ?_ z ρ
  rw [Complex.rank_real_complex]
  norm_num

/-- The zero set of the third coordinate on the double lies over the boundary circles. -/
theorem heightSq_planeProj_eq_zero {c r : Fin g → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ doubleSet c r) (h2 : q 2 = 0) : heightSq c r (planeProj q) = 0 := by
  rw [← mem_doubleSet_iff.1 hq, h2]
  simp

/-- **Generation.** Every continuous nowhere vanishing function on the double of a disc with
`g` holes is a product of integer powers of the `2 g` functions `doubleAngle c i` and
`doubleHeight c r j`, times the exponential of a continuous function. -/
theorem exists_zpow_mul_exp_double {c r : Fin g → ℝ} (h : IsHoleData c r)
    (f : doubleSet c r → ℂ) (hf : Continuous f) (hf0 : ∀ q, f q ≠ 0) :
    ∃ (d m : Fin g → ℤ) (Φ : doubleSet c r → ℂ), Continuous Φ ∧ ∀ q : doubleSet c r,
      f q = (∏ i, doubleAngle c i q.1 ^ d i) * (∏ j, doubleHeight c r j q.1 ^ m j)
        * Complex.exp (Φ q) := by
  classical
  have hfu : ContinuousOn (pullUpper c r f) (holeDomain c r) := continuousOn_pullUpper h hf
  have hfl : ContinuousOn (pullLower c r f) (holeDomain c r) := continuousOn_pullLower h hf
  have hfu0 : ∀ p ∈ holeDomain c r, pullUpper c r f p ≠ 0 := fun p hp => by
    rw [pullUpper_apply h f hp]
    exact hf0 _
  have hfl0 : ∀ p ∈ holeDomain c r, pullLower c r f p ≠ 0 := fun p hp => by
    rw [pullLower_apply h f hp]
    exact hf0 _
  -- logarithms on the two sheets, after division by powers of the `p - c i`
  obtain ⟨d, hlogu⟩ := exists_zpow_hasLogOn_holes g (closedBall 0 1) c r
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) h.1 h.closedBall_subset h.2.2
    (pullUpper c r f) hfu hfu0
  obtain ⟨d', hlogl⟩ := exists_zpow_hasLogOn_holes g (closedBall 0 1) c r
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) h.1 h.closedBall_subset h.2.2
    (pullLower c r f) hfl hfl0
  change HasLogOn _ (holeDomain c r) at hlogu hlogl
  -- the exponents on the two sheets agree
  have hdd : d = d' := by
    funext j
    have key : HasLogOn (fun p : ℂ => ∏ i, (p - c i) ^ (d i - d' i))
        (sphere (c j : ℂ) (r j)) := by
      refine ((hlogl.div hlogu).mono (h.sphere_subset j)).congr fun p hp => ?_
      have hpD : p ∈ holeDomain c r := h.sphere_subset j hp
      have hz : heightSq c r p = 0 :=
        (heightSq_eq_zero_iff h.1).2 (Or.inr ⟨j, by rwa [mem_sphere, dist_eq_norm] at hp⟩)
      rw [← pullUpper_eq_pullLower f hz, mul_div_mul_left _ _ (hfu0 p hpD),
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_sub₀ (sub_ne_zero_of_mem_holeDomain h hpD i)]
      congr 1
      ring
    have := eq_zero_of_hasLogOn_prod_zpow_sphere h.1 h.2.2 (fun i => d i - d' i) j key
    exact sub_eq_zero.1 this
  subst hdd
  obtain ⟨φu, hφu, hu⟩ := hlogu
  obtain ⟨φl, hφl, hl⟩ := hlogl
  replace hu : ∀ p ∈ holeDomain c r,
      pullUpper c r f p * ∏ i, (p - c i) ^ (-(d i)) = Complex.exp (φu p) := hu
  replace hl : ∀ p ∈ holeDomain c r,
      pullLower c r f p * ∏ i, (p - c i) ^ (-(d i)) = Complex.exp (φl p) := hl
  -- on each boundary circle the two logarithms differ by an integer multiple of `2 π i`
  have hexp : ∀ p ∈ holeDomain c r, heightSq c r p = 0 →
      Complex.exp (φu p) = Complex.exp (φl p) := by
    intro p hp hz
    rw [← hu p hp, ← hl p hp, pullUpper_eq_pullLower f hz]
  have hcirc : ∀ j, ∃ n : ℤ, ∀ p ∈ sphere (c j : ℂ) (r j),
      φu p = φl p + n * (2 * Real.pi * Complex.I) := by
    intro j
    refine exists_int_of_exp_eq (isPreconnected_sphere_complex _ _)
      (hφu.mono (h.sphere_subset j)) (hφl.mono (h.sphere_subset j)) (fun p hp => ?_)
      (x₀ := (c j : ℂ) + r j) ?_
    · exact hexp p (h.sphere_subset j hp)
        ((heightSq_eq_zero_iff h.1).2 (Or.inr ⟨j, by rwa [mem_sphere, dist_eq_norm] at hp⟩))
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (h.1 j)]
  choose n hn using hcirc
  obtain ⟨nout, hnout⟩ : ∃ n : ℤ, ∀ p ∈ sphere (0 : ℂ) 1,
      φu p = φl p + n * (2 * Real.pi * Complex.I) := by
    refine exists_int_of_exp_eq (isPreconnected_sphere_complex _ _)
      (hφu.mono h.unitSphere_subset) (hφl.mono h.unitSphere_subset) (fun p hp => ?_)
      (x₀ := 1) ?_
    · exact hexp p (h.unitSphere_subset hp)
        ((heightSq_eq_zero_iff h.1).2 (Or.inl (by rwa [mem_sphere, dist_zero_right] at hp)))
    · simp
  -- the exponents of the height functions
  set m : Fin g → ℤ := fun j => n j - nout with hm
  set m' : Fin g → ℤ := fun j => -(m j) with hm'
  let G : doubleSet c r → ℂ := fun q =>
    f q * (∏ i, doubleAngle c i q.1 ^ (-(d i))) * ∏ j, doubleHeight c r j q.1 ^ m' j
  let A : Set (doubleSet c r) := {q | 0 ≤ q.1 2}
  let B : Set (doubleSet c r) := {q | q.1 2 ≤ 0}
  have hcoord : Continuous fun q : doubleSet c r => q.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
  have hA : IsClosed A := isClosed_le continuous_const hcoord
  have hB : IsClosed B := isClosed_le hcoord continuous_const
  have hproj : Continuous fun q : doubleSet c r => planeProj q.1 :=
    continuous_planeProj.comp continuous_subtype_val
  have hprojmem : ∀ q : doubleSet c r, planeProj q.1 ∈ holeDomain c r := fun q =>
    planeProj_mem h q.2
  let ΨA : doubleSet c r → ℂ := fun q =>
    φu (planeProj q.1) + upperSum c r m' (planeProj q.1)
  let ΨB : doubleSet c r → ℂ := fun q =>
    φl (planeProj q.1) + lowerSum c r m' (planeProj q.1) + nout * (2 * Real.pi * Complex.I)
  have hΨA : Continuous ΨA :=
    (hφu.comp_continuous hproj hprojmem).add
      ((continuousOn_upperSum h m').comp_continuous hproj hprojmem)
  have hΨB : Continuous ΨB :=
    ((hφl.comp_continuous hproj hprojmem).add
      ((continuousOn_lowerSum h m').comp_continuous hproj hprojmem)).add continuous_const
  have hGA : ∀ q ∈ A, G q = Complex.exp (ΨA q) := by
    intro q hq
    have hq2 : 0 ≤ q.1 2 := hq
    have hp := hprojmem q
    show f q * (∏ i, doubleAngle c i q.1 ^ (-(d i))) * ∏ j, doubleHeight c r j q.1 ^ m' j
      = Complex.exp (φu (planeProj q.1) + upperSum c r m' (planeProj q.1))
    rw [Complex.exp_add, exp_upperSum h m' hp, ← hu _ hp, pullUpper_planeProj h f q hq2]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [doubleHeight_eq_upperHeight j q.2 hq2]
  have hGB : ∀ q ∈ B, G q = Complex.exp (ΨB q) := by
    intro q hq
    have hq2 : q.1 2 ≤ 0 := hq
    have hp := hprojmem q
    show f q * (∏ i, doubleAngle c i q.1 ^ (-(d i))) * ∏ j, doubleHeight c r j q.1 ^ m' j
      = Complex.exp (φl (planeProj q.1) + lowerSum c r m' (planeProj q.1)
        + nout * (2 * Real.pi * Complex.I))
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      exp_lowerSum h m' hp, ← hl _ hp, pullLower_planeProj h f q hq2]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [doubleHeight_eq_lowerHeight j q.2 hq2]
  have hAB : ∀ q ∈ A ∩ B, ΨA q = ΨB q := by
    rintro q ⟨hqA, hqB⟩
    have hq2 : q.1 2 = 0 := le_antisymm hqB hqA
    have hz : heightSq c r (planeProj q.1) = 0 := heightSq_planeProj_eq_zero q.2 hq2
    show φu (planeProj q.1) + upperSum c r m' (planeProj q.1)
      = φl (planeProj q.1) + lowerSum c r m' (planeProj q.1)
        + nout * (2 * Real.pi * Complex.I)
    rcases (heightSq_eq_zero_iff h.1).1 hz with h1 | ⟨k, hk⟩
    · rw [hnout _ (by rwa [mem_sphere, dist_zero_right]), upperSum_eq_lowerSum_of_unit h m' h1]
      ring
    · rw [hn k _ (by rwa [mem_sphere, dist_eq_norm]), upperSum_eq_lowerSum_add_of_sphere h m' hk]
      simp only [hm', hm]
      push_cast
      ring
  have hunion : A ∪ B = univ := by
    ext q
    simp only [mem_union, mem_univ, iff_true]
    exact le_total 0 (q.1 2)
  obtain ⟨Φ, hΦ, hG⟩ := HasLogOn.of_eqOn_inter hA hB hΨA.continuousOn hΨB.continuousOn
    hGA hGB hAB
  rw [hunion] at hΦ hG
  refine ⟨d, m, Φ, continuousOn_univ.1 hΦ, fun q => ?_⟩
  have hP : ∏ i, doubleAngle c i q.1 ^ d i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (doubleAngle_ne_zero h i q.2)
  have hH : ∏ j, doubleHeight c r j q.1 ^ m j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (doubleHeight_ne_zero h j q.2)
  have hGq : f q * (∏ i, doubleAngle c i q.1 ^ (-(d i)))
      * ∏ j, doubleHeight c r j q.1 ^ (-(m j)) = Complex.exp (Φ q) := hG q (mem_univ q)
  simp only [zpow_neg, Finset.prod_inv_distrib] at hGq
  rw [← hGq]
  field_simp

/-- **Independence.** A product of integer powers of the `2 g` functions `doubleAngle c i` and
`doubleHeight c r j` on the double of a disc with `g` holes is the exponential of a continuous
function only if all the exponents vanish. -/
theorem eq_zero_of_prod_zpow_eq_exp_double {c r : Fin g → ℝ} (h : IsHoleData c r)
    (d m : Fin g → ℤ) (Φ : doubleSet c r → ℂ) (hΦ : Continuous Φ)
    (heq : ∀ q : doubleSet c r, (∏ i, doubleAngle c i q.1 ^ d i)
      * (∏ j, doubleHeight c r j q.1 ^ m j) = Complex.exp (Φ q)) : d = 0 ∧ m = 0 := by
  have hΦu := continuousOn_pullUpper h hΦ
  have hΦl := continuousOn_pullLower h hΦ
  -- the equation read on the two sheets
  have hu : ∀ p ∈ holeDomain c r, (∏ i, (p - c i) ^ d i) * Complex.exp (upperSum c r m p)
      = Complex.exp (pullUpper c r Φ p) := by
    intro p hp
    rw [pullUpper_apply h Φ hp, ← heq, exp_upperSum h m hp]
    simp
  have hl : ∀ p ∈ holeDomain c r, (∏ i, (p - c i) ^ d i) * Complex.exp (lowerSum c r m p)
      = Complex.exp (pullLower c r Φ p) := by
    intro p hp
    rw [pullLower_apply h Φ hp, ← heq, exp_lowerSum h m hp]
    simp
  -- the exponents of the angle functions vanish, by the planar statement on the upper sheet
  have hd : d = 0 := by
    funext j
    refine eq_zero_of_hasLogOn_prod_zpow_sphere h.1 h.2.2 d j
      ⟨fun p => pullUpper c r Φ p - upperSum c r m p,
        (hΦu.sub (continuousOn_upperSum h m)).mono (h.sphere_subset j), fun p hp => ?_⟩
    have := hu p (h.sphere_subset j hp)
    rw [Complex.exp_sub, ← this, mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
  subst hd
  refine ⟨rfl, ?_⟩
  funext k
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul] at hu hl
  -- a vertical segment from the `k`-th circle to the unit circle
  set s : ℝ := Real.sqrt (1 - c k ^ 2) with hs
  have hck : r k ^ 2 ≤ 1 - c k ^ 2 := by
    have h1 := h.2.1 k
    have h2 := h.1 k
    have h3 := abs_nonneg (c k)
    have h4 := sq_abs (c k)
    nlinarith
  have hs2 : s ^ 2 = 1 - c k ^ 2 := Real.sq_sqrt (le_trans (sq_nonneg _) hck)
  have hrs : r k ≤ s := (Real.le_sqrt' (h.1 k)).2 hck
  let seg : ℝ → ℂ := fun y => ⟨c k, y⟩
  have hsegc : Continuous seg := continuous_mk_complex continuous_const continuous_id
  set T : Set ℂ := seg '' Icc (r k) s with hT
  have hTpre : IsPreconnected T := isPreconnected_Icc.image seg hsegc.continuousOn
  have hTD : T ⊆ holeDomain c r := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    have hy0 : 0 ≤ y := (h.1 k).le.trans hy1
    rw [mem_holeDomain_iff_factors h.1]
    refine ⟨?_, fun i => ?_⟩
    · simp only [outerFactor, seg]
      nlinarith
    · simp only [holeFactor, seg]
      by_cases hik : i = k
      · subst hik
        have := h.1 i
        nlinarith
      · have h1 := add_lt_abs_sub_of_sep h.2.2 hik
        have h2 := h.1 i
        have h3 := h.1 k
        have h4 : r i ^ 2 < (c k - c i) ^ 2 := by
          rw [← sq_abs (c k - c i), abs_sub_comm]
          exact pow_lt_pow_left₀ (by linarith) h2.le two_ne_zero
        nlinarith
  have h0T : seg (r k) ∈ T := ⟨r k, ⟨le_rfl, hrs⟩, rfl⟩
  have h1T : seg s ∈ T := ⟨s, ⟨hrs, le_rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_int_of_exp_eq hTpre ((continuousOn_upperSum h m).mono hTD)
    (hΦu.mono hTD) (fun p hp => hu p (hTD hp)) h0T
  obtain ⟨b, hb⟩ := exists_int_of_exp_eq hTpre ((continuousOn_lowerSum h m).mono hTD)
    (hΦl.mono hTD) (fun p hp => hl p (hTD hp)) h0T
  -- the upper end lies on the unit circle
  have hp1 : ‖seg s‖ = 1 := by
    rw [← outerFactor_eq_zero_iff]
    simp only [outerFactor, seg]
    linarith
  -- the lower end lies on the `k`-th circle
  have hp0 : ‖seg (r k) - c k‖ = r k := by
    rw [← holeFactor_eq_zero_iff (h.1 k)]
    simp [holeFactor, seg]
  have hz1 : heightSq c r (seg s) = 0 := (heightSq_eq_zero_iff h.1).2 (Or.inl hp1)
  have hz0 : heightSq c r (seg (r k)) = 0 := (heightSq_eq_zero_iff h.1).2 (Or.inr ⟨k, hp0⟩)
  have e1 := ha _ h1T
  have e2 := hb _ h1T
  have e3 := ha _ h0T
  have e4 := hb _ h0T
  rw [upperSum_eq_lowerSum_of_unit h m hp1, pullUpper_eq_pullLower Φ hz1, e2] at e1
  rw [upperSum_eq_lowerSum_add_of_sphere h m hp0, pullUpper_eq_pullLower Φ hz0, e4] at e3
  have hab : ((b : ℂ) - a) * (2 * Real.pi * Complex.I) = 0 := by linear_combination e1
  have hmk : ((m k : ℂ) + b - a) * (2 * Real.pi * Complex.I) = 0 := by linear_combination e3
  have hab' : (b : ℂ) - a = 0 := (mul_eq_zero.1 hab).resolve_right Complex.two_pi_I_ne_zero
  have hmk' : (m k : ℂ) + b - a = 0 := (mul_eq_zero.1 hmk).resolve_right Complex.two_pi_I_ne_zero
  have : (m k : ℂ) = 0 := by linear_combination hmk' - hab'
  exact_mod_cast this

/-- **The functions on the double modulo exponentials.** On the double of a disc with `g`
holes the `2 g` functions `doubleAngle c i` and `doubleHeight c r j` form a logarithmic basis:
the nowhere vanishing continuous functions modulo exponentials are a free abelian group of rank
`2 g`. -/
theorem isLogBasis_double {c r : Fin g → ℝ} (h : IsHoleData c r) :
    IsLogBasis (X := doubleSet c r) (ι := Fin g ⊕ Fin g)
      (Sum.elim (fun i q => doubleAngle c i q.1) (fun j q => doubleHeight c r j q.1)) := by
  refine ⟨?_, ?_, fun f hf hf0 => ?_, fun n hn => ?_⟩
  · rintro (i | j)
    · exact (continuous_doubleAngle c i).comp continuous_subtype_val
    · exact (continuous_doubleHeight c r j).comp continuous_subtype_val
  · rintro (i | j) q
    · exact doubleAngle_ne_zero h i q.2
    · exact doubleHeight_ne_zero h j q.2
  · obtain ⟨d, m, Φ, hΦ, hfq⟩ := exists_zpow_mul_exp_double h f hf hf0
    refine ⟨Sum.elim d m, Φ, hΦ, fun q => ?_⟩
    rw [hfq q, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨Φ, hΦ, hq⟩ := hn
    have key := eq_zero_of_prod_zpow_eq_exp_double h (fun i => n (Sum.inl i))
      (fun j => n (Sum.inr j)) Φ hΦ fun q => by
        rw [← hq q, Fintype.prod_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
    funext x
    rcases x with i | j
    · exact congrFun key.1 i
    · exact congrFun key.2 j

/-- **Invariance of the number of holes.** If the doubles of two discs with `g` and `g'` holes
are homeomorphic, then `g = g'`. -/
theorem eq_of_homeomorph_doubleSet {g g' : ℕ} {c r : Fin g → ℝ} {c' r' : Fin g' → ℝ}
    (h : IsHoleData c r) (h' : IsHoleData c' r') (e : doubleSet c r ≃ₜ doubleSet c' r') :
    g = g' := by
  have key := (isLogBasis_double h').card_eq_of_homeomorph e (isLogBasis_double h)
  simp only [Fintype.card_sum, Fintype.card_fin] at key
  omega

end Main

end ContinuousLog
