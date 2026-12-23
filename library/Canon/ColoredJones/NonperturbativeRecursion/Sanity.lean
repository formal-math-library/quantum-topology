/-
Tests of determinations and of all-order expansions.
-/
import Canon.ColoredJones.NonperturbativeRecursion
import Canon.Lemmas.FurtherTheory.ColoredJones.TaylorExpansion
import Canon.Lemmas.Knot.FigureEightGeometricCurve.Sheet
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas

/-!
# Determinations on the plane and geometric series

On the plane with `m = ℓ = exp z` the point over `u` is `u`.  The series `∑ h^χ` is the expansion
of `1 / (1 - h)`.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff Real

namespace ColoredJones.NonperturbativeRecursionSanity

theorem mem_logRegularSet_exp (z : ℂ) : z ∈ logRegularSet Complex.exp := by
  show AnalyticAt ℂ (Complex.exp ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ∧ _
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    Function.comp_id, id_eq]
  exact ⟨analyticAt_cexp, Complex.exp_ne_zero _, by simp⟩

/-- The determination on the plane. -/
def planeDetermination : Determination Complex.exp Complex.exp where
  sheet := univ
  isOpen_sheet := isOpen_univ
  isSimplyConnected_sheet := by
    have := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace univ_nonempty
    rw [IsSimplyConnected]
    exact SimplyConnectedSpace.ofContractible _
  sheet_regular z _ := mem_logRegularSet_exp z
  logL := id
  continuousOn_logL := continuousOn_id
  exp_logL _ _ := rfl
  range := univ
  isOpen_range := isOpen_univ
  isConnected_range := isConnected_univ
  point := id
  continuousOn_point := continuousOn_id
  point_mem u _ := ⟨mem_univ _, rfl⟩

/-- Near `u = iπ` a determination passes through a point over `m = -1`. -/
theorem map_center {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ}
    (D : Determination m ℓ) (h : (π : ℂ) * Complex.I ∈ D.range) :
    m (D.point ((π : ℂ) * Complex.I)) = -1 := by
  rw [(D.point_mem _ h).2, Complex.exp_pi_mul_I]

/-- So on the plane none passes through `0` there. -/
theorem point_pi_I_ne_zero (D : Determination Complex.exp Complex.exp)
    (h : (π : ℂ) * Complex.I ∈ D.range) : D.point ((π : ℂ) * Complex.I) ≠ 0 := fun h0 => by
  have := map_center D h
  rw [h0] at this
  norm_num at this

/-- Over each value of `u` there is a point at which `log m` is a coordinate, so a constant `m` has
no determination. -/
theorem not_determination_constant :
    IsEmpty (Determination (fun _ : ℂ => (2 : ℂ)) fun _ => (1 : ℂ)) :=
  ⟨fun D => by
    obtain ⟨u, hu⟩ := D.isConnected_range.nonempty
    simpa [logRegularSet, chartAt_self_eq] using D.sheet_regular (D.point_mem u hu).1⟩

/-- `log m` is a holomorphic coordinate on the sheet, so there is no determination where `m` is the
exponential of the conjugate, though its logarithm is one to one on the plane. -/
theorem not_determination_conj :
    IsEmpty (Determination (fun z : ℂ => Complex.exp (starRingEnd ℂ z)) fun _ => (1 : ℂ)) :=
  ⟨fun D => by
    obtain ⟨u, hu⟩ := D.isConnected_range.nonempty
    have h := (D.sheet_regular (D.point_mem u hu).1).1.differentiableAt.hasDerivAt
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
      Function.comp_id, id_eq] at h
    have h1 := (Complex.conjCLE.hasFDerivAt (x := _)).comp (D.point u)
      (h.hasFDerivAt.restrictScalars ℝ)
    have h2 := (Complex.hasDerivAt_exp (D.point u)).hasFDerivAt.restrictScalars ℝ
    have e : (Complex.conjCLE ∘ fun z : ℂ => Complex.exp (starRingEnd ℂ z)) = Complex.exp :=
      funext fun z => by simp [← Complex.exp_conj]
    rw [e] at h1
    have h3 := h1.unique h2
    have ha := DFunLike.congr_fun h3 1
    have hb := DFunLike.congr_fun h3 Complex.I
    simp at ha hb
    rw [ha] at hb
    have h4 : Complex.exp (D.point u) * (2 * Complex.I) = 0 := by linear_combination -hb
    simp at h4⟩

/-- A determination picks points: its domain of `u` is not empty. -/
theorem exists_point (D : Determination Complex.exp Complex.exp) :
    ∃ u ∈ D.range, D.point u ∈ D.sheet :=
  let ⟨u, hu⟩ := D.isConnected_range.nonempty
  ⟨u, hu, (D.point_mem u hu).1⟩

/-- Nor is there one where the longitude vanishes, as `log ℓ` would be undefined there. -/
theorem not_determination_vanishing : IsEmpty (Determination Complex.exp fun _ => 0) :=
  ⟨fun D => Complex.exp_ne_zero _
    (D.exp_logL _ (D.point_mem _ D.isConnected_range.nonempty.some_mem).1)⟩

/-- The branch is unique: if the point over `u₀` is `u₀` then over each `u` of the domain it is
`u`. -/
theorem point_eq (D : Determination Complex.exp Complex.exp) {u₀ u : ℂ}
    (h₀ : u₀ ∈ D.range) (hp : D.point u₀ = u₀) (hu : u ∈ D.range) : D.point u = u := by
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  set f : ℂ → ℂ := fun v => (D.point v - v) / (2 * π * Complex.I) with hf
  have hmaps : f '' D.range ⊆ range ((↑) : ℤ → ℂ) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (D.point_mem v hv).2
    exact ⟨n, by simp only [hf]; rw [hn]; field_simp; ring⟩
  have hcont : ContinuousOn f D.range :=
    (D.continuousOn_point.sub continuousOn_id).div_const _
  have hs : (f '' D.range).Subsingleton :=
    ((countable_range _).mono hmaps).isTotallyDisconnected _ subset_rfl
      (D.isConnected_range.isPreconnected.image f hcont)
  have := hs ⟨u, hu, rfl⟩ ⟨_, h₀, rfl⟩
  simp only [hf, hp, sub_self, zero_div, div_eq_zero_iff, h2, or_false] at this
  exact sub_eq_zero.1 this

/-- A continuous function on a connected set whose exponential is `1` is constant. -/
theorem eq_of_exp_eq_one {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsPreconnected s)
    {g : α → ℂ} (hg : ContinuousOn g s) (h : ∀ x ∈ s, Complex.exp (g x) = 1) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) : g a = g b := by
  have hint : ∀ x ∈ s, ∃ n : ℤ, g x = n * (2 * π * Complex.I) := fun x hx =>
    Complex.exp_eq_one_iff.1 (h x hx)
  obtain ⟨n, hn⟩ := hint a ha
  obtain ⟨k, hk⟩ := hint b hb
  have hre : ∀ x ∈ s, ∀ j : ℤ, g x = j * (2 * π * Complex.I) → (g x).im = j * (2 * π) := by
    intro x _ j hj
    simp [hj]
  rcases lt_trichotomy n k with hlt | heq | hlt
  · exfalso
    obtain ⟨x, hx, hxv⟩ := hs.intermediate_value ha hb
      (Complex.continuous_im.comp_continuousOn hg)
      (show ((n : ℝ) * (2 * π) + π) ∈ Icc ((g a).im) ((g b).im) by
        rw [hre a ha n hn, hre b hb k hk]
        have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hlt
        constructor <;> nlinarith [Real.pi_pos])
    obtain ⟨j, hj⟩ := hint x hx
    simp only [Function.comp_apply, hre x hx j hj] at hxv
    have h2 : ((2 * j : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_pos, hxv]
    have h3 : 2 * j = 2 * n + 1 := by exact_mod_cast h2
    omega
  · rw [hn, hk, heq]
  · exfalso
    obtain ⟨x, hx, hxv⟩ := hs.intermediate_value hb ha
      (Complex.continuous_im.comp_continuousOn hg)
      (show ((k : ℝ) * (2 * π) + π) ∈ Icc ((g b).im) ((g a).im) by
        rw [hre a ha n hn, hre b hb k hk]
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hlt
        constructor <;> nlinarith [Real.pi_pos])
    obtain ⟨j, hj⟩ := hint x hx
    simp only [Function.comp_apply, hre x hx j hj] at hxv
    have h2 : ((2 * j : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_pos, hxv]
    have h3 : 2 * j = 2 * k + 1 := by exact_mod_cast h2
    omega

/-- The point over `u` inverts the coordinate: some branch of `log m` on the sheet is one to one
and takes the value `u` at it. -/
theorem exists_log_point {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ} (D : Determination m ℓ) :
    ∃ L : X → ℂ, InjOn L D.sheet ∧ (∀ p ∈ D.sheet, Complex.exp (L p) = m p) ∧
      ∀ u ∈ D.range, L (D.point u) = u := by
  obtain ⟨L, hc, hinj, hexp⟩ := D.exists_log
  obtain ⟨u₀, h₀⟩ := D.isConnected_range.nonempty
  have hg : ContinuousOn (fun u => L (D.point u) - u) D.range :=
    (hc.comp D.continuousOn_point fun u hu => (D.point_mem u hu).1).sub continuousOn_id
  have h1 : ∀ u ∈ D.range, Complex.exp (L (D.point u) - u) = 1 := fun u hu => by
    rw [Complex.exp_sub, hexp _ (D.point_mem u hu).1, (D.point_mem u hu).2,
      div_self (Complex.exp_ne_zero u)]
  refine ⟨fun p => L p - (L (D.point u₀) - u₀), fun p hp q hq h => hinj hp hq (sub_left_inj.1 h),
    fun p hp => by rw [Complex.exp_sub, hexp p hp, h1 _ h₀, div_one], fun u hu => ?_⟩
  have := eq_of_exp_eq_one D.isConnected_range.isPreconnected hg h1 hu h₀
  show L (D.point u) - (L (D.point u₀) - u₀) = u
  linear_combination this

/-- So different values of `u` have different points. -/
theorem injOn_point {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ} (D : Determination m ℓ) : InjOn D.point D.range :=
  fun u hu v hv h => by
    obtain ⟨L, -, -, hL⟩ := exists_log_point D
    rw [← hL u hu, ← hL v hv, h]

/-- A sheet is one leaf of the covering: for `m = exp (z²)` the slit plane is none, as it contains
the two points `± I` with the same value of `log m`. -/
theorem sheet_ne_slitPlane
    (D : Determination (fun z : ℂ => Complex.exp (z ^ 2)) (fun _ => (1 : ℂ))) :
    D.sheet ≠ Complex.slitPlane := by
  intro h
  obtain ⟨L, hc, hinj, hexp⟩ := D.exists_log
  have hI : Complex.I ∈ D.sheet := by rw [h]; simp [Complex.mem_slitPlane_iff]
  have hnI : -Complex.I ∈ D.sheet := by rw [h]; simp [Complex.mem_slitPlane_iff]
  have h1 := eq_of_exp_eq_one (g := fun z => L z - z ^ 2)
    D.isSimplyConnected_sheet.isPathConnected.isConnected.isPreconnected
    (hc.sub (continuous_pow 2).continuousOn)
    (fun z hz => by rw [Complex.exp_sub, hexp z hz, div_self (Complex.exp_ne_zero _)]) hI hnI
  simp only [neg_sq, sub_left_inj] at h1
  have h2 := congrArg Complex.im (hinj hI hnI h1)
  norm_num at h2

/-- A sheet has no holes, as integrals along its paths are to depend on the end points alone: a
punctured plane is none. -/
theorem sheet_ne_compl_singleton
    (D : Determination (Complex.exp : ℂ → ℂ) (fun _ => (1 : ℂ))) (c : ℂ) : D.sheet ≠ {c}ᶜ := by
  intro h
  have hs : SimplyConnectedSpace ({c}ᶜ : Set ℂ) := h ▸ D.isSimplyConnected_sheet
  have := (isOpen_compl_singleton (x := c)).locallyPathConnectedSpace
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z : ({c}ᶜ : Set ℂ) => ⟨z - c, sub_ne_zero.2 z.2⟩, by fun_prop⟩ :
      C(({c}ᶜ : Set ℂ), {z : ℂ // z ≠ 0}))
    (a₀ := ⟨c + 1, by simp⟩) (e₀ := 0) (by simp)
  have hexp : ∀ z, Complex.exp (L z) = z - c := fun z => congrArg Subtype.val (congrFun hL z)
  let γ : ℝ → ({c}ᶜ : Set ℂ) := fun t => ⟨c + Complex.exp (t * Complex.I), by simp⟩
  have hγ : Continuous fun t => L (γ t) - t * Complex.I := by
    have : Continuous γ := by fun_prop
    fun_prop
  have h1 := eq_of_exp_eq_one (g := fun t => L (γ t) - t * Complex.I) isPreconnected_univ
    hγ.continuousOn (fun t _ => by simp [Complex.exp_sub, hexp, γ]) (mem_univ 0) (mem_univ (2 * π))
  have h2 : γ (2 * π) = γ 0 := Subtype.ext (by simp [γ, Complex.exp_two_pi_mul_I])
  simp only [h2, Complex.ofReal_zero, zero_mul, sub_zero] at h1
  exact Complex.two_pi_I_ne_zero (by simpa using sub_eq_self.1 h1.symm)

/-- The determination of the abelian component `ℓ = 1` near `u = 0`, with `log ℓ = 2πik`. -/
def abelianDet (k : ℤ) : Determination Complex.exp (fun _ => (1 : ℂ)) where
  sheet := Metric.ball 0 1
  isOpen_sheet := Metric.isOpen_ball
  isSimplyConnected_sheet := by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1))
  sheet_regular z _ := mem_logRegularSet_exp z
  logL _ := k * (2 * π * Complex.I)
  continuousOn_logL := continuousOn_const
  exp_logL _ _ := Complex.exp_int_mul_two_pi_mul_I k
  range := Metric.ball 0 1
  isOpen_range := Metric.isOpen_ball
  isConnected_range := (convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  point := id
  continuousOn_point := continuousOn_id
  point_mem _ hu := ⟨hu, rfl⟩

/-- It is a determination away from `iπ`. -/
theorem pi_I_notMem_abelianDet (k : ℤ) : (π : ℂ) * Complex.I ∉ (abelianDet k).range := by
  simp [abelianDet, abs_of_pos Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- The logarithm is part of the data: on the same sheet there are different determinations. -/
theorem abelianDet_injective : Function.Injective fun k => (abelianDet k).logL 0 := fun k l h =>
  by exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero h

/-- `1 / (1 - h) ∼ ∑ h^χ` for `h = 1 / N`. -/
theorem hasAllOrderExpansion_geometric :
    HasAllOrderExpansion (fun N => 1 / (1 - (N : ℂ)⁻¹)) (fun _ => 1) (fun N => (N : ℂ)⁻¹)
      fun _ => PowerSeries.mk fun _ => 1 := by
  refine ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ),
    fun χ => ⟨1, Eventually.of_forall fun _ => by simp⟩, fun M => ?_⟩
  refine ⟨2, (eventually_ge_atTop 2).mono fun N hN => ?_⟩
  have hx : ‖((N : ℂ))⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, Complex.norm_natCast, one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hN)
  set x : ℂ := ((N : ℂ))⁻¹
  have hx1 : 1 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h] at hx
    norm_num at hx
  have hsum : 1 / (1 - x) - ∑ χ ∈ Finset.range (M + 1), x ^ χ = x ^ (M + 1) / (1 - x) := by
    rw [eq_div_iff hx1, sub_mul, div_mul_cancel₀ _ hx1, geom_sum_mul_neg]
    ring
  simp only [PowerSeries.coeff_mk, one_mul, norm_one, mul_one]
  rw [hsum, norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.2 hx1)]
  have := norm_sub_norm_le (1 : ℂ) x
  rw [norm_one] at this
  nlinarith [pow_nonneg (norm_nonneg x) (M + 1)]

/-- `1 + h` is not `1` to all orders. -/
theorem not_hasAllOrderExpansion_truncated :
    ¬HasAllOrderExpansion (fun N => 1 + (N : ℂ)⁻¹) (fun _ => 1) (fun N => (N : ℂ)⁻¹)
      fun _ => 1 := by
  intro h
  obtain ⟨E, hE⟩ := h.2.2 1
  obtain ⟨N, hN, hE'⟩ := ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (max E 0)
    |>.and hE).exists
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hE'
  simp only [PowerSeries.coeff_one, if_pos, one_ne_zero, if_false, pow_zero, mul_one, zero_mul,
    add_zero, add_sub_cancel_left, norm_one, norm_inv, Complex.norm_natCast] at hE'
  have hpos : (0 : ℝ) < N := (le_max_right E 0).trans_lt hN
  rw [inv_pow, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hpos, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hE'
  rw [one_mul, show (1 : ℕ) + 1 = 2 from rfl, sq] at hE'
  nlinarith [mul_pos hpos (sub_pos.2 ((le_max_left E 0).trans_lt hN))]

/-- The coefficients may depend on `N`. -/
theorem hasAllOrderExpansion_alternating :
    HasAllOrderExpansion (fun N => (-1 : ℂ) ^ N) (fun _ => 1) (fun N => (N : ℂ)⁻¹)
      fun N => PowerSeries.C ((-1 : ℂ) ^ N) := by
  refine ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ),
    fun χ => ⟨1, Eventually.of_forall fun N => ?_⟩, fun M => ?_⟩
  · rw [PowerSeries.coeff_C]
    split <;> simp
  refine ⟨0, Eventually.of_forall fun N => ?_⟩
  rw [Finset.sum_range_succ']
  simp [PowerSeries.coeff_C, -map_pow, -map_neg]

/-- With constant coefficients the first is the limit of the quotient. -/
theorem tendsto_of_hasAllOrderExpansion {f a h : ℕ → ℂ} {s : PowerSeries ℂ}
    (hf : HasAllOrderExpansion f a h fun _ => s) (ha : ∀ N, a N ≠ 0) :
    Tendsto (fun N => f N / a N) atTop (𝓝 (PowerSeries.constantCoeff s)) := by
  obtain ⟨E, hE⟩ := hf.2.2 0
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hE.mono fun N hN => ?_)
    (show Tendsto (fun N => E * ‖h N‖) atTop (𝓝 0) by simpa using hf.1.norm.const_mul E)
  have hpos := norm_pos_iff.2 (ha N)
  rw [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, mul_one,
    zero_add, pow_one] at hN
  rw [div_sub' (ha N), norm_div, div_le_iff₀ hpos]
  linarith

/-! ### Half planes as sheets, and prefactors

Besides the plane, the half plane `re z < 2` with `m = exp`, `ℓ = exp (2 z)` and the half plane
`re z < 0` with `m = z`, `ℓ = 1` serve as sheets. -/

open Complex

/-- In the model `m = z` the regular points for `log m` are the non-zero numbers. -/
theorem mem_logRegularSet_id (z : ℂ) : z ∈ logRegularSet (id : ℂ → ℂ) ↔ z ≠ 0 := by
  simp +contextual [logRegularSet, chartAt_self_eq, analyticAt_id]

theorem isSimplyConnected_reLT (b : ℝ) : IsSimplyConnected {z : ℂ | z.re < b} := by
  have := (convex_halfSpace_re_lt b).contractibleSpace ⟨((b - 1 : ℝ) : ℂ), by simp⟩
  exact (inferInstance : SimplyConnectedSpace {z : ℂ | z.re < b})

/-- The determination on the half plane `re z < 2` of the line with `m = exp`, `ℓ = exp (2 z)`:
the point over `u` is `u`, the branch of `log ℓ` is `2 z`. -/
def stripDet : Determination (Complex.exp : ℂ → ℂ) (fun z => Complex.exp (2 * z)) where
  sheet := {z | z.re < 2}
  isOpen_sheet := isOpen_lt Complex.continuous_re continuous_const
  isSimplyConnected_sheet := isSimplyConnected_reLT 2
  sheet_regular z _ := mem_logRegularSet_exp z
  logL z := 2 * z
  continuousOn_logL := (continuous_const.mul continuous_id).continuousOn
  exp_logL _ _ := rfl
  range := {z | z.re < 2}
  isOpen_range := isOpen_lt Complex.continuous_re continuous_const
  isConnected_range := (convex_halfSpace_re_lt 2).isConnected ⟨0, by simp⟩
  point := id
  continuousOn_point := continuousOn_id
  point_mem _ hu := ⟨hu, rfl⟩

/-- The determination on the half plane `re z < 0` of the line with `m = z`, `ℓ = 1`: the point
over `u` is `exp u`. -/
def lineDet : Determination (id : ℂ → ℂ) (fun _ => (1 : ℂ)) where
  sheet := {z | z.re < 0}
  isOpen_sheet := isOpen_lt Complex.continuous_re continuous_const
  isSimplyConnected_sheet := isSimplyConnected_reLT 0
  sheet_regular z hz := (mem_logRegularSet_id z).2 fun h => by simp [h] at hz
  exists_log := ⟨fun z => Complex.log (-z) + π * I,
    ((continuous_neg.continuousOn.clog fun z (hz : z.re < 0) =>
      Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hz))).add continuousOn_const),
    fun z (hz : z.re < 0) w (hw : w.re < 0) h => by
      have := congrArg Complex.exp h
      simp only [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_log
        (neg_ne_zero.2 (fun e : z = 0 => by simp [e] at hz)), Complex.exp_log
        (neg_ne_zero.2 (fun e : w = 0 => by simp [e] at hw)), mul_neg_one, neg_neg] at this
      exact this,
    fun z (hz : z.re < 0) => by
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 (fun e : z = 0 => by simp [e] at hz)),
        Complex.exp_pi_mul_I]
      simp⟩
  logL _ := 0
  continuousOn_logL := continuousOn_const
  exp_logL _ _ := Complex.exp_zero
  range := {u | π / 2 < u.im} ∩ {u | u.im < 3 * π / 2}
  isOpen_range := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  isConnected_range := ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isConnected
    ⟨π * I, by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  point := Complex.exp
  continuousOn_point := Complex.continuous_exp.continuousOn
  point_mem u hu := by
    refine ⟨?_, rfl⟩
    show (Complex.exp u).re < 0
    rw [Complex.exp_re]
    have hc : Real.cos u.im < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hu.1 (by have := hu.2; simp at this; linarith)
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hc

/-- The sheet is a neighbourhood of each of its points over the domain of `u`. -/
theorem sheet_mem_nhds {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ} (D : Determination m ℓ) {u : ℂ} (hu : u ∈ D.range) :
    D.sheet ∈ 𝓝 (D.point u) :=
  D.isOpen_sheet.mem_nhds (D.point_mem u hu).1

/-- The values of `u` fill a neighbourhood of each of them. -/
theorem range_mem_nhds {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ} (D : Determination m ℓ) {u : ℂ} (hu : u ∈ D.range) :
    D.range ∈ 𝓝 u :=
  D.isOpen_range.mem_nhds hu

/-- No determination passes through a critical point of `m`. -/
theorem point_ne_critical
    (D : Determination (fun z : ℂ => z ^ 2 - 1) (fun _ => (1 : ℂ))) {u : ℂ} (hu : u ∈ D.range) :
    D.point u ≠ 0 := fun h0 => by
  have h := D.sheet_regular (D.point_mem _ hu).1
  simp [logRegularSet, chartAt_self_eq, h0] at h

/-- A sheet is open: a closed half plane is none. -/
theorem sheet_ne_closed_halfPlane
    (D : Determination (Complex.exp : ℂ → ℂ) (fun _ => (1 : ℂ))) :
    D.sheet ≠ {z : ℂ | z.re ≤ 2} := by
  intro h
  have hn : D.sheet ∈ 𝓝 (2 : ℂ) := D.isOpen_sheet.mem_nhds (by simp [h])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  have hmem : (2 : ℂ) + ((r / 2 : ℝ) : ℂ) ∈ D.sheet :=
    hball (by simp [dist_eq_norm, abs_of_pos hr]; linarith)
  rw [h] at hmem
  simp at hmem
  linarith

/-- A sheet is connected: two separated half planes are none. -/
theorem sheet_ne_two_halfPlanes
    (D : Determination (Complex.exp : ℂ → ℂ) (fun _ => (1 : ℂ))) :
    D.sheet ≠ {z : ℂ | z.re < 2} ∪ {z : ℂ | 5 < z.re} := by
  intro h
  have hc : IsPreconnected D.sheet :=
    D.isSimplyConnected_sheet.isPathConnected.isConnected.isPreconnected
  rw [h] at hc
  obtain ⟨z, hz, hz'⟩ := hc _ _ (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) Subset.rfl
    ⟨0, by simp, by simp⟩ ⟨6, by simp; norm_num, by simp; norm_num⟩
  simp at hz'
  linarith [hz'.1, hz'.2]

/-- The values of `u` form a connected set: two separated half planes are none. -/
theorem range_ne_two_halfPlanes
    (D : Determination (Complex.exp : ℂ → ℂ) (fun _ => (1 : ℂ))) :
    D.range ≠ {z : ℂ | z.re < 2} ∪ {z : ℂ | 5 < z.re} := by
  intro h
  have hc : IsPreconnected D.range := D.isConnected_range.isPreconnected
  rw [h] at hc
  obtain ⟨z, hz, hz'⟩ := hc _ _ (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) Subset.rfl
    ⟨0, by simp, by simp⟩ ⟨6, by simp; norm_num, by simp; norm_num⟩
  simp at hz'
  linarith [hz'.1, hz'.2]

/-- A branch of `log ℓ` for `ℓ = 1` is one constant on the sheet. -/
theorem logL_eq_of_mem (D : Determination (id : ℂ → ℂ) (fun _ => (1 : ℂ))) :
    ∀ p ∈ D.sheet, ∀ q ∈ D.sheet, D.logL p = D.logL q := fun _ hp _ hq =>
  eq_of_exp_eq_one D.isSimplyConnected_sheet.isPathConnected.isConnected.isPreconnected
    D.continuousOn_logL D.exp_logL hp hq

/-- The remainder of the geometric series is small of the next order. -/
theorem eventually_norm_geometric_le (c : ℂ) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ‖(1 - c / N)⁻¹ - ∑ χ ∈ Finset.range (M + 1), (c / N) ^ χ‖ ≤
      2 * ‖c‖ ^ (M + 1) * ‖((N : ℂ))⁻¹‖ ^ (M + 1) := by
  filter_upwards [eventually_ge_atTop (⌈2 * ‖c‖⌉₊ + 1)] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hN
  set x : ℂ := c / N with hxdef
  have hx : ‖x‖ ≤ 1 / 2 := by
    have h1 : 2 * ‖c‖ ≤ N :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hN)
    rw [hxdef, norm_div, Complex.norm_natCast, div_le_iff₀ hN0]
    linarith
  have h2 : (1 / 2 : ℝ) ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    rw [norm_one] at this
    linarith
  have hne : (1 : ℂ) - x ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith
  have hid : (1 - x)⁻¹ - ∑ χ ∈ Finset.range (M + 1), x ^ χ = x ^ (M + 1) / (1 - x) := by
    rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne, geom_sum_mul_neg]
    ring
  have h3 : ‖c‖ ^ (M + 1) * ‖((N : ℂ))⁻¹‖ ^ (M + 1) = ‖x‖ ^ (M + 1) := by
    rw [hxdef, div_eq_mul_inv, norm_mul, mul_pow]
  rw [hid, norm_div, norm_pow, mul_assoc, h3, div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (norm_nonneg x) (M + 1)]

/-- The geometric series with any prefactor, changed at `N = 0`. -/
theorem hasAllOrderExpansion_geometric_prefactor (a : ℕ → ℂ) (c : ℂ) :
    HasAllOrderExpansion (fun N => if N = 0 then a 0 + 1 else a N * (1 - c / N)⁻¹) a
      (fun N => ((N : ℂ))⁻¹) (fun _ => PowerSeries.mk fun χ => c ^ χ) := by
  refine ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ),
    fun χ => ⟨‖c‖ ^ χ, Eventually.of_forall fun _ => by simp⟩, fun M => ?_⟩
  refine ⟨2 * ‖c‖ ^ (M + 1), ?_⟩
  filter_upwards [eventually_norm_geometric_le c M, eventually_gt_atTop 0] with N hN hpos
  simp only [if_neg hpos.ne', PowerSeries.coeff_mk]
  have hs : ∑ χ ∈ Finset.range (M + 1), c ^ χ * ((N : ℂ))⁻¹ ^ χ =
      ∑ χ ∈ Finset.range (M + 1), (c / N) ^ χ :=
    Finset.sum_congr rfl fun χ _ => by rw [div_eq_mul_inv, mul_pow]
  rw [hs, ← mul_sub, norm_mul]
  calc _ ≤ ‖a N‖ * (2 * ‖c‖ ^ (M + 1) * ‖((N : ℂ))⁻¹‖ ^ (M + 1)) :=
        mul_le_mul_of_nonneg_left hN (norm_nonneg _)
    _ = _ := by ring

/-- A sequence that decreases exponentially has the expansion zero. -/
theorem hasAllOrderExpansion_small :
    HasAllOrderExpansion (fun N => ((2 : ℂ) ^ N)⁻¹) (fun _ => 1) (fun N => ((N : ℂ))⁻¹)
      (fun _ => 0) := by
  refine ⟨tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ),
    fun χ => ⟨0, Eventually.of_forall fun _ => by simp⟩, fun M => ?_⟩
  refine ⟨1, ?_⟩
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (M + 1) (one_lt_two (α := ℝ))
  filter_upwards [ht.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with N hN hpos
  have hp : (0 : ℝ) < (N : ℝ) ^ (M + 1) := pow_pos (by exact_mod_cast hpos) _
  simp only [map_zero, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, norm_inv, norm_pow,
    norm_one, one_mul, Complex.norm_natCast, Complex.norm_ofNat, inv_pow]
  rw [inv_le_inv₀ (by positivity) hp]
  simpa using (div_le_one (by positivity : (0 : ℝ) < 2 ^ N)).1 hN

/-- Coefficients independent of `N` are unique. -/
theorem coeff_unique {f a h : ℕ → ℂ} {S T : PowerSeries ℂ}
    (hS : HasAllOrderExpansion f a h fun _ => S) (hT : HasAllOrderExpansion f a h fun _ => T)
    (ha : ∀ᶠ N in atTop, a N ≠ 0) (hne : ∀ᶠ N in atTop, h N ≠ 0)
    (h0 : Tendsto h atTop (𝓝 0)) : S = T := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨E, hE⟩ := hS.2.2 n
    obtain ⟨E', hE'⟩ := hT.2.2 n
    have hb : ∀ᶠ N in atTop,
        ‖PowerSeries.coeff n S - PowerSeries.coeff n T‖ ≤ (E + E') * ‖h N‖ := by
      filter_upwards [hE, hE', ha, hne] with N h1 h2 haN hhN
      set A := ∑ χ ∈ Finset.range (n + 1), PowerSeries.coeff χ S * h N ^ χ with hA
      set B := ∑ χ ∈ Finset.range (n + 1), PowerSeries.coeff χ T * h N ^ χ with hB
      have hd : A - B = (PowerSeries.coeff n S - PowerSeries.coeff n T) * h N ^ n := by
        rw [hA, hB, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_congr rfl fun χ hχ => by rw [ih χ (Finset.mem_range.1 hχ)]]
        ring
      have h3 : ‖a N * (A - B)‖ ≤ (E + E') * ‖a N‖ * ‖h N‖ ^ (n + 1) := by
        calc ‖a N * (A - B)‖ = ‖(f N - a N * B) - (f N - a N * A)‖ := by ring_nf
          _ ≤ ‖f N - a N * B‖ + ‖f N - a N * A‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      rw [hd, norm_mul, norm_mul, norm_pow] at h3
      have hp : 0 < ‖a N‖ * ‖h N‖ ^ n :=
        mul_pos (norm_pos_iff.2 haN) (pow_pos (norm_pos_iff.2 hhN) _)
      refine le_of_mul_le_mul_left ?_ hp
      calc _ = ‖a N‖ * (‖PowerSeries.coeff n S - PowerSeries.coeff n T‖ * ‖h N‖ ^ n) := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have hlim : Tendsto (fun N => (E + E') * ‖h N‖) atTop (𝓝 0) := by
      simpa using h0.norm.const_mul (E + E')
    have := ge_of_tendsto hlim hb
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Growing coefficients do not rescue a wrong leading term: the first error has to be `O(h)`. -/
theorem not_hasAllOrderExpansion_growing :
    ¬ HasAllOrderExpansion (fun _ => 2) (fun _ => 1) (fun N => ((N : ℂ))⁻¹)
      (fun N => 1 + PowerSeries.C (N : ℂ) * PowerSeries.X) := by
  intro h
  obtain ⟨E, hE⟩ := h.2.2 0
  have hb : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ E * ‖((N : ℂ))⁻¹‖ := by
    filter_upwards [hE] with N hN
    simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hN
  have hlim : Tendsto (fun N : ℕ => E * ‖((N : ℂ))⁻¹‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).norm.const_mul E
  exact absurd (ge_of_tendsto hlim hb) (by norm_num)

/-- The regime is `h → 0`: along a constant parameter nothing is an expansion. -/
theorem not_hasAllOrderExpansion_fixed :
    ¬ HasAllOrderExpansion (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) := fun h =>
  one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.1)

/-! ### Every regular point lies on a sheet -/

/-- The change of coordinates between two charts of a Riemann surface is analytic. -/
theorem analyticAt_transition {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {p q x : X} (hp : x ∈ (chartAt ℂ p).source)
    (hq : x ∈ (chartAt ℂ q).source) :
    AnalyticAt ℂ (chartAt ℂ p ∘ (chartAt ℂ q).symm) (chartAt ℂ q x) := by
  have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ)) (chart_mem_atlas ℂ q)
    (chart_mem_atlas ℂ p)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 : ContDiffOn ℂ ω (chartAt ℂ p ∘ (chartAt ℂ q).symm)
      ((chartAt ℂ q).symm ≫ₕ chartAt ℂ p).source := by simpa [contDiffPregroupoid] using h.1
  exact (h1.contDiffAt (((chartAt ℂ q).symm ≫ₕ chartAt ℂ p).open_source.mem_nhds
    (by simp [hq, hp]))).analyticAt

/-- Where `u` is a coordinate in one chart it is one in the chart of the point itself. -/
theorem mem_logRegularSet_of_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m : X → ℂ} {p x : X} (hx : x ∈ (chartAt ℂ p).source)
    (hf : AnalyticAt ℂ (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p x)) (h0 : m x ≠ 0)
    (hd : deriv (m ∘ (chartAt ℂ p).symm) (chartAt ℂ p x) ≠ 0) : x ∈ logRegularSet m := by
  set φ := chartAt ℂ p
  set χ := chartAt ℂ x
  have hxs : x ∈ χ.source := mem_chart_source ℂ x
  have hT : AnalyticAt ℂ (φ ∘ χ.symm) (χ x) := analyticAt_transition hx hxs
  have hT' : AnalyticAt ℂ (χ ∘ φ.symm) (φ x) := analyticAt_transition hxs hx
  have hev : (m ∘ φ.symm) ∘ (φ ∘ χ.symm) =ᶠ[𝓝 (χ x)] m ∘ χ.symm := by
    filter_upwards [((χ.symm).continuousAt (χ.map_source hxs)).preimage_mem_nhds
      (φ.open_source.mem_nhds (by rwa [χ.left_inv hxs]))] with z hz
    simp only [Function.comp_apply, φ.left_inv hz]
  have hTx : (φ ∘ χ.symm) (χ x) = φ x := by simp [χ.left_inv hxs]
  have hid : (χ ∘ φ.symm) ∘ (φ ∘ χ.symm) =ᶠ[𝓝 (χ x)] id := by
    filter_upwards [((χ.symm).continuousAt (χ.map_source hxs)).preimage_mem_nhds
      (φ.open_source.mem_nhds (by rwa [χ.left_inv hxs])),
      χ.open_target.mem_nhds (χ.map_source hxs)] with z hz hz'
    simp only [Function.comp_apply, φ.left_inv hz, χ.right_inv hz', id_eq]
  have hf' : AnalyticAt ℂ (m ∘ φ.symm) ((φ ∘ χ.symm) (χ x)) := by rwa [hTx]
  refine ⟨(hf'.comp hT).congr hev, h0, ?_⟩
  rw [← hev.deriv_eq, deriv_comp _ hf'.differentiableAt hT.differentiableAt, hTx]
  refine mul_ne_zero hd fun h => ?_
  have := hid.deriv_eq
  rw [deriv_comp _ (by rw [hTx]; exact hT'.differentiableAt) hT.differentiableAt, h, mul_zero,
    deriv_id] at this
  exact zero_ne_one this

/-- Every point where `u` is a coordinate and `ℓ` is continuous and not zero has a determination,
with either logarithm given there. -/
theorem exists_determination_at {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {m ℓ : X → ℂ} {p : X} (hp : p ∈ logRegularSet m)
    (hℓ : ∀ᶠ q in 𝓝 p, ContinuousAt ℓ q) (hℓ0 : ℓ p ≠ 0) {u₀ v₀ : ℂ}
    (hu : Complex.exp u₀ = m p) (hv : Complex.exp v₀ = ℓ p) :
    ∃ D : Determination m ℓ, (u₀ ∈ D.range ∧ D.point u₀ = p) ∧ D.logL p = v₀ := by
  obtain ⟨hf, h0, hd⟩ := hp
  set φ := chartAt ℂ p with hφ
  set f : ℂ → ℂ := m ∘ φ.symm with hfdef
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hfz : f (φ p) = m p := by simp [hfdef, φ.left_inv hps]
  set G : ℂ → ℂ := fun z => Complex.log (f z / m p) + u₀
  have hG : AnalyticAt ℂ G (φ p) :=
    ((hf.div_const (c := m p)).clog (by simp [hfz, h0])).add analyticAt_const
  have hG' : HasDerivAt G (deriv f (φ p) / m p) (φ p) := by
    simpa [G, hfz, h0] using
      ((hf.differentiableAt.hasDerivAt.div_const (m p)).clog (by simp [hfz, h0])).add_const u₀
  have hGs : HasStrictDerivAt G (deriv f (φ p) / m p) (φ p) :=
    hG'.deriv ▸ hG.hasStrictDerivAt
  let e := (hGs.hasStrictFDerivAt_equiv (div_ne_zero hd h0)).toOpenPartialHomeomorph G
  have hez : φ p ∈ e.source :=
    (hGs.hasStrictFDerivAt_equiv (div_ne_zero hd h0)).mem_toOpenPartialHomeomorph_source
  have he : ∀ z, e z = G z := fun z => congrFun
    (hGs.hasStrictFDerivAt_equiv (div_ne_zero hd h0)).toOpenPartialHomeomorph_coe z
  set ψ : OpenPartialHomeomorph X ℂ := φ ≫ₕ e
  have hψs : p ∈ ψ.source := ⟨hps, hez⟩
  have hψ : ∀ q, ψ q = G (φ q) := fun q => he (φ q)
  have hψp : ψ p = u₀ := by simp [hψ, G, hfz, h0]
  have hfc : ∀ᶠ z in 𝓝 (φ p), AnalyticAt ℂ f z ∧ f z ≠ 0 ∧ deriv f z ≠ 0 :=
    hf.eventually_analyticAt.and ((hf.continuousAt.eventually_ne (by rwa [hfz])).and
      (hf.deriv.continuousAt.eventually_ne hd))
  have hgood : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ (AnalyticAt ℂ f (φ q) ∧ f (φ q) ≠ 0 ∧
      deriv f (φ q) ≠ 0) ∧ ContinuousAt ℓ q ∧ ℓ q / ℓ p ∈ Complex.slitPlane :=
    Filter.Eventually.and (φ.open_source.mem_nhds hps) (((φ.continuousAt hps).eventually hfc).and
      (hℓ.and ((hℓ.self_of_nhds.div_const _).preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds (by simp [hℓ0])))))
  have hback : ∀ᶠ w in 𝓝 u₀, w ∈ ψ.target ∧ (ψ.symm w ∈ φ.source ∧
      (AnalyticAt ℂ f (φ (ψ.symm w)) ∧ f (φ (ψ.symm w)) ≠ 0 ∧ deriv f (φ (ψ.symm w)) ≠ 0) ∧
      ContinuousAt ℓ (ψ.symm w) ∧ ℓ (ψ.symm w) / ℓ p ∈ Complex.slitPlane) := by
    rw [← hψp]
    exact Filter.Eventually.and (ψ.open_target.mem_nhds (ψ.map_source hψs))
      ((ψ.continuousAt_symm (ψ.map_source hψs)).eventually (by rwa [ψ.left_inv hψs]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hback
  set B := Metric.ball u₀ ε
  have hBt : B ⊆ ψ.target := fun w hw => (hball w hw).1
  have hmV : ∀ q ∈ ψ.symm '' B, q ∈ ψ.source ∧ ψ q ∈ B := by
    rintro q ⟨w, hw, rfl⟩
    exact ⟨ψ.map_target (hBt hw), by rwa [ψ.right_inv (hBt hw)]⟩
  have hexp : ∀ q ∈ ψ.symm '' B, Complex.exp (ψ q) = m q := by
    rintro q ⟨w, hw, rfl⟩
    obtain ⟨-, hsrc, ⟨-, hne, -⟩, -⟩ := hball w hw
    simp only [hψ, G]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hne h0), hu, div_mul_cancel₀ _ h0]
    simp [hfdef, φ.left_inv hsrc]
  refine ⟨{
    sheet := ψ.symm '' B
    isOpen_sheet := ψ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
    isSimplyConnected_sheet := by
      have := (convex_ball u₀ ε).contractibleSpace ⟨u₀, Metric.mem_ball_self hε⟩
      have hsc : SimplyConnectedSpace B := SimplyConnectedSpace.ofContractible _
      exact (ψ.symm.homeomorphOfImageSubsetSource hBt rfl).symm.toHomotopyEquiv.simplyConnectedSpace
    sheet_regular := by
      rintro q ⟨w, hw, rfl⟩
      obtain ⟨-, hsrc, ⟨ha, hne, hder⟩, -⟩ := hball w hw
      exact mem_logRegularSet_of_chart hsrc ha
        (by simpa [hfdef, φ.left_inv hsrc] using hne) hder
    exists_log := ⟨ψ, ψ.continuousOn.mono fun q hq => (hmV q hq).1,
      ψ.injOn.mono fun q hq => (hmV q hq).1, hexp⟩
    logL := fun q => Complex.log (ℓ q / ℓ p) + v₀
    continuousOn_logL := by
      rintro q ⟨w, hw, rfl⟩
      obtain ⟨-, -, -, hc, hs⟩ := hball w hw
      exact ((hc.div_const _).clog hs).add_const _ |>.continuousWithinAt
    exp_logL := by
      rintro q ⟨w, hw, rfl⟩
      obtain ⟨-, -, -, -, hs⟩ := hball w hw
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hs), hv,
        div_mul_cancel₀ _ hℓ0]
    range := B
    isOpen_range := Metric.isOpen_ball
    isConnected_range := (convex_ball _ _).isConnected ⟨_, Metric.mem_ball_self hε⟩
    point := ψ.symm
    continuousOn_point := ψ.continuousOn_symm.mono hBt
    point_mem := fun w hw => ⟨mem_image_of_mem _ hw, by
      rw [← hexp _ (mem_image_of_mem _ hw), ψ.right_inv (hBt hw)]⟩ },
    ⟨Metric.mem_ball_self hε, ?_⟩, ?_⟩
  · show ψ.symm u₀ = p
    rw [← hψp, ψ.left_inv hψs]
  · show Complex.log (ℓ p / ℓ p) + v₀ = v₀
    simp [hℓ0]

open Knot.FigureEightSurface in
/-- The geometric determination of the figure-eight knot: near `u = iπ` on the genus 3 surface of
`w² = (m⁴ + m² + 1) (m⁴ - 3 m² + 1)`, the geometric component of its A-polynomial, with
`log ℓ = iπ` at the point of the complete structure. -/
theorem exists_determination_figureEight :
    ∃ D : Determination Knot.FigureEightSurface.meridian Knot.FigureEightSurface.longitude,
      (π * Complex.I ∈ D.range ∧ D.point (π * Complex.I) = complete) ∧
        D.logL (D.point (π * Complex.I)) = π * Complex.I := by
  obtain ⟨r, V, g, hr, hV, -, hreg, hLc, -, -, hg1, hgV⟩ := exists_sheet
  have hc : complete ∈ V := hg1 ▸ (hgV (-1) (Metric.mem_ball_self hr)).1
  have hl : Knot.FigureEightSurface.longitude complete = -1 := by
    rw [complete, longitude_point, longitudeValue, longitudePoly]
    norm_num
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := exists_determination_at
    (ℓ := Knot.FigureEightSurface.longitude) (u₀ := π * Complex.I) (v₀ := π * Complex.I)
    (hreg hc) (by filter_upwards [hV.mem_nhds hc] with q hq
                  exact hLc.continuousAt (hV.mem_nhds hq))
    (by rw [hl]; norm_num) (by rw [Complex.exp_pi_mul_I]; rfl)
    (by rw [Complex.exp_pi_mul_I, hl])
  exact ⟨D, ⟨h1, h2⟩, by rw [h2, h3]⟩

/-! ### Bounded coefficients, products, and the form of the generalised volume conjecture -/

/-- The coefficients are bounded, so what has an expansion is at most of the size of the
prefactor: `N` has none against `1`. -/
theorem not_hasAllOrderExpansion_unbounded (S : ℕ → PowerSeries ℂ) :
    ¬ HasAllOrderExpansion (fun N => (N : ℂ)) (fun _ => 1) (fun N => ((N : ℂ))⁻¹) S := by
  intro h
  obtain ⟨E₀, hE₀⟩ := h.2.1 0
  obtain ⟨E, hE⟩ := h.2.2 0
  have hlim : Tendsto (fun N : ℕ => E * ‖((N : ℂ))⁻¹‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).norm.const_mul E
  obtain ⟨N, hN, h0, h1, h2⟩ := ((((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (E₀ + 1)).and (hE₀.and (hE.and (hlim.eventually (gt_mem_nhds one_pos)))))).exists
  have h3 := norm_le_norm_add_norm_sub' (N : ℂ) (PowerSeries.coeff 0 (S N))
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, one_mul, pow_one, norm_one] at h1
  rw [Complex.norm_natCast] at h3
  linarith

/-- What has an expansion is at most a constant times the prefactor. -/
theorem exists_norm_le {f a h : ℕ → ℂ} {S : ℕ → PowerSeries ℂ}
    (hS : HasAllOrderExpansion f a h S) : ∃ K, 0 ≤ K ∧ ∀ᶠ N in atTop, ‖f N‖ ≤ K * ‖a N‖ := by
  obtain ⟨E₀, hE₀⟩ := hS.2.1 0
  obtain ⟨E, hE⟩ := hS.2.2 0
  refine ⟨|E₀| + |E|, by positivity, ?_⟩
  filter_upwards [hE₀, hE, hS.1.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))]
    with N h0 h1 hh
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1
  calc ‖f N‖ ≤ ‖a N * PowerSeries.coeff 0 (S N)‖ + ‖f N - a N * PowerSeries.coeff 0 (S N)‖ :=
        norm_le_norm_add_norm_sub' _ _
    _ ≤ ‖a N‖ * |E₀| + |E| * ‖a N‖ * 1 := by
        rw [norm_mul]
        refine add_le_add (mul_le_mul_of_nonneg_left (h0.trans (le_abs_self _)) (norm_nonneg _))
          (h1.trans ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) hh.le
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The product of two sums up to order `M` is the sum of the product up to that order, up to the
next order. -/
theorem exists_bound_mul_sum {h : ℕ → ℂ} {S T : ℕ → PowerSeries ℂ} (hh : Tendsto h atTop (𝓝 0))
    (hS : ∀ χ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (S N)‖ ≤ E)
    (hT : ∀ χ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (T N)‖ ≤ E) (M : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ N in atTop,
      ‖∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ‖ ≤ K ∧
      ‖(∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ) *
          (∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (T N) * h N ^ χ) -
        ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N * T N) * h N ^ χ‖ ≤
        K * ‖h N‖ ^ (M + 1) := by
  choose E hE using hS
  choose F hF using hT
  set A := ∑ i ∈ Finset.range (M + 1), |E i|
  set B := ∑ i ∈ Finset.range (M + 1), |F i|
  refine ⟨A + A * B, by positivity, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range (M + 1))).2 fun i _ => hE i,
    (Filter.eventually_all_finset (Finset.range (M + 1))).2 fun i _ => hF i,
    hh.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))] with N hs ht h1
  set x := h N
  set s := fun i => PowerSeries.coeff i (S N)
  set t := fun i => PowerSeries.coeff i (T N)
  have hx : ∀ i, ‖x‖ ^ i ≤ 1 := fun i => pow_le_one₀ (norm_nonneg _) h1.le
  have hA : (0 : ℝ) ≤ A := by positivity
  constructor
  · refine (norm_sum_le _ _).trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow]
    simpa using mul_le_mul ((hs i hi).trans (le_abs_self _)) (hx i) (by positivity) (abs_nonneg _)
  have hprod : ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N * T N) * x ^ χ =
      ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1 - i), s i * x ^ i * (t j * x ^ j) := by
    rw [← Finset.sum_range_diag_flip (M + 1) fun i j => s i * x ^ i * (t j * x ^ j)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn : x ^ n = x ^ i * x ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 hi))]
    rw [hn]
    ring
  rw [hprod, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i ∈ Finset.range (M + 1), |E i| * (B * ‖x‖ ^ (M + 1)) := ?_
    _ ≤ (A + A * B) * ‖x‖ ^ (M + 1) := by
        rw [← Finset.sum_mul, add_mul, ← mul_assoc]
        exact le_add_of_nonneg_left (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← Finset.sum_sdiff (Finset.range_mono (Nat.sub_le (M + 1) i)), add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have hi' := (hs i hi).trans (le_abs_self _)
  calc _ ≤ ∑ j ∈ Finset.range (M + 1) \ Finset.range (M + 1 - i),
        |E i| * (|F j| * ‖x‖ ^ (M + 1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
        have hj' := (ht j (Finset.mem_range.2 hj.1)).trans (le_abs_self _)
        have hp : ‖x‖ ^ i * ‖x‖ ^ j ≤ ‖x‖ ^ (M + 1) := by
          rw [← pow_add]
          exact pow_le_pow_of_le_one (norm_nonneg _) h1.le (by omega)
        calc ‖s i * x ^ i * (t j * x ^ j)‖ = ‖s i‖ * (‖t j‖ * (‖x‖ ^ i * ‖x‖ ^ j)) := by
              simp only [norm_mul, norm_pow]; ring
          _ ≤ _ := mul_le_mul hi' (mul_le_mul hj' hp (by positivity) (abs_nonneg _))
              (by positivity) (abs_nonneg _)
    _ ≤ ∑ j ∈ Finset.range (M + 1), |E i| * (|F j| * ‖x‖ ^ (M + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun j _ _ => by positivity
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- The coefficients of a product are bounded. -/
theorem exists_bound_coeff_mul {S T : ℕ → PowerSeries ℂ}
    (hS : ∀ χ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (S N)‖ ≤ E)
    (hT : ∀ χ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (T N)‖ ≤ E) (χ : ℕ) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop, ‖PowerSeries.coeff χ (S N * T N)‖ ≤ E := by
  choose E hE using hS
  choose F hF using hT
  refine ⟨∑ ij ∈ Finset.HasAntidiagonal.antidiagonal χ, |E ij.1| * |F ij.2|, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.HasAntidiagonal.antidiagonal χ)).2
    fun ij _ => (hE ij.1).and (hF ij.2)] with N h
  rw [PowerSeries.coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij => ?_)
  rw [norm_mul]
  exact mul_le_mul ((h ij hij).1.trans (le_abs_self _)) ((h ij hij).2.trans (le_abs_self _))
    (norm_nonneg _) (abs_nonneg _)

/-- Expansions multiply: a product has the product prefactor and the product series. -/
theorem hasAllOrderExpansion_mul {f g a b h : ℕ → ℂ} {S T : ℕ → PowerSeries ℂ}
    (hf : HasAllOrderExpansion f a h S) (hg : HasAllOrderExpansion g b h T) :
    HasAllOrderExpansion (fun N => f N * g N) (fun N => a N * b N) h (fun N => S N * T N) := by
  refine ⟨hf.1, exists_bound_coeff_mul hf.2.1 hg.2.1, fun M => ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_bound_mul_sum hf.1 hf.2.1 hg.2.1 M
  obtain ⟨L, hL0, hL⟩ := exists_norm_le hg
  obtain ⟨E, hE⟩ := hf.2.2 M
  obtain ⟨F, hF⟩ := hg.2.2 M
  refine ⟨|E| * L + K * |F| + K, ?_⟩
  filter_upwards [hK, hL, hE, hF] with N ⟨h1, h2⟩ h3 h4 h5
  set P := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ
  set Q := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (T N) * h N ^ χ
  set R := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N * T N) * h N ^ χ
  have h4' : ‖f N - a N * P‖ ≤ |E| * ‖a N‖ * ‖h N‖ ^ (M + 1) := h4.trans (by
    gcongr; exact le_abs_self _)
  have h5' : ‖g N - b N * Q‖ ≤ |F| * ‖b N‖ * ‖h N‖ ^ (M + 1) := h5.trans (by
    gcongr; exact le_abs_self _)
  calc ‖f N * g N - a N * b N * R‖ = ‖(f N - a N * P) * g N +
        (a N * P * (g N - b N * Q) + a N * b N * (P * Q - R))‖ := by ring_nf
    _ ≤ ‖f N - a N * P‖ * ‖g N‖ +
        (‖a N‖ * ‖P‖ * ‖g N - b N * Q‖ + ‖a N‖ * ‖b N‖ * ‖P * Q - R‖) := by
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ((norm_add_le _ _).trans ?_))
        simp
    _ ≤ |E| * ‖a N‖ * ‖h N‖ ^ (M + 1) * (L * ‖b N‖) +
        (‖a N‖ * K * (|F| * ‖b N‖ * ‖h N‖ ^ (M + 1)) +
          ‖a N‖ * ‖b N‖ * (K * ‖h N‖ ^ (M + 1))) := by gcongr
    _ = _ := by rw [norm_mul]; ring

/-- An expansion against a quantity with an expansion is one against its prefactor, with the
product of the series: this is how `C_ħ B(u) J^np` is expanded when `C_ħ` has the form of the
generalised volume conjecture. -/
theorem hasAllOrderExpansion_trans {f g a h : ℕ → ℂ} {S T : ℕ → PowerSeries ℂ}
    (hf : HasAllOrderExpansion f g h T) (hg : HasAllOrderExpansion g a h S) :
    HasAllOrderExpansion f a h (fun N => T N * S N) := by
  refine ⟨hf.1, exists_bound_coeff_mul hf.2.1 hg.2.1, fun M => ?_⟩
  obtain ⟨K, hK0, hK⟩ := exists_bound_mul_sum hf.1 hf.2.1 hg.2.1 M
  obtain ⟨L, hL0, hL⟩ := exists_norm_le hg
  obtain ⟨E, hE⟩ := hf.2.2 M
  obtain ⟨F, hF⟩ := hg.2.2 M
  refine ⟨|E| * L + K * |F| + K, ?_⟩
  filter_upwards [hK, hL, hE, hF] with N ⟨h1, h2⟩ h3 h4 h5
  set P := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (T N) * h N ^ χ
  set Q := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (S N) * h N ^ χ
  set R := ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (T N * S N) * h N ^ χ
  have h4' : ‖f N - g N * P‖ ≤ |E| * ‖g N‖ * ‖h N‖ ^ (M + 1) := h4.trans (by
    gcongr; exact le_abs_self _)
  have h5' : ‖g N - a N * Q‖ ≤ |F| * ‖a N‖ * ‖h N‖ ^ (M + 1) := h5.trans (by
    gcongr; exact le_abs_self _)
  calc ‖f N - a N * R‖ = ‖(f N - g N * P) + (P * (g N - a N * Q) + a N * (P * Q - R))‖ := by
        ring_nf
    _ ≤ ‖f N - g N * P‖ + (‖P‖ * ‖g N - a N * Q‖ + ‖a N‖ * ‖P * Q - R‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
        simp
    _ ≤ |E| * (L * ‖a N‖) * ‖h N‖ ^ (M + 1) +
        (K * (|F| * ‖a N‖ * ‖h N‖ ^ (M + 1)) + ‖a N‖ * (K * ‖h N‖ ^ (M + 1))) := by
        refine add_le_add (h4'.trans ?_) (by gcongr)
        gcongr
    _ = _ := by ring

/-- `exp (j h)` has the expansion `∑ (j h)^χ / χ!`. -/
theorem hasAllOrderExpansion_exp {h : ℕ → ℂ} (hh : Tendsto h atTop (𝓝 0)) (j : ℂ) :
    HasAllOrderExpansion (fun N => Complex.exp (j * h N)) (fun _ => 1) h
      (fun _ => PowerSeries.rescale j (PowerSeries.exp ℂ)) := by
  refine ⟨hh, fun χ => ⟨_, Eventually.of_forall fun _ => le_rfl⟩, fun M => ?_⟩
  refine ⟨‖j‖ ^ (M + 1) * ((M + 2 : ℕ) * (((M + 1).factorial : ℝ) * (M + 1 : ℕ))⁻¹), ?_⟩
  have hj : Tendsto (fun N => ‖j * h N‖) atTop (𝓝 0) := by simpa using (hh.const_mul j).norm
  filter_upwards [hj.eventually (gt_mem_nhds one_pos)] with N hN
  have hs : ∑ χ ∈ Finset.range (M + 1),
      PowerSeries.coeff χ (PowerSeries.rescale j (PowerSeries.exp ℂ)) * h N ^ χ =
        ∑ χ ∈ Finset.range (M + 1), (j * h N) ^ χ / (χ.factorial : ℂ) :=
    Finset.sum_congr rfl fun χ _ => by
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_pow]
      simp
      ring
  rw [one_mul, hs, norm_one, mul_one]
  refine (Complex.exp_bound hN.le (Nat.succ_pos M)).trans (le_of_eq ?_)
  rw [norm_mul, mul_pow, Nat.succ_eq_add_one]
  push_cast
  ring

/-- The form in the generalised volume conjecture: `ħ^(δ/2) exp (∑_χ j_χ ħ^χ)`, `χ ≥ -1`, with
the part `χ ≥ 0` any function `g` analytic at `0`, has an expansion against
`ħ^(δ/2) exp (j₋₁/ħ)` by coefficients independent of `N`, the first of them `exp j₀ ≠ 0`. -/
theorem hasAllOrderExpansion_volumeForm {h : ℕ → ℂ} {g : ℂ → ℂ} (hh : Tendsto h atTop (𝓝 0))
    (hg : AnalyticAt ℂ g 0) (δ : ℤ) (c : ℂ) :
    ∃ S : PowerSeries ℂ, PowerSeries.constantCoeff S = Complex.exp (g 0) ∧
      HasAllOrderExpansion (fun N => h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N + g (h N)))
        (fun N => h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N)) h (fun _ => S) :=
  ⟨FurtherTheory.taylorSeriesAtZero fun y => Complex.exp (g y),
    FurtherTheory.constantCoeff_taylorSeriesAtZero _, hh,
    fun _ => ⟨_, Eventually.of_forall fun _ => le_rfl⟩,
    (FurtherTheory.exists_expansion_bound_exp hg hh δ c).2⟩

/-- Along a subsequence an expansion stays one. -/
theorem hasAllOrderExpansion_comp {f a h : ℕ → ℂ} {S : ℕ → PowerSeries ℂ} {φ : ℕ → ℕ}
    (hS : HasAllOrderExpansion f a h S) (hφ : Tendsto φ atTop atTop) :
    HasAllOrderExpansion (f ∘ φ) (a ∘ φ) (h ∘ φ) (S ∘ φ) :=
  ⟨hS.1.comp hφ, fun χ => let ⟨E, hE⟩ := hS.2.1 χ; ⟨E, hφ.eventually hE⟩,
    fun M => let ⟨E, hE⟩ := hS.2.2 M; ⟨E, hφ.eventually hE⟩⟩

/-- Coefficients periodic in `N`, as on the subsequences `ħ = iπ/k` with `k` in a congruence
class, are unique. -/
theorem coeff_unique_periodic {f a h : ℕ → ℂ} {S T : ℕ → PowerSeries ℂ} {k : ℕ} (hk : 0 < k)
    (hSk : Function.Periodic S k) (hTk : Function.Periodic T k)
    (hS : HasAllOrderExpansion f a h S) (hT : HasAllOrderExpansion f a h T)
    (ha : ∀ᶠ N in atTop, a N ≠ 0) (hne : ∀ᶠ N in atTop, h N ≠ 0) : S = T := by
  funext i
  have hφ : Tendsto (fun n => i + n * k) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hk).trans (Nat.le_add_left _ _))
      tendsto_id
  have e : ∀ {R : ℕ → PowerSeries ℂ}, Function.Periodic R k →
      R ∘ (fun n => i + n * k) = fun _ => R i := fun hR => funext fun n => hR.nat_mul n i
  have h1 := hasAllOrderExpansion_comp hS hφ
  have h2 := hasAllOrderExpansion_comp hT hφ
  rw [e hSk] at h1
  rw [e hTk] at h2
  exact coeff_unique h1 h2 (hφ.eventually ha) (hφ.eventually hne) h1.1

end ColoredJones.NonperturbativeRecursionSanity

end
