import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CriticalFamilies
import Canon.Lemmas.CobordismLow.Generic.MixedPartial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Windows which open births along the second vector to the right side

The lips of a time function `f` on the plane are the points where `∂_v f` vanishes together with
its differential, and at a lip which is a critical point `∂_x ∂_x f` should be positive.  At a
parameter at which there are finitely many lips in a compact window, a small function adds
`A (x - a)²` in narrow windows around them and leaves `∂_v f` near the lips alone.

## Main definitions

* `CobordismLow.DimensionTwo.lipsJet`: `∂_v f` and its two derivatives.
* `CobordismLow.DimensionTwo.IsLipsValid`: the condition at a point.
* `CobordismLow.DimensionTwo.lipsWindow`: one window.

## Main results

* `CobordismLow.DimensionTwo.exists_windows`: the windows at one parameter.
-/

open Set Filter Topology Function Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo

/-- The derivative along the second coordinate and the two derivatives of that derivative. -/
def lipsJet (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (mixedPartial 0 1 f z, mixedPartial 1 1 f z, mixedPartial 0 2 f z)

/-- If the point is critical with the lips jet zero, then the second derivative along the first
coordinate is positive. -/
def IsLipsValid (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  lipsJet f z = 0 → mixedPartial 1 0 f z = 0 → 0 < mixedPartial 2 0 f z

/-- The validity at the lips depends only on the function near the point. -/
theorem IsLipsValid.congr {T T' : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (h : IsLipsValid T z)
    (hT : T' =ᶠ[𝓝 z] T) : IsLipsValid T' z := by
  have e : ∀ i j, mixedPartial i j T' z = mixedPartial i j T z := fun i j ↦
    (mixedPartial_eventuallyEq hT i j).eq_of_nhds
  simpa only [IsLipsValid, lipsJet, e] using h

/-- The parameters over which the condition holds in a compact window form an open set. -/
theorem isOpen_setOf_forall_isLipsValid {P : Type*} [TopologicalSpace P]
    {f : (ℝ × ℝ) × P → ℝ} (hf : IsSmoothAlongFibres f univ) {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    IsOpen {p | ∀ z ∈ S, IsLipsValid (fun e => f (e, p)) z} := by
  have hD := continuous_mixedPartial_of_isSmoothAlongFibres hf
  have hJ : Continuous fun y : P × (ℝ × ℝ) => lipsJet (fun e => f (e, y.1)) y.2 :=
    (hD 0 1).prodMk ((hD 1 1).prodMk (hD 0 2))
  refine isOpen_iff_mem_nhds.2 fun p hp => hS.eventually_forall_of_forall_eventually fun z hz => ?_
  by_cases h1 : lipsJet (fun e => f (e, p)) z = 0
  · by_cases h2 : mixedPartial 1 0 (fun e => f (e, p)) z = 0
    · filter_upwards [((hD 2 0).tendsto (p, z)).eventually_const_lt (hp z hz h1 h2)] with y hy _ _
      exact hy
    · filter_upwards [(hD 1 0).continuousAt.eventually_ne (x := (p, z)) h2] with y hy _ h
      exact absurd h hy
  · filter_upwards [hJ.continuousAt.eventually_ne (x := (p, z)) h1] with y hy h
    exact absurd h hy

/-- A combination of smooth functions on the plane with coefficients continuous in the parameter is
smooth along the fibres. -/
theorem isSmoothAlongFibres_sum_mul {P ι : Type*} [TopologicalSpace P] [Fintype ι]
    {a : ι → P → ℝ} (ha : ∀ i, Continuous (a i)) {w : ι → ℝ × ℝ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P => ∑ i, a i q.2 * w i q.1) univ :=
  IsSmoothAlongFibres.of_contDiff_param (g := fun v : (ℝ × ℝ) × (ι → ℝ) => ∑ i, v.2 i * w i v.1)
    (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul
      ((hw i).comp contDiff_fst))
    (φ := fun p i => a i p) (continuous_pi ha) univ

/-- The cut-off of the windows: one on `[-1, 1]` and zero outside `(-2, 2)`. -/
def windowCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The square cut off. -/
def windowSquare (y : ℝ) : ℝ := y ^ 2 * windowCutoff y

/-- The square cut off is smooth. -/
theorem contDiff_windowSquare : ContDiff ℝ ∞ windowSquare :=
  (contDiff_id.pow 2).mul windowCutoff.contDiff

/-- The derivatives of a smooth function with compact support are bounded. -/
theorem exists_abs_iteratedDeriv_le {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y, |iteratedDeriv i F y| ≤ C := by
  obtain ⟨C, hC⟩ := (hF.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.2 le_top))
    |>.bounded_above_of_compact_support (hc.iteratedFDeriv i)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun y => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC y

/-- The window of radii `δ` and `η` at a point, adding `A (x - a)²` inside. -/
def lipsWindow (A δ η : ℝ) (c z : ℝ × ℝ) : ℝ :=
  A * δ ^ 2 * windowSquare (δ⁻¹ * (z.1 - c.1)) * windowCutoff (η⁻¹ * (z.2 - c.2))

/-- Windows are smooth. -/
theorem contDiff_lipsWindow (A δ η : ℝ) (c : ℝ × ℝ) : ContDiff ℝ ∞ (lipsWindow A δ η c) :=
  ((contDiff_const.mul (contDiff_windowSquare.comp
      (contDiff_const.mul (contDiff_fst.sub contDiff_const)))).mul
    (windowCutoff.contDiff.comp (contDiff_const.mul (contDiff_snd.sub contDiff_const))))

/-- The mixed derivatives of a window. -/
theorem mixedPartial_lipsWindow (A δ η : ℝ) (c : ℝ × ℝ) (i j : ℕ) (z : ℝ × ℝ) :
    mixedPartial i j (lipsWindow A δ η c) z =
      A * δ ^ 2 * ((δ⁻¹) ^ i * iteratedDeriv i windowSquare (δ⁻¹ * (z.1 - c.1))) *
        ((η⁻¹) ^ j * iteratedDeriv j windowCutoff (η⁻¹ * (z.2 - c.2))) := by
  have h := mixedPartial_mul_separable
    (G := fun x => A * δ ^ 2 * windowSquare (δ⁻¹ * (x - c.1)))
    (H := fun v => windowCutoff (η⁻¹ * (v - c.2)))
    (contDiff_const.mul (contDiff_windowSquare.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))
    (windowCutoff.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))) i j
  rw [show lipsWindow A δ η c = fun z : ℝ × ℝ =>
    (A * δ ^ 2 * windowSquare (δ⁻¹ * (z.1 - c.1))) * windowCutoff (η⁻¹ * (z.2 - c.2)) from rfl, h]
  simp only [iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_comp_sub_const i (fun x => windowSquare (δ⁻¹ * x)),
    iteratedDeriv_comp_sub_const j (fun v => windowCutoff (η⁻¹ * v)),
    iteratedDeriv_comp_const_mul (contDiff_windowSquare.of_le (WithTop.coe_le_coe.2 le_top)),
    iteratedDeriv_comp_const_mul (windowCutoff.contDiff)]

/-- Away from its centre a window and its derivatives vanish. -/
theorem mixedPartial_lipsWindow_eq_zero (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (c : ℝ × ℝ)
    (i j : ℕ) {z : ℝ × ℝ} (hz : 2 * δ < |z.1 - c.1| ∨ 2 * η < |z.2 - c.2|) :
    mixedPartial i j (lipsWindow A δ η c) z = 0 := by
  have hzero : ∀ {F : ℝ → ℝ} {y : ℝ} (k : ℕ), (∀ u, 2 < |u| → F u = 0) → 2 < |y| →
      iteratedDeriv k F y = 0 := fun {F y} k hF hy => by
    have he : F =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with u hu
      exact hF u hu
    rw [he.iteratedDeriv_eq k, iteratedDeriv_const]
    simp
  have hb : ∀ u : ℝ, 2 < |u| → windowCutoff u = 0 := fun u hu =>
    windowCutoff.zero_of_le_dist (by simpa [windowCutoff] using hu.le)
  rw [mixedPartial_lipsWindow]
  rcases hz with h | h
  · rw [hzero i (F := windowSquare) (fun u hu => by simp [windowSquare, hb u hu])
      (by rw [abs_mul, abs_inv, abs_of_pos hδ, lt_inv_mul_iff₀ hδ]; linarith)]
    simp
  · rw [hzero j (F := windowCutoff) hb
      (by rw [abs_mul, abs_inv, abs_of_pos hη, lt_inv_mul_iff₀ hη]; linarith)]
    simp

/-- In the band of its centre a window does not change the lips jet. -/
theorem lipsJet_lipsWindow_eq_zero (A : ℝ) (δ : ℝ) {η : ℝ} (hη : 0 < η) (c : ℝ × ℝ) {z : ℝ × ℝ}
    (hz : |z.2 - c.2| < η) : lipsJet (lipsWindow A δ η c) z = 0 := by
  have he : (windowCutoff : ℝ → ℝ) =ᶠ[𝓝 (η⁻¹ * (z.2 - c.2))] fun _ => (1 : ℝ) :=
    windowCutoff.eventuallyEq_one_of_mem_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hη]
      rw [inv_mul_lt_iff₀ hη]
      simpa [windowCutoff] using hz)
  simp only [lipsJet, mixedPartial_lipsWindow, he.iteratedDeriv_eq, iteratedDeriv_const]
  simp

/-- Inside a window the second derivative along the first coordinate is `2 A`. -/
theorem mixedPartial_two_lipsWindow (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (c : ℝ × ℝ)
    {z : ℝ × ℝ} (hx : |z.1 - c.1| < δ) (hv : |z.2 - c.2| < η) :
    mixedPartial 2 0 (lipsWindow A δ η c) z = 2 * A := by
  have h1 : windowCutoff (η⁻¹ * (z.2 - c.2)) = 1 := windowCutoff.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hη,
      inv_mul_le_iff₀ hη]
    simpa [windowCutoff] using hv.le)
  have he : windowSquare =ᶠ[𝓝 (δ⁻¹ * (z.1 - c.1))] fun y => y ^ 2 := by
    filter_upwards [windowCutoff.eventuallyEq_one_of_mem_ball (x := δ⁻¹ * (z.1 - c.1)) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_inv, abs_of_pos hδ,
        inv_mul_lt_iff₀ hδ]
      simpa [windowCutoff] using hx)] with y hy
    simp [windowSquare, hy]
  rw [mixedPartial_lipsWindow, he.iteratedDeriv_eq, iteratedDeriv_zero, h1]
  simp
  field_simp

/-- The mixed derivatives of a window with at most one derivative along the first coordinate are
small with `δ`. -/
theorem exists_abs_mixedPartial_lipsWindow_le (A η : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ c z i j, i ≤ 1 → j ≤ 3 →
      |mixedPartial i j (lipsWindow A δ η c) z| ≤ C * δ := by
  have hcs : HasCompactSupport windowSquare := windowCutoff.hasCompactSupport.mul_left
  choose S hS0 hS using fun i => exists_abs_iteratedDeriv_le contDiff_windowSquare hcs i
  choose R hR0 hR using fun j => exists_abs_iteratedDeriv_le
    (F := windowCutoff) windowCutoff.contDiff windowCutoff.hasCompactSupport j
  refine ⟨|A| * (S 0 + S 1) * ∑ j ∈ Finset.range 4, |η⁻¹| ^ j * R j,
    mul_nonneg (mul_nonneg (abs_nonneg A) (add_nonneg (hS0 0) (hS0 1)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hR0 j)),
    fun δ hδ c z i j hi hj => ?_⟩
  rw [mixedPartial_lipsWindow]
  have h2 : δ ^ 2 * δ⁻¹ ^ i ≤ δ := by
    interval_cases i
    · simpa [pow_two] using mul_le_of_le_one_left hδ.1.le hδ.2
    · exact le_of_eq (by field_simp)
  have h3 : S i ≤ S 0 + S 1 := by interval_cases i <;> linarith [hS0 0, hS0 1]
  have h4 : |η⁻¹| ^ j * R j ≤ ∑ k ∈ Finset.range 4, |η⁻¹| ^ k * R k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (by positivity) (hR0 k))
      (Finset.mem_range.2 (by omega))
  calc _ = |A| * (δ ^ 2 * δ⁻¹ ^ i) * |iteratedDeriv i windowSquare (δ⁻¹ * (z.1 - c.1))| *
        (|η⁻¹| ^ j * |iteratedDeriv j windowCutoff (η⁻¹ * (z.2 - c.2))|) := by
        simp only [abs_mul, abs_pow, abs_inv, abs_of_pos hδ.1]; ring
    _ ≤ |A| * δ * (S 0 + S 1) * ∑ k ∈ Finset.range 4, |η⁻¹| ^ k * R k := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg A))
          ((hS i _).trans h3) (abs_nonneg _) (mul_nonneg (abs_nonneg A) hδ.1.le))
          ((mul_le_mul_of_nonneg_left (hR j _) (by positivity)).trans h4) (by positivity)
          (mul_nonneg (mul_nonneg (abs_nonneg A) hδ.1.le) (add_nonneg (hS0 0) (hS0 1)))
    _ = _ := by ring

/-- A mixed derivative of a sum of windows. -/
theorem mixedPartial_sum_lipsWindow (A δ η : ℝ) (s : Finset (ℝ × ℝ)) (i j : ℕ) (z : ℝ × ℝ) :
    mixedPartial i j (fun y => ∑ c ∈ s, lipsWindow A δ η c y) z =
      ∑ c ∈ s, mixedPartial i j (lipsWindow A δ η c) z :=
  congrFun (mixedPartial_sum s (contDiff_lipsWindow A δ η) i j) z

/-- Around finitely many points of the plane there is a radius whose fourfold balls keep to an open
set around a closed one, or avoid the closed one, and separate different coordinates. -/
theorem exists_separating_radius {W₀ U : Set (ℝ × ℝ)} (hW₀ : IsClosed W₀) (hU : IsOpen U)
    (hWU : W₀ ⊆ U) (L : Finset (ℝ × ℝ)) :
    ∃ η > 0, ∀ c ∈ L, ((c ∈ W₀ → Metric.closedBall c (4 * η) ⊆ U) ∧
      (c ∉ W₀ → ∀ z ∈ Metric.closedBall c (4 * η), z ∉ W₀)) ∧ ∀ d ∈ L,
        (c.1 ≠ d.1 → 4 * η < |c.1 - d.1|) ∧ (c.2 ≠ d.2 → 4 * η < |c.2 - d.2|) := by
  have hsep : ∀ᶠ t : ℝ in 𝓝 0, ∀ c ∈ L, ((c ∈ W₀ → Metric.closedBall c (4 * |t|) ⊆ U) ∧
      (c ∉ W₀ → ∀ z ∈ Metric.closedBall c (4 * |t|), z ∉ W₀)) ∧ ∀ d ∈ L,
      (c.1 ≠ d.1 → 4 * |t| < |c.1 - d.1|) ∧ (c.2 ≠ d.2 → 4 * |t| < |c.2 - d.2|) := by
    refine (eventually_all_finset L).2 fun c hc => Eventually.and ?_
      ((eventually_all_finset L).2 fun d _ => Eventually.and ?_ ?_)
    · by_cases hc₀ : c ∈ W₀
      swap
      · obtain ⟨r, hr, hb⟩ :=
          Metric.nhds_basis_closedBall.mem_iff.1 (hW₀.isOpen_compl.mem_nhds hc₀)
        filter_upwards [(show Continuous fun t : ℝ => 4 * |t| by fun_prop).continuousAt
          |>.eventually_lt_const (show 4 * |(0 : ℝ)| < r by simpa using hr)] with t ht
        exact ⟨fun h => absurd h hc₀,
          fun _ z hz => hb (Metric.closedBall_subset_closedBall ht.le hz)⟩
      obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hWU hc₀))
      filter_upwards [(show Continuous fun t : ℝ => 4 * |t| by fun_prop).continuousAt
        |>.eventually_lt_const (show 4 * |(0 : ℝ)| < r by simpa using hr)] with t ht
      exact ⟨fun _ => (Metric.closedBall_subset_closedBall ht.le).trans hb,
        fun h => absurd hc₀ h⟩
    · by_cases h : c.1 = d.1
      · simp [h]
      filter_upwards [(show Continuous fun t : ℝ => 4 * |t| by fun_prop).continuousAt
        |>.eventually_lt_const (show 4 * |(0 : ℝ)| < |c.1 - d.1| by
          simpa using sub_ne_zero.2 h)] with t ht _ using ht
    · by_cases h : c.2 = d.2
      · simp [h]
      filter_upwards [(show Continuous fun t : ℝ => 4 * |t| by fun_prop).continuousAt
        |>.eventually_lt_const (show 4 * |(0 : ℝ)| < |c.2 - d.2| by
          simpa using sub_ne_zero.2 h)] with t ht _ using ht
  obtain ⟨η, hη, h⟩ := (hsep.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t)).exists.imp fun _ h => h.symm
  exact ⟨η, hη, abs_of_pos hη ▸ h⟩

/-- In the box of one of several separated centres the sum of the windows at some of the centres
has the mixed derivatives of the window of the box, if it is among them, and none otherwise. -/
theorem mixedPartial_sum_filter_lipsWindow (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hδη : δ < η / 2) (q : ℝ × ℝ → Prop) [DecidablePred q] {L : Finset (ℝ × ℝ)} {c : ℝ × ℝ}
    (hsep : ∀ d ∈ L, (c.1 ≠ d.1 → 4 * η < |c.1 - d.1|) ∧ (c.2 ≠ d.2 → 4 * η < |c.2 - d.2|))
    (hc : c ∈ L) {z : ℝ × ℝ} (hz : |z.1 - c.1| < η ∧ |z.2 - c.2| < η) (i j : ℕ) :
    mixedPartial i j (fun y => ∑ d ∈ L.filter q, lipsWindow A δ η d y) z =
      if q c then mixedPartial i j (lipsWindow A δ η c) z else 0 := by
  have hother : ∀ d ∈ L.filter q, d ≠ c → mixedPartial i j (lipsWindow A δ η d) z = 0 := by
    intro d hd hdc
    refine mixedPartial_lipsWindow_eq_zero A hδ hη d i j ?_
    by_cases h : c.1 = d.1
    · have h3 := (hsep d (Finset.mem_filter.1 hd).1).2 fun e => hdc (Prod.ext h.symm e.symm)
      exact .inr (by linarith [abs_sub_le c.2 z.2 d.2, abs_sub_comm c.2 z.2, hz.2])
    · have h3 := (hsep d (Finset.mem_filter.1 hd).1).1 h
      exact .inl (by linarith [abs_sub_le c.1 z.1 d.1, abs_sub_comm c.1 z.1, hz.1])
  rw [mixedPartial_sum_lipsWindow]
  split_ifs with hq
  · exact Finset.sum_eq_single_of_mem c (Finset.mem_filter.2 ⟨hc, hq⟩) hother
  · exact Finset.sum_eq_zero fun d hd =>
      hother d hd fun e => hq (e ▸ (Finset.mem_filter.1 hd).2)

/-- In the box of one of several separated centres the sum of the windows at the centres in `W₀`
leaves the lips jet alone, and in the narrow box it adds `2 A` to the second derivative along the
first coordinate, or nothing at points outside `W₀`. -/
theorem lips_sum_filter_lipsWindow (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hδη : δ < η / 2)
    {W₀ : Set (ℝ × ℝ)} [DecidablePred (· ∈ W₀)] {L : Finset (ℝ × ℝ)} {c : ℝ × ℝ}
    (hsep : ∀ d ∈ L, (c.1 ≠ d.1 → 4 * η < |c.1 - d.1|) ∧ (c.2 ≠ d.2 → 4 * η < |c.2 - d.2|))
    (hfar : c ∉ W₀ → ∀ z ∈ Metric.closedBall c (4 * η), z ∉ W₀) (hc : c ∈ L) {z : ℝ × ℝ}
    (hz : |z.1 - c.1| < η ∧ |z.2 - c.2| < η) :
    lipsJet (fun y => ∑ d ∈ L.filter (· ∈ W₀), lipsWindow A δ η d y) z = 0 ∧
      (|z.1 - c.1| < δ →
        mixedPartial 2 0 (fun y => ∑ d ∈ L.filter (· ∈ W₀), lipsWindow A δ η d y) z = 2 * A ∨
          z ∉ W₀ ∧
            mixedPartial 2 0 (fun y => ∑ d ∈ L.filter (· ∈ W₀), lipsWindow A δ η d y) z = 0) := by
  have hone := mixedPartial_sum_filter_lipsWindow A hδ hη hδη (· ∈ W₀) hsep hc hz
  refine ⟨?_, fun hx => ?_⟩
  · by_cases hc₀ : c ∈ W₀
    · simp only [lipsJet, hone, if_pos hc₀]
      exact lipsJet_lipsWindow_eq_zero A δ hη c hz.2
    · simp only [lipsJet, hone, if_neg hc₀]
      rfl
  · rw [hone 2 0]
    split_ifs with hc₀
    · exact .inl (mixedPartial_two_lipsWindow A hδ hη c hx hz.2)
    · exact .inr ⟨hfar hc₀ z (Metric.mem_closedBall.2 (by
        rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
        constructor <;> linarith [hz.1, hz.2])), rfl⟩

/-- Narrow windows at finitely many centres are supported in the fourfold balls around them. -/
theorem tsupport_sum_lipsWindow_subset (A : ℝ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hδη : δ < η / 2) (s : Finset (ℝ × ℝ)) :
    tsupport (fun y => ∑ c ∈ s, lipsWindow A δ η c y) ⊆ ⋃ c ∈ s, Metric.closedBall c (4 * η) := by
  refine closure_minimal (fun z hz => ?_) (s.finite_toSet.isClosed_biUnion fun c _ =>
    Metric.isClosed_closedBall)
  by_contra hzu
  simp only [mem_iUnion, not_exists] at hzu
  refine hz (Finset.sum_eq_zero fun c hc => mixedPartial_lipsWindow_eq_zero A hδ hη c 0 0 ?_)
  have := hzu c hc
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or, not_le, not_le,
    Real.dist_eq, Real.dist_eq] at this
  exact this.imp (fun h => by linarith) (fun h => by linarith)

/-- **Windows at one parameter.** Near a parameter with finitely many lips in a compact window
there is a small function, supported in a given neighbourhood of a smaller window, which at each
point either leaves the lips jet alone or changes it by less than its size, and which adds `2 A`,
in the larger window possibly nothing, to the second derivative along the first coordinate at the
lips. -/
theorem exists_windows {P : Type*} [TopologicalSpace P] {f : (ℝ × ℝ) × P → ℝ}
    (hf : IsSmoothAlongFibres f univ) {W W₀ U : Set (ℝ × ℝ)} (hW : IsCompact W) (hU : IsOpen U)
    (hW₀ : IsClosed W₀) (hWU : W₀ ⊆ U) (A : ℝ) {ε : ℝ} (hε : 0 < ε) (p : P)
    (hfin : {z | z ∈ W ∧ lipsJet (fun e => f (e, p)) z = 0}.Finite) :
    ∃ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ U ∧
      (∀ z i j, i ≤ 1 → j ≤ 3 → |mixedPartial i j w z| ≤ ε) ∧
      ∀ᶠ q in 𝓝 p, ∀ z ∈ W,
        (lipsJet w z = 0 ∨ ‖lipsJet w z‖ < ‖lipsJet (fun e => f (e, q)) z‖) ∧
        (lipsJet (fun e => f (e, q)) z = 0 → mixedPartial 2 0 w z = 2 * A ∨
          z ∉ W₀ ∧ mixedPartial 2 0 w z = 0) := by
  classical
  set L := hfin.toFinset
  -- the windows have their centres in the smaller window
  set C₀ := L.filter fun c => c ∈ W₀
  have hCL : ∀ c ∈ C₀, c ∈ L := fun c hc => (Finset.mem_filter.1 hc).1
  -- the radius `η` separates the points
  obtain ⟨η, hη, hsep⟩ := exists_separating_radius hW₀ hU hWU L
  let B : (ℝ × ℝ) → ℝ → Set (ℝ × ℝ) := fun c δ => {z | |z.1 - c.1| < δ ∧ |z.2 - c.2| < η}
  have hB : ∀ c δ, IsOpen (B c δ) := fun c δ =>
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const)
  let J : P × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun y => lipsJet (fun e => f (e, y.1)) y.2
  have hJ : Continuous J := by
    have := continuous_mixedPartial_of_isSmoothAlongFibres hf
    exact (this 0 1).prodMk ((this 1 1).prodMk (this 0 2))
  -- the lips jet is bounded below outside the boxes
  have hJ0 : Continuous fun z => ‖J (p, z)‖ := (hJ.comp (Continuous.prodMk_right p)).norm
  have hS : IsCompact (W \ ⋃ c ∈ L, B c η) := hW.diff (isOpen_biUnion fun c _ => hB c η)
  obtain ⟨σ, hσ, hlow⟩ := hS.exists_forall_le' hJ0.continuousOn (a := 0) fun z hz =>
    norm_pos_iff.2 fun h0 => hz.2 (mem_biUnion (x := z) (hfin.mem_toFinset.2 ⟨hz.1, h0⟩)
      (by simp [B, hη]))
  obtain ⟨C, hC0, hC⟩ := exists_abs_mixedPartial_lipsWindow_le A η
  obtain ⟨δ, ⟨hδη, hδε, hδσ, hδ1⟩, hδ0⟩ :=
    ((((eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity))).and
      (((show Continuous fun t : ℝ => L.card * (C * t) by fun_prop).continuousAt
        |>.eventually_le_const (show L.card * (C * 0) < ε by simpa using hε)).and
      (((show Continuous fun t : ℝ => L.card * (C * t) by fun_prop).continuousAt
        |>.eventually_lt_const (show L.card * (C * 0) < σ by simpa using hσ)).and
      (eventually_le_nhds (zero_lt_one' ℝ))))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t)).exists
  let w : ℝ × ℝ → ℝ := fun y => ∑ c ∈ C₀, lipsWindow A δ η c y
  have hw : ContDiff ℝ ∞ w := ContDiff.sum fun c _ => contDiff_lipsWindow A δ η c
  have hbound : ∀ z i j, i ≤ 1 → j ≤ 3 → |mixedPartial i j w z| ≤ L.card * (C * δ) := by
    intro z i j hi hj
    rw [mixedPartial_sum_lipsWindow]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 := Finset.sum_le_card_nsmul C₀ _ (C * δ) fun c _ => hC δ ⟨hδ0, hδ1⟩ c z i j hi hj
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_filter_le L _) (mul_nonneg hC0 hδ0.le))
  have hsupp : tsupport w ⊆ ⋃ c ∈ C₀, Metric.closedBall c (4 * η) :=
    tsupport_sum_lipsWindow_subset A hδ0 hη hδη C₀
  have hUsub : (⋃ c ∈ C₀, Metric.closedBall c (4 * η)) ⊆ U :=
    iUnion₂_subset fun c hc => (hsep c (hCL c hc)).1.1 (Finset.mem_filter.1 hc).2
  have hsmall : ∀ z, ‖lipsJet w z‖ ≤ L.card * (C * δ) := fun z => by
    simp only [lipsJet, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hbound z 0 1 (by omega) (by omega), hbound z 1 1 le_rfl (by omega),
      hbound z 0 2 (by omega) (by omega)⟩
  refine ⟨w, hw, (C₀.finite_toSet.isCompact_biUnion fun c _ =>
    isCompact_closedBall c _).of_isClosed_subset (isClosed_tsupport w) hsupp, hsupp.trans hUsub,
    fun z i j hi hj => (hbound z i j hi hj).trans hδε, ?_⟩
  refine hW.eventually_forall_of_forall_eventually
    (P := fun q z => (lipsJet w z = 0 ∨ ‖lipsJet w z‖ < ‖J (q, z)‖) ∧
      (J (q, z) = 0 → mixedPartial 2 0 w z = 2 * A ∨
        z ∉ W₀ ∧ mixedPartial 2 0 w z = 0)) fun z hz => ?_
  by_cases hzB : z ∈ ⋃ c ∈ L, B c η
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hzB
    have hbox : ∀ᶠ y : P × (ℝ × ℝ) in 𝓝 (p, z), y.2 ∈ B c η :=
      continuous_snd.continuousAt ((hB c η).mem_nhds hzc)
    have hwin : ∀ z ∈ B c η, _ := fun z hzc => lips_sum_filter_lipsWindow A hδ0 hη hδη
      (fun d hd => (hsep c hc).2 d hd) (hsep c hc).1.2 hc hzc
    by_cases hin : z ∈ B c δ
    · filter_upwards [hbox, continuous_snd.continuousAt ((hB c δ).mem_nhds hin)] with y hy hyin
      exact ⟨.inl (hwin y.2 hy).1, fun _ => (hwin y.2 hy).2 hyin.1⟩
    · have hne : J (p, z) ≠ 0 := fun h0 => by
        have hzL : z ∈ L := hfin.mem_toFinset.2 ⟨hz, h0⟩
        by_cases e : z = c
        · exact hin (e ▸ by simp [B, hδ0, hη])
        · obtain ⟨h₁, h₂⟩ : |z.1 - c.1| < η ∧ |z.2 - c.2| < η := hzc
          rcases (not_and_or.1 fun h => e (Prod.ext h.1 h.2) : z.1 ≠ c.1 ∨ z.2 ≠ c.2) with h | h
          · linarith [((hsep z hzL).2 c hc).1 h]
          · linarith [((hsep z hzL).2 c hc).2 h]
      filter_upwards [hbox, hJ.continuousAt.eventually_ne hne] with y hy hy'
      exact ⟨.inl (hwin y.2 hy).1, fun h => absurd h hy'⟩
  · have hlt : ‖lipsJet w z‖ < ‖J (p, z)‖ :=
      ((hsmall z).trans_lt hδσ).trans_le (hlow z ⟨hz, hzB⟩)
    have hwc : Continuous (lipsJet w) :=
      (contDiff_mixedPartial hw 0 1).continuous.prodMk
        ((contDiff_mixedPartial hw 1 1).continuous.prodMk (contDiff_mixedPartial hw 0 2).continuous)
    filter_upwards [((hwc.comp continuous_snd).norm.continuousAt (x := (p, z))).eventually_lt
      hJ.norm.continuousAt hlt] with y hy
    exact ⟨.inr hy, fun h => absurd hy (by simp [h])⟩

end CobordismLow.DimensionTwo
