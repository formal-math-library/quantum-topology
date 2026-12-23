/-
Coordinates on one solid torus of a lens space, seen from the simple knot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Coordinates

/-!
# One side of the simple knot

The sphere less the circle `z = 0` is covered by the pairs of a real number `A` and a complex
number `ζ` through the point proportional to `(e^{iA}, ζ)`; the height `|z|² - |w|²` is
`(1 - |ζ|²)/(1 + |ζ|²)`, so the torus is `|ζ| = 1`.  On the side `|ζ| ≤ 1` the lifts of the simple
knot lie over the lattice `A ∈ 2π/p · ℤ`, and over `A = 0` they form one chord which meets every
radius at most once.

## Main definitions

* `FarFloer.LensBerge.IsQuotientProjection`: an open quotient of the sphere by the cyclic action.
* `FarFloer.LensBerge.sidePoint`: the point with given coordinates on one side.
* `FarFloer.LensBerge.Datum.knotSet`: the simple knot as a set.
* `FarFloer.LensBerge.Datum.sideGood`: the pairs which reach the side `|ζ| ≤ 1` radially off the
  knot.

## Main results

* `FarFloer.LensBerge.Datum.eq_lattice_of_mem_knotSet`: the knot on this side lies over the lattice.
* `FarFloer.LensBerge.Datum.chord_radius_unique`: the chord meets every radius at most once.
-/

open Set Real Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.LensBerge

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {L : Type} [TopologicalSpace L]

/-- A continuous open surjection of the sphere whose fibres are the orbits of the action with
exponents `1` and `q` of the group of order `p`. -/
structure IsQuotientProjection (p : ℕ) (q : ℤ) (f : S3 → L) : Prop where
  continuous : Continuous f
  isOpenMap : IsOpenMap f
  surjective : Function.Surjective f
  eq_iff : ∀ x y : S3, f x = f y ↔ ∃ m : ℤ,
    zc y = Complex.exp (((2 * π * m / p : ℝ) : ℂ) * Complex.I) * zc x ∧
      wc y = Complex.exp (((2 * π * (q * m) / p : ℝ) : ℂ) * Complex.I) * wc x

/-- A projection is a quotient projection. -/
theorem Projection.isQuotientProjection {p : ℕ} {q : ℤ}
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection p q oL) :
    IsQuotientProjection p q π'.toFun :=
  ⟨π'.continuous, π'.isOpenMap, π'.surjective, π'.eq_iff⟩

/-! ### Coordinates of one side -/

/-- The vector `(e^{iA}, ζ)`. -/
def sideVec (c : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[cos c.1, sin c.1, c.2.re, c.2.im]

/-- The point of the sphere in the direction of `(e^{iA}, ζ)`. -/
def sidePoint (c : ℝ × ℂ) : S3 := Schoenflies.sphereRetraction 3 (sideVec c)

/-- The vector does not vanish. -/
theorem sideVec_ne_zero (c : ℝ × ℂ) : sideVec c ≠ 0 := by
  intro h
  have h0 : sideVec c 0 = 0 := by rw [h]; rfl
  have h1 : sideVec c 1 = 0 := by rw [h]; rfl
  simp [sideVec] at h0 h1
  nlinarith [sin_sq_add_cos_sq c.1, h0, h1]

/-- The factor between the vector and the point. -/
theorem norm_sideVec (c : ℝ × ℂ) : ‖sideVec c‖ = √(1 + ‖c.2‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  congr 1
  simp [sideVec, Complex.sq_norm, Complex.normSq_apply]
  linarith [sin_sq_add_cos_sq c.1]

/-- The coordinates of the point. -/
theorem zc_wc_sidePoint (c : ℝ × ℂ) :
    zc (sidePoint c) = ((√(1 + ‖c.2‖ ^ 2))⁻¹ : ℝ) * Complex.exp (c.1 * Complex.I) ∧
      wc (sidePoint c) = ((√(1 + ‖c.2‖ ^ 2))⁻¹ : ℝ) * c.2 := by
  rw [sidePoint, Schoenflies.coe_sphereRetraction (sideVec_ne_zero c), norm_sideVec]
  constructor
  · apply Complex.ext <;> simp [zc, sideVec, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  · apply Complex.ext <;> simp [wc, sideVec]

/-- The factor is positive. -/
theorem factor_pos (ζ : ℂ) : 0 < (√(1 + ‖ζ‖ ^ 2))⁻¹ := by positivity

/-- The point depends continuously on the coordinates. -/
theorem continuous_sidePoint : Continuous sidePoint := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  have hcont : Continuous sideVec := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact ContinuousAt.comp (g := Schoenflies.sphereRetraction 3) (f := sideVec)
    (Manifold.contMDiffAt_sphereRetraction (sideVec_ne_zero c)).continuousAt hcont.continuousAt

/-- The point is off the circle `z = 0`. -/
theorem zc_sidePoint_ne_zero (c : ℝ × ℂ) : zc (sidePoint c) ≠ 0 := by
  rw [(zc_wc_sidePoint c).1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (factor_pos c.2).ne') (Complex.exp_ne_zero _)

/-- The height of the point. -/
theorem hgt_sidePoint (c : ℝ × ℂ) :
    hgt (sidePoint c) = (1 - ‖c.2‖ ^ 2) / (1 + ‖c.2‖ ^ 2) := by
  have hs : √(1 + ‖c.2‖ ^ 2) ^ 2 = 1 + ‖c.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : (0 : ℝ) < 1 + ‖c.2‖ ^ 2 := by positivity
  rw [hgt, (zc_wc_sidePoint c).1, (zc_wc_sidePoint c).2]
  simp [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, abs_of_pos (Real.sqrt_pos.2 h1),
    mul_pow, hs]
  field_simp

/-- The height is nonnegative exactly on `|ζ| ≤ 1`. -/
theorem hgt_sidePoint_nonneg_iff (c : ℝ × ℂ) : 0 ≤ hgt (sidePoint c) ↔ ‖c.2‖ ≤ 1 := by
  rw [hgt_sidePoint, le_div_iff₀ (by positivity), zero_mul, sub_nonneg,
    sq_le_one_iff_abs_le_one, abs_norm]

/-- Points off the circle `z = 0` have coordinates. -/
theorem exists_sidePoint (x : S3) (hx : zc x ≠ 0) :
    sidePoint ((zc x).arg, wc x / (‖zc x‖ : ℂ)) = x := by
  have hn : 0 < ‖zc x‖ := norm_pos_iff.2 hx
  have hsum : ‖zc x‖ ^ 2 + ‖wc x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm]; exact normSq_zc_add x
  have e : √(1 + ‖wc x / (‖zc x‖ : ℂ)‖ ^ 2) = ‖zc x‖⁻¹ := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_div, Complex.norm_real,
      norm_norm]
    field_simp
    linarith
  apply ext_zc_wc
  · rw [(zc_wc_sidePoint _).1]
    simp only [e, inv_inv]
    exact Complex.norm_mul_exp_arg_mul_I _
  · rw [(zc_wc_sidePoint _).2]
    simp only [e, inv_inv]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')]

/-- The coordinates map is open. -/
theorem isOpenMap_sidePoint : IsOpenMap sidePoint := by
  refine IsOpenMap.of_nhds_le fun c => ?_
  let g : S3 → ℝ × ℂ := fun x =>
    (c.1 + (zc x * Complex.exp (-(c.1 : ℂ) * Complex.I)).arg, wc x / (‖zc x‖ : ℂ))
  have hzc : Continuous fun x : S3 => zc x := continuous_zc.comp continuous_subtype_val
  have hwc : Continuous fun x : S3 => wc x := continuous_wc.comp continuous_subtype_val
  have hz := zc_sidePoint_ne_zero c
  have hg : ContinuousAt g (sidePoint c) := by
    have hs : zc (sidePoint c) * Complex.exp (-(c.1 : ℂ) * Complex.I) ∈ Complex.slitPlane := by
      rw [(zc_wc_sidePoint c).1, mul_assoc, ← Complex.exp_add]
      simp [Complex.slitPlane, factor_pos c.2]
    refine (continuousAt_const.add ?_).prodMk (hwc.continuousAt.div ?_ (by simpa using hz))
    · exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hs)
        (hzc.mul continuous_const).continuousAt
    · exact (Complex.continuous_ofReal.comp (continuous_norm.comp hzc)).continuousAt
  have hgc : g (sidePoint c) = c := by
    refine Prod.ext ?_ ?_
    · simp only [g]
      rw [(zc_wc_sidePoint c).1, mul_assoc, ← Complex.exp_add]
      simp [-Complex.ofReal_inv, Complex.arg_ofReal_of_nonneg (factor_pos c.2).le]
    · simp only [g]
      rw [(zc_wc_sidePoint c).1, (zc_wc_sidePoint c).2]
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (factor_pos c.2), mul_one]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (factor_pos c.2).ne')
  have hright : sidePoint ∘ g =ᶠ[𝓝 (sidePoint c)] id := by
    filter_upwards [hzc.continuousAt.eventually_ne hz] with x hx
    have he : Complex.exp (((c.1 + (zc x * Complex.exp (-(c.1 : ℂ) * Complex.I)).arg : ℝ) : ℂ) *
        Complex.I) = Complex.exp ((zc x).arg * Complex.I) := by
      have hn : ‖zc x * Complex.exp (-(c.1 : ℂ) * Complex.I)‖ = ‖zc x‖ := by
        rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 := Complex.norm_mul_exp_arg_mul_I (zc x * Complex.exp (-(c.1 : ℂ) * Complex.I))
      rw [hn] at h1
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)) ?_
      rw [Complex.norm_mul_exp_arg_mul_I, Complex.ofReal_add, add_mul, Complex.exp_add,
        mul_left_comm, h1, mul_left_comm, ← Complex.exp_add]
      simp
    refine Eq.trans ?_ (exists_sidePoint x hx)
    refine ext_zc_wc ?_ ?_
    · simp only [Function.comp_apply, g, (zc_wc_sidePoint _).1, he]
    · simp only [Function.comp_apply, g, (zc_wc_sidePoint _).2]
  calc
    𝓝 (sidePoint c) = Filter.map (sidePoint ∘ g) (𝓝 (sidePoint c)) := by
      rw [Filter.map_congr hright, Filter.map_id]
    _ ≤ Filter.map sidePoint (𝓝 c) := by
      rw [← Filter.map_map]
      exact Filter.map_mono (hg.tendsto.mono_right (le_of_eq (by rw [hgc])))

/-- The coordinates are unique up to whole turns. -/
theorem sidePoint_eq_sidePoint_iff {c c' : ℝ × ℂ} :
    sidePoint c = sidePoint c' ↔ (∃ n : ℤ, c'.1 = c.1 + 2 * π * n) ∧ c'.2 = c.2 := by
  constructor
  · intro h
    have hz := congrArg (fun x : S3 => zc x) h
    have hw := congrArg (fun x : S3 => wc x) h
    simp only [(zc_wc_sidePoint _).1, (zc_wc_sidePoint _).2] at hz hw
    have hn := congrArg norm hz
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (factor_pos c.2), abs_of_pos (factor_pos c'.2), mul_one] at hn
    rw [hn] at hz hw
    have hne : (((√(1 + ‖c'.2‖ ^ 2))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (factor_pos c'.2).ne'
    refine ⟨?_, (mul_left_cancel₀ hne hw).symm⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hne hz)
    have := congrArg Complex.im hn
    simp at this
    exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨⟨n, h1⟩, h2⟩
    refine ext_zc_wc ?_ ?_
    · rw [(zc_wc_sidePoint c).1, (zc_wc_sidePoint c').1, h2, h1]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-n, by push_cast; ring⟩
    · rw [(zc_wc_sidePoint c).2, (zc_wc_sidePoint c').2, h2]

/-- The turn of the second coordinate under `M` steps of the action. -/
def deck (p : ℕ) (q M : ℤ) : ℂ := Complex.exp (((2 * π * (q * M) / p : ℝ) : ℂ) * Complex.I)

/-- The turn of the second coordinate has modulus one. -/
theorem norm_deck (p : ℕ) (q M : ℤ) : ‖deck p q M‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- When two pairs give the same point of the lens space. -/
theorem IsQuotientProjection.side_eq_iff {p : ℕ} {q : ℤ} {f : S3 → L}
    (hf : IsQuotientProjection p q f) (hp : 0 < p) {c c' : ℝ × ℂ} :
    f (sidePoint c) = f (sidePoint c') ↔
      ∃ M : ℤ, c'.1 = c.1 + 2 * π * M / p ∧ c'.2 = deck p q M * c.2 := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have key : ∀ m : ℤ,
      zc (sidePoint (c.1 + 2 * π * m / p, deck p q m * c.2)) =
        Complex.exp (((2 * π * m / p : ℝ) : ℂ) * Complex.I) * zc (sidePoint c) ∧
      wc (sidePoint (c.1 + 2 * π * m / p, deck p q m * c.2)) =
        Complex.exp (((2 * π * (q * m) / p : ℝ) : ℂ) * Complex.I) * wc (sidePoint c) := by
    intro m
    simp only [(zc_wc_sidePoint _).1, (zc_wc_sidePoint _).2, norm_mul, norm_deck, one_mul]
    constructor
    · rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · rw [deck]; ring
  rw [hf.eq_iff]
  constructor
  · rintro ⟨m, hz, hw⟩
    have he : sidePoint (c.1 + 2 * π * m / p, deck p q m * c.2) = sidePoint c' :=
      ext_zc_wc ((key m).1.trans hz.symm) ((key m).2.trans hw.symm)
    obtain ⟨⟨n, h1⟩, h2⟩ := sidePoint_eq_sidePoint_iff.1 he
    refine ⟨m + p * n, ?_, ?_⟩
    · rw [h1]; push_cast; field_simp; ring
    · rw [h2]
      simp only [deck]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(q * n), ?_⟩
      have hp'' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      push_cast
      field_simp
      ring
  · rintro ⟨M, h1, h2⟩
    refine ⟨M, ?_⟩
    rw [show c' = (c.1 + 2 * π * M / p, deck p q M * c.2) from Prod.ext h1 h2]
    exact key M

/-! ### The knot on this side -/

namespace Datum

variable (d : Datum) (f : S3 → L)

/-- The simple knot as a set. -/
def knotSet : Set L :=
  range fun θ => f (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0))

/-- The pairs over the knot. -/
def sideKnot : Set (ℝ × ℂ) := {c | f (sidePoint c) ∈ d.knotSet f}

/-- The ratio of the radii at the height `v`. -/
def radius (v : ℝ) : ℝ := radiusW v / radiusZ v

/-- The ratio of the radii at a height in `(-1, 1]` is nonnegative. -/
theorem radius_nonneg (v : ℝ) : 0 ≤ radius v :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- A point given by height and angles, in the coordinates of this side. -/
theorem point_eq_sidePoint {v : ℝ} (hv : v ∈ Ioc (-1) 1) (A B : ℝ) :
    point v A B = sidePoint (A, radius v * Complex.exp (B * Complex.I)) := by
  have hI : v ∈ Icc (-1) 1 := Ioc_subset_Icc_self hv
  have hz : 0 < radiusZ v := Real.sqrt_pos.2 (by linarith [hv.1])
  have e : (√(1 + radius v ^ 2))⁻¹ = radiusZ v := by
    have h1 : 1 + radius v ^ 2 = (radiusZ v ^ 2)⁻¹ := by
      rw [radius, div_pow, sq_radiusW hv.2, sq_radiusZ hv.1.le]
      have : (1 + v) ≠ 0 := by linarith [hv.1]
      field_simp
      ring
    rw [h1, Real.sqrt_inv, Real.sqrt_sq hz.le, inv_inv]
  have hn : ‖(radius v : ℂ) * Complex.exp (B * Complex.I)‖ = radius v := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (radius_nonneg v)]
  refine ext_zc_wc ?_ ?_
  · rw [zc_point hI, (zc_wc_sidePoint _).1, hn, e]
  · rw [wc_point hI, (zc_wc_sidePoint _).2, hn, e]
    dsimp only
    rw [← mul_assoc, ← Complex.ofReal_mul, radius, mul_div_cancel₀ _ hz.ne']

/-- The torus in the coordinates of this side. -/
theorem point_zero_eq_sidePoint (A B : ℝ) :
    point 0 A B = sidePoint (A, Complex.exp (B * Complex.I)) := by
  rw [point_eq_sidePoint (by norm_num)]
  simp [radius, radiusW, radiusZ]

/-- The knot closes up after a period. -/
theorem core_add_two_pi {f : S3 → L} (hf : IsQuotientProjection d.p d.q f) (θ : ℝ) :
    f (point (height (θ + 2 * π) 0) (d.angleA (θ + 2 * π) 0) (d.angleB (θ + 2 * π) 0)) =
      f (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0)) := by
  have hv : height θ 0 ∈ Icc (-1) 1 := by
    simp [height]
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  rw [height_add_two_pi, (d.angle_add_two_pi θ 0).1, (d.angle_add_two_pi θ 0).2, eq_comm,
    hf.eq_iff]
  refine ⟨d.i, ?_, ?_⟩
  · rw [zc_point hv, zc_point hv, mul_left_comm _ (radiusZ (height θ 0) : ℂ), ← Complex.exp_add]
    congr 2
    simp only [riseA]
    push_cast
    ring
  · rw [wc_point hv, wc_point hv, mul_left_comm _ (radiusW (height θ 0) : ℂ), ← Complex.exp_add]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨d.e, ?_⟩
    have hp' : (d.p : ℂ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
    simp only [riseB, d.a_eq]
    push_cast
    field_simp
    ring

/-- Every point of the knot comes from one period. -/
theorem exists_mem_Ico_of_mem_knotSet {f : S3 → L} (hf : IsQuotientProjection d.p d.q f) {y : L}
    (hy : y ∈ d.knotSet f) : ∃ θ ∈ Ico 0 (2 * π),
      f (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0)) = y := by
  obtain ⟨θ, rfl⟩ := hy
  have hP : Function.Periodic
      (fun t => f (point (height t 0) (d.angleA t 0) (d.angleB t 0))) (2 * π) :=
    d.core_add_two_pi hf
  obtain ⟨t, ht, he⟩ := hP.exists_mem_Ico₀ (by positivity) θ
  exact ⟨t, ht, he.symm⟩

/-- The knot is compact. -/
theorem isCompact_knotSet {f : S3 → L} (hf : IsQuotientProjection d.p d.q f) :
    IsCompact (d.knotSet f) := by
  have hc : Continuous fun θ => f (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0)) := by
    have hh : Continuous fun θ : ℝ => height θ 0 := by
      simp only [height]
      fun_prop
    have ht : Continuous turn := contDiff_turn.continuous
    have hA : Continuous fun θ : ℝ => d.angleA θ 0 := by
      simp only [angleA, normalA, normalB]
      fun_prop
    have hB : Continuous fun θ : ℝ => d.angleB θ 0 := by
      simp only [angleB, normalA, normalB]
      fun_prop
    exact hf.continuous.comp (continuous_point.comp (hh.prodMk (hA.prodMk hB)))
  have he : d.knotSet f =
      (fun θ => f (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0))) '' Icc 0 (2 * π) := by
    refine Subset.antisymm (fun y hy => ?_) (image_subset_range _ _)
    obtain ⟨θ, hθ, h⟩ := d.exists_mem_Ico_of_mem_knotSet hf hy
    exact ⟨θ, Ico_subset_Icc_self hθ, h⟩
  rw [he]
  exact isCompact_Icc.image hc

variable {f} (hf : IsQuotientProjection d.p d.q f)
include hf

/-- On the side `|ζ| ≤ 1` the pairs over the knot lie over the lattice, on the turned chord. -/
theorem eq_lattice_of_mem_knotSet {c : ℝ × ℂ} (hc : c ∈ d.sideKnot f) (hn : ‖c.2‖ ≤ 1) :
    ∃ M : ℤ, c.1 = 2 * π * M / d.p ∧ ∃ θ ∈ Icc 0 π,
      c.2 = deck d.p d.q M * (radius (sin θ / 2) * Complex.exp ((d.riseB * turn θ : ℝ) *
        Complex.I)) := by
  obtain ⟨θ, ⟨h0, h1⟩, he⟩ := d.exists_mem_Ico_of_mem_knotSet hf hc
  have hv : height θ 0 ∈ Ioc (-1) 1 := by
    simp [height]
    constructor <;> linarith [neg_one_le_sin θ, sin_le_one θ]
  have hh : hgt (sidePoint c) = height θ 0 := by
    obtain ⟨m, hz, hw⟩ := (hf.eq_iff _ _).1 he
    have : hgt (sidePoint c) = hgt (point (height θ 0) (d.angleA θ 0) (d.angleB θ 0)) := by
      simp [hgt, hz, hw, Complex.normSq_eq_norm_sq, -Complex.ofReal_div, -Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I]
    rw [this, hgt_point (Ioc_subset_Icc_self hv)]
  have hθ : θ ≤ π := by
    by_contra hθ
    have : sin θ < 0 := by
      rw [show θ = θ - π + π by ring, sin_add_pi]
      linarith [sin_pos_of_pos_of_lt_pi (show 0 < θ - π by linarith) (by linarith)]
    have h2 := (hgt_sidePoint_nonneg_iff c).2 hn
    rw [hh] at h2
    simp [height] at h2
    linarith
  rw [d.angleA_core h0 hθ, d.angleB_core, point_eq_sidePoint hv,
    hf.side_eq_iff d.p_pos] at he
  obtain ⟨M, hA, hB⟩ := he
  refine ⟨M, by simpa using hA, θ, ⟨h0, hθ⟩, ?_⟩
  rw [hB]
  simp [height, div_eq_mul_inv]

/-- Over `A` between two neighbours of the lattice the side `|ζ| ≤ 1` is off the knot. -/
theorem notMem_of_mem_Ioo {c : ℝ × ℂ} {j : ℤ}
    (hA : c.1 ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p)) (hn : ‖c.2‖ ≤ 1) :
    c ∉ d.sideKnot f := by
  intro hc
  obtain ⟨M, hM, -⟩ := d.eq_lattice_of_mem_knotSet hf hc hn
  have hp : (0 : ℝ) < d.p := by exact_mod_cast d.p_pos
  rw [hM] at hA
  have a : (j : ℝ) < M := by
    have h := (div_lt_div_iff_of_pos_right hp).1 hA.1
    nlinarith [Real.pi_pos]
  have b : (M : ℝ) < j + 1 := by
    have h := (div_lt_div_iff_of_pos_right hp).1 hA.2
    nlinarith [Real.pi_pos]
  norm_cast at a b
  omega

/-- Over `A = 0` the knot is the chord. -/
theorem mem_chord {ζ : ℂ} (hc : ((0 : ℝ), ζ) ∈ d.sideKnot f) (hn : ‖ζ‖ ≤ 1) :
    ∃ θ ∈ Icc 0 π, ζ = radius (sin θ / 2) * Complex.exp ((d.riseB * turn θ : ℝ) * Complex.I) := by
  obtain ⟨M, hM, θ, hθ, hζ⟩ := d.eq_lattice_of_mem_knotSet hf hc hn
  have hp : (d.p : ℝ) ≠ 0 := by exact_mod_cast d.p_pos.ne'
  obtain rfl : M = 0 := by
    have : (M : ℝ) = 0 := by
      field_simp at hM
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  exact ⟨θ, hθ, by simpa [deck] using hζ⟩

/-- The chord does not pass through the middle of its disc. -/
theorem zero_notMem : ((0 : ℝ), (0 : ℂ)) ∉ d.sideKnot f := by
  intro hc
  obtain ⟨θ, -, h⟩ := d.mem_chord hf hc (by simp)
  have : radius (sin θ / 2) = 0 := by
    simpa using (congrArg norm h).symm
  simp [radius, radiusW, radiusZ, Real.sqrt_eq_zero'] at this
  rcases this with h' | h' <;> linarith [neg_one_le_sin θ, sin_le_one θ]

/-- The chord meets every radius at most once. -/
theorem chord_radius_unique {ζ : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hn : r * ‖ζ‖ ≤ 1) (hn' : r' * ‖ζ‖ ≤ 1)
    (h : ((0 : ℝ), (r : ℂ) * ζ) ∈ d.sideKnot f) (h' : ((0 : ℝ), (r' : ℂ) * ζ) ∈ d.sideKnot f) :
    (r : ℂ) * ζ = (r' : ℂ) * ζ := by
  obtain ⟨θ, hθ, e⟩ := d.mem_chord hf h (by simpa [abs_of_pos hr] using hn)
  obtain ⟨θ', hθ', e'⟩ := d.mem_chord hf h' (by simpa [abs_of_pos hr'] using hn')
  have hρ : ∀ t, 0 < radius (sin t / 2) := fun t =>
    div_pos (Real.sqrt_pos.2 (by linarith [sin_le_one t]))
      (Real.sqrt_pos.2 (by linarith [neg_one_le_sin t]))
  have hz : ζ ≠ 0 := by
    rintro rfl
    have := congrArg norm e
    simp [Complex.norm_exp_ofReal_mul_I, -Complex.ofReal_mul] at this
    exact (hρ θ).ne' (abs_eq_zero.1 this.symm)
  have ea : (ζ.arg : Real.Angle) = ((d.riseB * turn θ : ℝ) : Real.Angle) := by
    rw [← Complex.arg_real_mul ζ hr, e, Complex.arg_real_mul _ (hρ θ), Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod]
  have ea' : (ζ.arg : Real.Angle) = ((d.riseB * turn θ' : ℝ) : Real.Angle) := by
    rw [← Complex.arg_real_mul ζ hr', e', Complex.arg_real_mul _ (hρ θ'), Complex.arg_exp_mul_I,
      Real.Angle.coe_toIocMod]
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (ea.symm.trans ea')
  have hb := d.riseB_mem
  have hin : ∀ t ∈ Icc (0 : ℝ) π, turn t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rw [turn_eq_smoothTransition (by linarith [ht.1, pi_pos]) (by linarith [ht.2, pi_pos])]
    exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hk0 : k = 0 := by
    have a := hin θ hθ
    have a' := hin θ' hθ'
    have b1 : |d.riseB * turn θ - d.riseB * turn θ'| < 2 * π := by
      rw [← mul_sub, abs_mul, abs_of_pos hb.1]
      have : |turn θ - turn θ'| ≤ 1 := abs_le.2 ⟨by linarith [a.1, a'.2], by linarith [a.2, a'.1]⟩
      nlinarith [hb.2, hb.1]
    rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at b1
    have : |(k : ℝ)| < 1 := by
      by_contra hh
      nlinarith [pi_pos, abs_nonneg (k : ℝ)]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  have : θ = θ' := strictMonoOn_turn.injOn hθ hθ' (mul_left_cancel₀ hb.1.ne' hk)
  rw [e, e', this]

omit hf in
/-- The pairs from which the side `|ζ| ≤ 1` is reached radially off the knot. -/
def sideGood (f : S3 → L) : Set (ℝ × ℂ) :=
  {c | ∀ s ∈ Icc (0 : ℝ) 1, (s = 1 ∨ 1 ≤ s * ‖c.2‖) → (c.1, (s : ℂ) * c.2) ∉ d.sideKnot f}

/-- These pairs form an open set. -/
theorem isOpen_sideGood [T2Space L] : IsOpen (d.sideGood f) := by
  let C : Set ((ℝ × ℂ) × Icc (0 : ℝ) 1) := {cs | ((cs.2 : ℝ) = 1 ∨ 1 ≤ (cs.2 : ℝ) * ‖cs.1.2‖) ∧
    (cs.1.1, ((cs.2 : ℝ) : ℂ) * cs.1.2) ∈ d.sideKnot f}
  have hC : IsClosed C := by
    refine IsClosed.inter (IsClosed.union
      (isClosed_eq (f := fun cs : (ℝ × ℂ) × Icc (0 : ℝ) 1 => (cs.2 : ℝ)) (g := fun _ => 1)
        (by fun_prop) (by fun_prop))
      (isClosed_le (f := fun _ => (1 : ℝ))
        (g := fun cs : (ℝ × ℂ) × Icc (0 : ℝ) 1 => (cs.2 : ℝ) * ‖cs.1.2‖)
        (by fun_prop) (by fun_prop))) ?_
    exact (d.isCompact_knotSet hf).isClosed.preimage
      (hf.continuous.comp (continuous_sidePoint.comp (by fun_prop)))
  have he : d.sideGood f = (Prod.fst '' C)ᶜ := by
    ext c
    simp only [sideGood, mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · rintro h ⟨c', s⟩ ⟨h1, h2⟩ rfl
      exact h s s.2 h1 h2
    · intro h s hs h1 h2
      exact h (c, ⟨s, hs⟩) ⟨h1, h2⟩ rfl
  rw [he, isOpen_compl_iff]
  exact isClosedMap_fst_of_compactSpace C hC

omit hf [TopologicalSpace L] in
/-- A good pair is off the knot. -/
theorem notMem_of_sideGood {c : ℝ × ℂ} (hc : c ∈ d.sideGood f) : c ∉ d.sideKnot f := by
  have h := hc 1 ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)
  simpa using h

omit hf [TopologicalSpace L] in
/-- On the side `|ζ| ≤ 1` a pair is good exactly when it is off the knot. -/
theorem sideGood_of_norm_le_one {c : ℝ × ℂ} (hn : ‖c.2‖ ≤ 1) (hc : c ∉ d.sideKnot f) :
    c ∈ d.sideGood f := by
  intro s hs h
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · simpa [h1] using hc
  · exfalso
    rcases h with h | h
    · exact h1.ne h
    · nlinarith [norm_nonneg c.2, hs.1]

omit hf [TopologicalSpace L] in
/-- Shrinking a good pair down to the torus keeps it good. -/
theorem sideGood_smul {c : ℝ × ℂ} (hc : c ∈ d.sideGood f) {s : ℝ} (hs : s ∈ Icc 0 1)
    (h : 1 ≤ s * ‖c.2‖) : (c.1, (s : ℂ) * c.2) ∈ d.sideGood f := by
  intro t ht h'
  have hts : t * s ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
  have h2 : 1 ≤ t * s * ‖c.2‖ := by
    rcases h' with rfl | h'
    · simpa using h
    · simpa [abs_of_nonneg hs.1, mul_assoc] using h'
  simpa [mul_assoc] using hc (t * s) hts (Or.inr h2)

/-- Over `A` off the lattice a good pair has its whole radius off the knot. -/
theorem smul_notMem_of_sideGood {c : ℝ × ℂ} (hc : c ∈ d.sideGood f) {j : ℤ}
    (hA : c.1 ∈ Ioo (2 * π * j / d.p) (2 * π * (j + 1) / d.p)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (c.1, (s : ℂ) * c.2) ∉ d.sideKnot f := by
  by_cases h : 1 ≤ s * ‖c.2‖
  · exact hc s hs (Or.inr h)
  · refine d.notMem_of_mem_Ioo hf (j := j) hA ?_
    simpa [abs_of_nonneg hs.1] using (not_le.1 h).le

/-- The action carries good pairs to good pairs. -/
theorem sideGood_deck {c : ℝ × ℂ} (hc : c ∈ d.sideGood f) (M : ℤ) :
    (c.1 + 2 * π * M / d.p, deck d.p d.q M * c.2) ∈ d.sideGood f := by
  intro s hs h
  have hk : f (sidePoint (c.1, (s : ℂ) * c.2)) =
      f (sidePoint (c.1 + 2 * π * M / d.p, (s : ℂ) * (deck d.p d.q M * c.2))) :=
    (hf.side_eq_iff d.p_pos).2 ⟨M, rfl, by ring⟩
  have := hc s hs (by simpa [norm_deck] using h)
  simpa [sideKnot, hk] using this

end Datum

end FarFloer.LensBerge
