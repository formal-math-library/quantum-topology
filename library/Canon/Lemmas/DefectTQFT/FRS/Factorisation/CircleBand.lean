/-
Coordinates in the band of a collar of a circle to cut along.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The band of a collar of a circle

The collar of a circle to cut along is read by the angle `φ` around the circle and the height
`a = 2 z / r` in units of half the width `r` of a thinner band.  In these coordinates a band holds
one strand which changes its angle from `π` below to `0` above.

## Main definitions

* `DefectTQFT.FRS.annulusPoint φ z`: the point of the sphere at the angle `φ` and height `z`.
* `DefectTQFT.FRS.bandMap f r (φ, a)`: the point of the band.
* `DefectTQFT.FRS.bandSet f r s`: the band `|a| ≤ s`.
* `DefectTQFT.FRS.crossingAngle`: the angle of the strand across the band.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.exists_bandWidth`: thin bands miss the insertions.
* `DefectTQFT.FRS.IsCircleCollar.isLocalDiffeomorphAt_bandMap`: the coordinates.
-/

open CategoryTheory RibbonGraphB Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The point of the unit sphere at the angle `φ` and the height `z`. -/
def annulusPoint (φ z : ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - z ^ 2) * cos φ, √(1 - z ^ 2) * sin φ, z)

/-- The angle of the strand across the band, `π` below `-1/16` and `0` above `1/16`. -/
def crossingAngle (a : ℝ) : ℝ :=
  π * (1 - smoothTransition (8 * a + 1 / 2))

theorem contDiff_crossingAngle : ContDiff ℝ ∞ crossingAngle :=
  contDiff_const.mul (contDiff_const.sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))

theorem crossingAngle_of_le {a : ℝ} (h : a ≤ -1 / 16) : crossingAngle a = π := by
  rw [crossingAngle, smoothTransition.zero_of_nonpos (show 8 * a + 1 / 2 ≤ 0 by linarith),
    sub_zero, _root_.mul_one]

theorem crossingAngle_of_ge {a : ℝ} (h : 1 / 16 ≤ a) : crossingAngle a = 0 := by
  rw [crossingAngle, smoothTransition.one_of_one_le (show 1 ≤ 8 * a + 1 / 2 by linarith),
    sub_self, MulZeroClass.mul_zero]

theorem one_sub_sq_pos {z : ℝ} (hz : |z| < 1) : 0 < 1 - z ^ 2 := by
  nlinarith [sq_abs z, abs_nonneg z]

theorem annulusPoint_mem_roundSphere {φ z : ℝ} (hz : |z| ≤ 1) :
    annulusPoint φ z ∈ roundSphere := by
  have h : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  show (√(1 - z ^ 2) * cos φ) ^ 2 + (√(1 - z ^ 2) * sin φ) ^ 2 + z ^ 2 = 1
  rw [mul_pow, mul_pow, sq_sqrt h]
  linear_combination (1 - z ^ 2) * sin_sq_add_cos_sq φ

theorem annulusPoint_mem {φ z ε : ℝ} (hz : |z| < ε) (hε : ε ≤ 1) :
    annulusPoint φ z ∈ equatorialAnnulus ε :=
  ⟨annulusPoint_mem_roundSphere (hz.le.trans hε), hz⟩

theorem annulusPoint_zero_mem (φ : ℝ) : annulusPoint φ 0 ∈ equator :=
  ⟨annulusPoint_mem_roundSphere (by simp), rfl⟩

/-- Two angles give the same point at a height exactly when they agree modulo `2π`. -/
theorem annulusPoint_eq_iff {φ φ' z z' : ℝ} (hz : |z| < 1) :
    annulusPoint φ z = annulusPoint φ' z' ↔ z = z' ∧ cos φ = cos φ' ∧ sin φ = sin φ' := by
  constructor
  · intro h
    obtain ⟨h1, h2, rfl⟩ : _ ∧ _ ∧ z = z' :=
      ⟨congrArg Prod.fst h, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h,
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h⟩
    have hs := (sqrt_pos.2 (one_sub_sq_pos hz)).ne'
    exact ⟨rfl, mul_left_cancel₀ hs h1, mul_left_cancel₀ hs h2⟩
  · rintro ⟨rfl, h1, h2⟩
    simp [annulusPoint, h1, h2]

/-- Every point of the annulus has an angle. -/
theorem exists_annulusPoint_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) (hz : |p.2.2| < 1) :
    ∃ φ, annulusPoint φ p.2.2 = p := by
  obtain ⟨x, y, z⟩ := p
  have h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1 := hp
  have hn : ‖(⟨x, y⟩ : ℂ)‖ = √(1 - z ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    congr 1
    linarith
  exact ⟨Complex.arg ⟨x, y⟩, Prod.ext (by rw [annulusPoint, ← hn, Complex.norm_mul_cos_arg])
    (Prod.ext (by rw [annulusPoint, ← hn, Complex.norm_mul_sin_arg]) rfl)⟩

/-- The differential of the angle and height coordinates. -/
theorem hasFDerivAt_annulusPoint {φ z : ℝ} (hz : |z| < 1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => annulusPoint q.1 q.2) L (φ, z) ∧
      ∀ a b : ℝ, L (a, b) =
        (a * -(√(1 - z ^ 2) * sin φ) + b * (-(z / √(1 - z ^ 2)) * cos φ),
          a * (√(1 - z ^ 2) * cos φ) + b * (-(z / √(1 - z ^ 2)) * sin φ), b) := by
  have hz' := one_sub_sq_pos hz
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, z) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, z) :=
    hasFDerivAt_snd
  have hs : HasDerivAt (fun u : ℝ => √(1 - u ^ 2)) (-(z / √(1 - z ^ 2))) z := by
    refine (((hasDerivAt_pow 2 z).const_sub 1).sqrt hz'.ne').congr_deriv ?_
    field_simp
    push_cast
    ring
  have hS : HasFDerivAt (fun q : ℝ × ℝ => √(1 - q.2 ^ 2))
      ((-(z / √(1 - z ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, z) :=
    HasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.2) (φ, z) hs h2
  refine ⟨_, (hS.mul h1.cos).prodMk ((hS.mul h1.sin).prodMk h2), fun a b => ?_⟩
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A}

/-- The point of the band at the angle `φ` and the height `a` in units of `r / 2`. -/
def bandMap {α : Type*} (f : ℝ × ℝ × ℝ → α) (r : ℝ) (q : ℝ × ℝ) : α :=
  f (annulusPoint q.1 (r / 2 * q.2))

/-- The band of the heights at most `s`. -/
def bandSet {α : Type*} (f : ℝ × ℝ × ℝ → α) (r s : ℝ) : Set α :=
  bandMap f r '' {q | q.1 ∈ Icc 0 (2 * π) ∧ |q.2| ≤ s}

theorem bandMap_add_two_pi {α : Type*} (f : ℝ × ℝ × ℝ → α) (r φ a : ℝ) (n : ℤ) :
    bandMap f r (φ + n * (2 * π), a) = bandMap f r (φ, a) := by
  simp [bandMap, annulusPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- Every angle may be reduced to one period. -/
theorem bandMap_mem_bandSet {α : Type*} (f : ℝ × ℝ × ℝ → α) (r : ℝ) {q : ℝ × ℝ} {s : ℝ}
    (hs : |q.2| ≤ s) : bandMap f r q ∈ bandSet f r s := by
  refine ⟨(q.1 - ⌊q.1 / (2 * π)⌋ * (2 * π), q.2), ⟨?_, hs⟩, ?_⟩
  · have h1 := Int.floor_le (q.1 / (2 * π))
    have h2 := Int.lt_floor_add_one (q.1 / (2 * π))
    rw [le_div_iff₀ two_pi_pos] at h1
    rw [div_lt_iff₀ two_pi_pos] at h2
    constructor <;> simp only <;> linarith
  · rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
    exact bandMap_add_two_pi f r _ _ _

namespace IsCircleCollar

variable {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ}

theorem abs_height_lt (hr : 0 < r) {a : ℝ} (ha : r * |a| < 2 * ε) : |r / 2 * a| < ε := by
  rw [abs_mul, abs_of_pos (half_pos hr)]
  linarith

theorem contMDiffAt_bandMap (hf : IsCircleCollar X f ε) (hr : 0 < r) {q : ℝ × ℝ}
    (hq : r * |q.2| < 2 * ε) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (bandMap f r) q := by
  have hz := abs_height_lt hr hq
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have hne : (1 : ℝ) - (r / 2 * q.2) ^ 2 ≠ 0 := (one_sub_sq_pos (hz.trans hf.width.2)).ne'
  have hA : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => annulusPoint q.1 (r / 2 * q.2)) q := by
    have hS : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(1 - (r / 2 * q.2) ^ 2)) q :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - (r / 2 * q.2) ^ 2) q).sqrt hne
    exact (hS.mul (contDiff_cos.comp contDiff_fst).contDiffAt).prodMk
      ((hS.mul (contDiff_sin.comp contDiff_fst).contDiffAt).prodMk (by fun_prop))
  exact (hs.contMDiffAt (hO.mem_nhds (hsub (annulusPoint_mem hz hf.width.2.le)))).comp q
    hA.contMDiffAt

theorem bandMap_mem_interior (hf : IsCircleCollar X f ε) (hr : 0 < r) {q : ℝ × ℝ}
    (hq : r * |q.2| < 2 * ε) : bandMap f r q ∈ (𝓡∂ 2).interior X.carrier :=
  hf.interior (mem_image_of_mem f (annulusPoint_mem (abs_height_lt hr hq) hf.width.2.le))

/-- The band coordinates are positive, the angle first. -/
theorem isPositivePair_bandMap (hf : IsCircleCollar X f ε) (hr : 0 < r) {q : ℝ × ℝ}
    (hq : r * |q.2| < 2 * ε) :
    IsPositivePair X.orientation (bandMap f r q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) q (1, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) q (0, 1)) := by
  obtain ⟨φ, a⟩ := q
  have hz := abs_height_lt hr hq
  set z := r / 2 * a with hza
  have hz1 := hz.trans hf.width.2
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_annulusPoint (φ := φ) hz1
  have hm : HasFDerivAt (fun q : ℝ × ℝ => (q.1, r / 2 * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (φ, a) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (r / 2))
  obtain ⟨O, hO, hsub, hs⟩ := hf.contMDiffOn
  have hfd := (hs.contMDiffAt (hO.mem_nhds (hsub (annulusPoint_mem (φ := φ) hz hf.width.2.le)))
    ).mdifferentiableAt (by simp)
  have hd := hfd.hasMFDerivAt.comp (x := (φ, a)) (hL.comp (φ, a) hm).hasMFDerivAt
  have hsp : 0 < √(1 - z ^ 2) := sqrt_pos.2 (one_sub_sq_pos hz1)
  have hsq := sq_sqrt (one_sub_sq_pos hz1).le
  have hcs := sin_sq_add_cos_sq φ
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := L.comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((r / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) with hM
  have e1 : M (1, 0) = (-(√(1 - z ^ 2) * sin φ), √(1 - z ^ 2) * cos φ, 0) := by
    show L (1, r / 2 * 0) = _
    rw [hLv]
    simp
  have e2 : M (0, 1) = (r / 2 * (-(z / √(1 - z ^ 2)) * cos φ),
      r / 2 * (-(z / √(1 - z ^ 2)) * sin φ), r / 2) := by
    show L (0, r / 2 * 1) = _
    rw [hLv]
    simp
  unfold bandMap
  erw [hd.mfderiv]
  refine hf.positive _ (annulusPoint_mem (φ := φ) hz hf.width.2.le) (M (1, 0)) (M (0, 1)) ?_ ?_ ?_
  · rw [e1]
    simp [annulusPoint]
    ring
  · rw [e2]
    simp [annulusPoint]
    field_simp
    linear_combination (-(r * z)) * hcs
  · rw [e1, e2]
    have hd3 : det3 (annulusPoint φ z) (-(√(1 - z ^ 2) * sin φ), √(1 - z ^ 2) * cos φ, (0 : ℝ))
        (r / 2 * (-(z / √(1 - z ^ 2)) * cos φ), r / 2 * (-(z / √(1 - z ^ 2)) * sin φ), r / 2) =
        r / 2 := by
      simp [det3, annulusPoint]
      field_simp
      rw [hsq]
      linear_combination hcs
    rw [hd3]
    exact half_pos hr

/-- **The band coordinates are local diffeomorphisms.** -/
theorem isLocalDiffeomorphAt_bandMap (hf : IsCircleCollar X f ε) (hr : 0 < r) {q : ℝ × ℝ}
    (hq : r * |q.2| < 2 * ε) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (bandMap f r) q := by
  have ho : IsOpen {p : ℝ × ℝ | r * |p.2| < 2 * ε} :=
    isOpen_lt (by fun_prop) continuous_const
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (ho.mem_nhds hq) fun p hp => hf.contMDiffAt_bandMap hr hp) ?_
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) q with hLdef
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (bandMap f r q)
  have hA : 0 < σ * area (L (1, 0)) (L (0, 1)) := (hσ _ _).1 (hf.isPositivePair_bandMap hr hq)
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have e : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg L (Prod.ext (by simp) (by simp))
    rw [hv] at e
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
    simp only [area] at hA
    have hA' : L (1, 0) 0 * L (0, 1) 1 - L (1, 0) 1 * L (0, 1) 0 ≠ 0 := fun h => by
      rw [h] at hA
      simp at hA
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hA') ((mul_eq_zero.1 ?_).resolve_right hA')
    · linear_combination -L (0, 1) 1 * e0 + L (0, 1) 0 * e1
    · linear_combination L (1, 0) 1 * e0 - L (1, 0) 0 * e1
  exact ⟨hinj, (L.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 hinj⟩

/-- The band coordinates are injective modulo the period. -/
theorem bandMap_eq_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) {q q' : ℝ × ℝ}
    (hq : r * |q.2| < 2 * ε) (hq' : r * |q'.2| < 2 * ε) :
    bandMap f r q = bandMap f r q' ↔
      q.2 = q'.2 ∧ cos q.1 = cos q'.1 ∧ sin q.1 = sin q'.1 := by
  have hz := (abs_height_lt hr hq).trans hf.width.2
  refine ⟨fun h => ?_, fun h => congrArg f ((annulusPoint_eq_iff hz).2 ⟨by rw [h.1], h.2⟩)⟩
  obtain ⟨h1, h2⟩ := (annulusPoint_eq_iff hz).1 (hf.injOn
    (annulusPoint_mem (abs_height_lt hr hq) hf.width.2.le)
    (annulusPoint_mem (abs_height_lt hr hq') hf.width.2.le) h)
  exact ⟨mul_left_cancel₀ (half_pos hr).ne' h1, h2⟩

theorem isCompact_bandSet (hf : IsCircleCollar X f ε) (hr : 0 < r) {s : ℝ}
    (hs : r * s < 2 * ε) : IsCompact (bandSet f r s) := by
  refine IsCompact.image_of_continuousOn ?_ fun q hq => ?_
  · have : {q : ℝ × ℝ | q.1 ∈ Icc 0 (2 * π) ∧ |q.2| ≤ s} = Icc 0 (2 * π) ×ˢ Icc (-s) s := by
      exact Set.ext fun q => and_congr_right fun _ => abs_le
    rw [this]
    exact isCompact_Icc.prod isCompact_Icc
  · exact (hf.contMDiffAt_bandMap hr
      ((mul_le_mul_of_nonneg_left hq.2 hr.le).trans_lt hs)).continuousAt.continuousWithinAt

theorem bandSet_subset_interior (hf : IsCircleCollar X f ε) (hr : 0 < r) {s : ℝ}
    (hs : r * s < 2 * ε) : bandSet f r s ⊆ (𝓡∂ 2).interior X.carrier := by
  rintro _ ⟨q, hq, rfl⟩
  exact hf.bandMap_mem_interior hr ((mul_le_mul_of_nonneg_left hq.2 hr.le).trans_lt hs)

theorem equator_subset_bandSet {s : ℝ} (hs : 0 ≤ s) :
    f '' equator ⊆ bandSet f r s := by
  rintro _ ⟨p, ⟨hp, h0⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_annulusPoint_eq hp (by rw [h0, abs_zero]; exact one_pos)
  have h := bandMap_mem_bandSet f r (q := (φ, 0)) (s := s) (by simpa using hs)
  rwa [show bandMap f r (φ, 0) = f p by
    rw [← hφ, h0]; simp [bandMap]] at h

/-- **Thin bands miss the insertions**: for small `r` the band of the heights at most `s` lies in
the collar and holds no bulk insertion. -/
theorem exists_bandWidth (hf : IsCircleCollar X f ε) {s : ℝ} (hs : 0 < s) :
    ∃ r, 0 < r ∧ r * s < 2 * ε ∧ ∀ b, X.bulkPt b ∉ bandSet f r s := by
  obtain ⟨hε, hε1⟩ := hf.width
  have hev : ∀ᶠ z : ℝ in 𝓝 0, ∀ φ ∈ Icc (0 : ℝ) (2 * π), ∀ b,
      bandMap f 2 (φ, z) ≠ X.bulkPt b := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun φ _ => ?_
    refine eventually_all.2 fun b => ?_
    have hc := (hf.contMDiffAt_bandMap (q := (φ, (0 : ℝ))) two_pos
      (by simpa using mul_pos two_pos hε)).continuousAt
    refine (hc.comp_of_eq continuous_swap.continuousAt rfl).eventually_ne fun h =>
      hf.bulk_notMem b ⟨annulusPoint φ 0, annulusPoint_zero_mem φ, ?_⟩
    simpa [bandMap] using h
  obtain ⟨d, hd, hsub⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min d ε / s, div_pos (lt_min hd hε) hs, ?_, fun b hb => ?_⟩
  · rw [div_mul_cancel₀ _ hs.ne']
    linarith [min_le_right d ε]
  obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hb
  refine hsub (y := min d ε / s / 2 * q.2) ?_ q.1 hq1 b ((congrArg f ?_).trans hq)
  · rw [Real.dist_eq, sub_zero, abs_mul,
      abs_of_pos (half_pos (div_pos (lt_min hd hε) hs))]
    calc min d ε / s / 2 * |q.2| ≤ min d ε / s / 2 * s :=
          mul_le_mul_of_nonneg_left hq2 (half_pos (div_pos (lt_min hd hε) hs)).le
      _ = min d ε / 2 := by field_simp
      _ < d := by linarith [min_le_left d ε, lt_min hd hε]
  · simp

end IsCircleCollar

end DefectTQFT.FRS

end
