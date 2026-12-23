/-
Coordinates across an identified disc and round its rim.
-/
import Canon.DefectTQFT.FRS.Cut
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.HalfAngle
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Coordinates across an identified disc and round its rim

A point of the identified disc of a pair is read by its signed depth `σ`, moved by `2`, and its
plane coordinates `v`; a point next to the rim is read by the half-angle coordinates `(X, Y)` of
depth and height, the plane coordinate being `(1 + Y) u` for the direction `u` along the rim.

## Main definitions

* `DefectTQFT.FRS.CapModel.discDomain`, `DefectTQFT.FRS.CapModel.seamDomain`: the coordinates used.
* `DefectTQFT.FRS.CapModel.discPoint`, `DefectTQFT.FRS.CapModel.seamPoint`: their points on the
  round sphere.
* `DefectTQFT.FRS.CapModel.seamToDisc`, `DefectTQFT.FRS.CapModel.discToSeam`: the change between
  the two.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.CapModel

open HalfAngle Manifold

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The half space as a product. -/
abbrev Model : Type := EuclideanHalfSpace 1 × Plane

theorem quadrantSign_eq_side (b : Bool) : quadrantSign b = side b := rfl

theorem side_mul_self (b : Bool) : side b * side b = 1 := by
  cases b <;> simp [side]

theorem side_mul_side_mul (b : Bool) (x : ℝ) : side b * (side b * x) = x := by
  rw [← mul_assoc, side_mul_self, one_mul]

theorem side_not (b : Bool) : side (!b) = -side b := by
  cases b <;> simp [side]

/-- The plane coordinates of a point of space. -/
def planePart (p : ℝ × ℝ × ℝ) : Plane :=
  !₂[p.1, p.2.1]

theorem norm_planePart_sq {p : ℝ × ℝ × ℝ} (hp : p ∈ roundSphere) :
    ‖planePart p‖ ^ 2 = 1 - p.2.2 ^ 2 := by
  have h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 := hp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [planePart, Real.norm_eq_abs, sq_abs]
  simpa using by linarith

theorem contMDiff_planePart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ planePart := by
  refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp [planePart] <;> fun_prop

/-- The signed depth of a disc coordinate. -/
def depth (x : Model) : ℝ :=
  halfLineCoord x.1 - 2

/-- The half-angle pair of a seam coordinate. -/
def seamPair (x : Model) : ℝ × ℝ :=
  (halfLineCoord x.1, ‖x.2‖ - 1)

/-- The direction along the rim of a seam coordinate. -/
def seamDir (x : Model) : Plane :=
  ‖x.2‖⁻¹ • x.2

/-- The height and the signed depth of a seam coordinate. -/
def seamHeight (x : Model) : ℝ × ℝ :=
  doubleAngle (seamPair x)

/-- The point of the round sphere on the side `b` over a point of the disc. -/
def discPoint (b : Bool) (v : Plane) : ℝ × ℝ × ℝ :=
  (v 0, v 1, side b * √(1 - ‖v‖ ^ 2))

/-- The point of height `ζ`, towards the side `b`, over the direction `u`. -/
def rimPoint (b : Bool) (ζ : ℝ) (u : Plane) : ℝ × ℝ × ℝ :=
  (√(1 - ζ ^ 2) * u 0, √(1 - ζ ^ 2) * u 1, side b * ζ)

/-- The point of the sphere of a seam coordinate, read on the side `b`. -/
def seamPoint (b : Bool) (x : Model) : ℝ × ℝ × ℝ :=
  rimPoint b (seamHeight x).1 (seamDir x)

theorem continuous_depth : Continuous depth :=
  (continuous_halfLineCoord.comp continuous_fst).sub continuous_const

theorem continuous_seamPair : Continuous seamPair :=
  (continuous_halfLineCoord.comp continuous_fst).prodMk
    (continuous_snd.norm.sub continuous_const)

/-- The coordinates of a band of depth `η` round an identified disc. -/
def discDomain (η : ℝ) : TopologicalSpace.Opens Model :=
  ⟨{x | |depth x| < η ∧ ‖x.2‖ < 1},
    (isOpen_lt continuous_depth.abs continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)⟩

/-- The coordinates of the band of radius `η` round a rim. -/
def seamDomain (η : ℝ) : TopologicalSpace.Opens Model :=
  ⟨{x | radius (seamPair x) < η},
    isOpen_lt (continuous_radius.comp continuous_seamPair) continuous_const⟩

theorem discPoint_mem {v : Plane} (b : Bool) (hv : ‖v‖ ≤ 1) :
    discPoint b v ∈ roundSphere ∧ 0 ≤ side b * (discPoint b v).2.2 := by
  have h : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h1 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  refine ⟨?_, ?_⟩
  · show v 0 ^ 2 + v 1 ^ 2 + (side b * √(1 - ‖v‖ ^ 2)) ^ 2 = 1
    rw [mul_pow, sq (side b), side_mul_self, one_mul, Real.sq_sqrt h1]
    linarith
  · show 0 ≤ side b * (side b * √(1 - ‖v‖ ^ 2))
    rw [side_mul_side_mul]
    exact Real.sqrt_nonneg _

theorem flipZ_discPoint (b : Bool) (v : Plane) : flipZ (discPoint b v) = discPoint (!b) v := by
  simp [flipZ, discPoint, side_not]

theorem planePart_discPoint (b : Bool) (v : Plane) : planePart (discPoint b v) = v := by
  ext i
  fin_cases i <;> simp [planePart, discPoint]

theorem discPoint_planePart {p : ℝ × ℝ × ℝ} {b : Bool} (hp : p ∈ roundSphere)
    (hb : 0 ≤ side b * p.2.2) : discPoint b (planePart p) = p := by
  have h : √(1 - ‖planePart p‖ ^ 2) = side b * p.2.2 := by
    rw [norm_planePart_sq hp, show 1 - (1 - p.2.2 ^ 2) = (side b * p.2.2) ^ 2 by
      rw [mul_pow, sq (side b), side_mul_self]; ring]
    exact Real.sqrt_sq hb
  simp only [discPoint, h, side_mul_side_mul]
  simp [planePart]

theorem norm_seamDir {x : Model} (hx : x.2 ≠ 0) : ‖seamDir x‖ = 1 :=
  norm_smul_inv_norm hx

theorem rimPoint_mem {b : Bool} {ζ : ℝ} {u : Plane} (hu : ‖u‖ = 1) (hζ : ζ ^ 2 ≤ 1) :
    rimPoint b ζ u ∈ roundSphere := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    rw [hu, Fin.sum_univ_two] at this
    simpa using this.symm
  show (√(1 - ζ ^ 2) * u 0) ^ 2 + (√(1 - ζ ^ 2) * u 1) ^ 2 + (side b * ζ) ^ 2 = 1
  rw [mul_pow, mul_pow, mul_pow, sq (side b), side_mul_self, one_mul,
    Real.sq_sqrt (by linarith)]
  linear_combination (1 - ζ ^ 2) * h

theorem planePart_rimPoint (b : Bool) (ζ : ℝ) (u : Plane) :
    planePart (rimPoint b ζ u) = √(1 - ζ ^ 2) • u := by
  ext i
  fin_cases i <;> simp [planePart, rimPoint]

theorem flipZ_rimPoint (b : Bool) (ζ : ℝ) (u : Plane) :
    flipZ (rimPoint b ζ u) = rimPoint (!b) ζ u := by
  simp [flipZ, rimPoint, side_not]

/-- A point of the sphere off the poles is the rim point of its height and direction. -/
theorem rimPoint_normalize {p : ℝ × ℝ × ℝ} (b : Bool) (hp : p ∈ roundSphere)
    (hz : p.2.2 ^ 2 < 1) :
    rimPoint b (side b * p.2.2) (‖planePart p‖⁻¹ • planePart p) = p := by
  have hn : ‖planePart p‖ = √(1 - p.2.2 ^ 2) := by
    rw [← norm_planePart_sq hp, Real.sqrt_sq (norm_nonneg _)]
  have hne : √(1 - p.2.2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [rimPoint, side_mul_side_mul, hn]
  rw [show (side b * p.2.2) ^ 2 = p.2.2 ^ 2 by rw [mul_pow, sq (side b), side_mul_self, one_mul]]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [planePart, mul_inv_cancel_left₀ hne]

section Seam

variable {η : ℝ} {x : Model}

theorem radius_seamHeight (x : Model) : radius (seamHeight x) = radius (seamPair x) :=
  radius_doubleAngle _

theorem norm_snd_pos (hη : η ≤ 1 / 2) (hx : x ∈ seamDomain η) : 0 < ‖x.2‖ := by
  have h1 : radius (seamPair x) < η := hx
  have h2 := abs_lt.1 ((abs_snd_le_radius (seamPair x)).trans_lt (h1.trans_le hη))
  simp only [seamPair] at h2
  linarith

theorem sq_seamHeight_lt (hη : η ≤ 1 / 2) (hx : x ∈ seamDomain η) :
    (seamHeight x).1 ^ 2 < 1 := by
  have h1 : radius (seamPair x) < η := hx
  have h2 := ((abs_fst_le_radius (seamHeight x)).trans_lt
    ((radius_seamHeight x).trans_lt (h1.trans_le hη)))
  rw [← sq_abs]
  nlinarith [abs_nonneg (seamHeight x).1]

theorem seamPoint_mem (b : Bool) (hη : η ≤ 1 / 2) (hx : x ∈ seamDomain η) :
    seamPoint b x ∈ roundSphere :=
  rimPoint_mem (norm_seamDir (norm_pos_iff.1 (norm_snd_pos hη hx))) (sq_seamHeight_lt hη hx).le

theorem seamPair_eq_halveAngle (x : Model) {b : Bool} (hb : 0 ≤ side b * (seamPair x).2) :
    halveAngle b ((seamHeight x).1, |(seamHeight x).2|) = seamPair x :=
  halveAngle_doubleAngle b (halfLineCoord_nonneg _) hb

theorem side_mul_seamHeight_nonneg (x : Model) {b : Bool} (hb : 0 ≤ side b * (seamPair x).2) :
    0 ≤ side b * (seamHeight x).2 := by
  have h : side b * (seamHeight x).2 =
      2 * (seamPair x).1 * (side b * (seamPair x).2) / radius (seamPair x) := by
    simp only [seamHeight, doubleAngle]
    ring
  rw [h]
  exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (halfLineCoord_nonneg _)) hb)
    (radius_nonneg _)

/-- A seam coordinate with half-angle pair `w` and direction `u`. -/
def seamCoord (w : ℝ × ℝ) (u : Plane) : Model :=
  (halfLineMk w.1, (1 + w.2) • u)

theorem seamPair_seamCoord {w : ℝ × ℝ} {u : Plane} (h1 : 0 ≤ w.1) (h2 : -1 < w.2)
    (hu : ‖u‖ = 1) : seamPair (seamCoord w u) = w ∧ seamDir (seamCoord w u) = u := by
  have hn : ‖(1 + w.2) • u‖ = 1 + w.2 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  constructor
  · simp only [seamPair, seamCoord, halfLineCoord_mk_of_nonneg h1, hn]
    simp
  · simp only [seamDir, seamCoord, hn, smul_smul, inv_mul_cancel₀ (by linarith : 1 + w.2 ≠ 0),
      one_smul]

theorem seamCoord_seamPair (hx : x.2 ≠ 0) : seamCoord (seamPair x) (seamDir x) = x := by
  simp only [seamCoord, seamPair, seamDir, halfLineMk_coord, add_sub_cancel, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

end Seam

/-- The disc coordinate of a seam coordinate. -/
def seamToDisc (x : Model) : Model :=
  (halfLineMk ((seamHeight x).2 + 2), √(1 - (seamHeight x).1 ^ 2) • seamDir x)

/-- The seam coordinate of a disc coordinate. -/
def discToSeam (y : Model) : Model :=
  seamCoord (halveSigned (√(1 - ‖y.2‖ ^ 2), depth y)) (‖y.2‖⁻¹ • y.2)

/-! ### Smoothness -/

theorem contMDiff_depth : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞ depth :=
  (contMDiff_halfLineCoord.comp contMDiff_fst).sub contMDiff_const

theorem contMDiffAt_norm_snd {x : Model} (hx : x.2 ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun y : Model => ‖y.2‖) x :=
  (contDiffAt_norm ℝ hx).contMDiffAt.comp x contMDiffAt_snd

theorem contMDiffAt_seamPair {x : Model} (hx : x.2 ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞ seamPair x :=
  ((contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt).prodMk_space
    ((contMDiffAt_norm_snd hx).sub contMDiffAt_const)

theorem contMDiffAt_seamDir {x : Model} (hx : x.2 ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ seamDir x :=
  ((contMDiffAt_norm_snd hx).inv₀ (norm_ne_zero_iff.2 hx)).smul contMDiffAt_snd

theorem contMDiffAt_seamHeight {x : Model} (hx : x.2 ≠ 0) (hp : seamPair x ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞ seamHeight x :=
  (contDiffAt_doubleAngle hp).contMDiffAt.comp x (contMDiffAt_seamPair hx)

theorem contMDiffAt_sqrt_one_sub_sq {H E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (h : f x ^ 2 < 1) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y => √(1 - f y ^ 2)) x :=
  ((by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => 1 - t ^ 2) (f x)).sqrt
    (by linarith : 1 - f x ^ 2 ≠ 0)).contMDiffAt.comp x hf

theorem contMDiffAt_rimPoint {H E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] (b : Bool) {f : M → ℝ} {g : M → Plane} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hg : ContMDiffAt I (𝓡 2) ∞ g x) (h : f x ^ 2 < 1) :
    ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y => rimPoint b (f y) (g y)) x := by
  have h0 : ∀ i : Fin 2, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => g y i) x := fun i =>
    (contDiff_piLp_apply 2).contMDiff.contMDiffAt.comp x hg
  have hs := contMDiffAt_sqrt_one_sub_sq hf h
  exact (hs.mul (h0 0)).prodMk_space ((hs.mul (h0 1)).prodMk_space (contMDiffAt_const.mul hf))

theorem contMDiffAt_seamPoint (b : Bool) {η : ℝ} (hη : η ≤ 1 / 2) {x : Model}
    (hx : x ∈ seamDomain η) (hp : seamPair x ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (seamPoint b) x := by
  have hx0 := norm_pos_iff.1 (norm_snd_pos hη hx)
  exact contMDiffAt_rimPoint b
    (contDiff_fst.contMDiff.contMDiffAt.comp x (contMDiffAt_seamHeight hx0 hp))
    (contMDiffAt_seamDir hx0) (sq_seamHeight_lt hη hx)

theorem contMDiffAt_discPoint (b : Bool) {v : Plane} (hv : ‖v‖ < 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (discPoint b) v := by
  have h1 : ContDiffAt ℝ ∞ (fun w : Plane => √(1 - ‖w‖ ^ 2)) v :=
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt).sqrt
      (by nlinarith [norm_nonneg v] : 1 - ‖v‖ ^ 2 ≠ 0)
  exact ((contDiff_piLp_apply 2).contDiffAt.prodMk
    ((contDiff_piLp_apply 2).contDiffAt.prodMk (contDiffAt_const.mul h1))).contMDiffAt

theorem contMDiffAt_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model} (hx : x ∈ seamDomain η)
    (hp : seamPair x ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ seamToDisc x := by
  have hx0 := norm_pos_iff.1 (norm_snd_pos hη hx)
  have hh := contMDiffAt_seamHeight hx0 hp
  refine ContMDiffAt.prodMk ?_
    ((contMDiffAt_sqrt_one_sub_sq (contDiff_fst.contMDiff.contMDiffAt.comp x hh)
      (sq_seamHeight_lt hη hx)).smul (contMDiffAt_seamDir hx0))
  rw [contMDiffAt_iff_halfLineCoord_comp]
  refine ((contDiff_snd.contMDiff.contMDiffAt.comp x hh).add
    (contMDiffAt_const (c := (2 : ℝ)))).congr_of_eventuallyEq ?_
  have h2 : -2 < (seamHeight x).2 := by
    have h1 : radius (seamPair x) < η := hx
    linarith [(abs_lt.1 ((abs_snd_le_radius (seamHeight x)).trans_lt
      ((radius_seamHeight x).trans_lt (h1.trans_le hη)))).1]
  filter_upwards [(contDiff_snd.contMDiff.contMDiffAt.comp x hh).continuousAt.eventually
    (isOpen_Ioi.eventually_mem (show (seamHeight x).2 ∈ Ioi (-2 : ℝ) from h2))] with y hy
  exact halfLineCoord_mk_of_nonneg (by linarith [show -2 < (seamHeight y).2 from hy])

theorem contMDiffAt_seamCoord {H E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ × ℝ} {g : M → Plane} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ f x) (hg : ContMDiffAt I (𝓡 2) ∞ g x)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ (f y).1) :
    ContMDiffAt I ((𝓡∂ 1).prod (𝓡 2)) ∞ (fun y => seamCoord (f y) (g y)) x := by
  refine ContMDiffAt.prodMk ?_ ((contMDiffAt_const.add
    (contDiff_snd.contMDiff.contMDiffAt.comp x hf)).smul hg)
  rw [contMDiffAt_iff_halfLineCoord_comp]
  refine (contDiff_fst.contMDiff.contMDiffAt.comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  exact halfLineCoord_mk_of_nonneg hy

theorem contMDiffAt_discToSeam {y : Model} (hv : ‖y.2‖ < 1) (h0 : y.2 ≠ 0) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ discToSeam y := by
  have hζ : 0 < √(1 - ‖y.2‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg y.2])
  have hpair : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Model => (√(1 - ‖z.2‖ ^ 2), depth z)) y :=
    (contMDiffAt_sqrt_one_sub_sq (contMDiffAt_norm_snd h0)
      (by nlinarith [norm_nonneg y.2])).prodMk_space contMDiff_depth.contMDiffAt
  refine contMDiffAt_seamCoord
    ((contDiffAt_halveSigned (lt_add_of_nonneg_of_lt (radius_nonneg _) hζ)).contMDiffAt.comp y
      hpair) (((contMDiffAt_norm_snd h0).inv₀ (norm_ne_zero_iff.2 h0)).smul contMDiffAt_snd)
    (Eventually.of_forall fun z => Real.sqrt_nonneg _)

/-! ### The change of coordinates -/

/-- The seam coordinates over the identified disc off the rim. -/
def overDisc (η : ℝ) : Set Model :=
  {x | x ∈ seamDomain η ∧ |(seamPair x).2| < (seamPair x).1}

theorem isOpen_overDisc (η : ℝ) : IsOpen (overDisc η) :=
  (seamDomain η).2.inter (isOpen_lt continuous_seamPair.snd.abs continuous_seamPair.fst)

theorem seamPair_ne_zero_of_overDisc {η : ℝ} {x : Model} (hx : x ∈ overDisc η) :
    seamPair x ≠ 0 := fun h => by
  have h2 : |(seamPair x).2| < (seamPair x).1 := hx.2
  simp [h] at h2

theorem seamHeight_fst_pos {η : ℝ} {x : Model} (hx : x ∈ overDisc η) :
    0 < (seamHeight x).1 := by
  have h : |(seamPair x).2| < (seamPair x).1 := hx.2
  refine div_pos ?_ (lt_of_le_of_ne (radius_nonneg _) (Ne.symm (radius_eq_zero_iff.not.2
    (seamPair_ne_zero_of_overDisc hx))))
  nlinarith [abs_nonneg (seamPair x).2, sq_abs (seamPair x).2]

theorem depth_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model} (hx : x ∈ seamDomain η) :
    depth (seamToDisc x) = (seamHeight x).2 := by
  have h1 : radius (seamPair x) < η := hx
  have h2 := (abs_lt.1 ((abs_snd_le_radius (seamHeight x)).trans_lt
    ((radius_seamHeight x).trans_lt (h1.trans_le hη)))).1
  rw [depth, seamToDisc, halfLineCoord_mk_of_nonneg (by linarith), add_sub_cancel_right]

theorem norm_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model} (hx : x ∈ seamDomain η) :
    ‖(seamToDisc x).2‖ = √(1 - (seamHeight x).1 ^ 2) := by
  rw [seamToDisc, norm_smul, norm_seamDir (norm_pos_iff.1 (norm_snd_pos hη hx)), mul_one,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem sqrt_one_sub_norm_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model}
    (hx : x ∈ overDisc η) : √(1 - ‖(seamToDisc x).2‖ ^ 2) = (seamHeight x).1 := by
  rw [norm_seamToDisc hη hx.1, Real.sq_sqrt (by linarith [sq_seamHeight_lt hη hx.1]),
    sub_sub_cancel, Real.sqrt_sq (seamHeight_fst_pos hx).le]

/-- The disc coordinates next to the rim. -/
def nearRim (η : ℝ) : Set Model :=
  {y | ‖y.2‖ < 1 ∧ radius (√(1 - ‖y.2‖ ^ 2), depth y) < η}

theorem seamToDisc_mem {η : ℝ} (hη : η ≤ 1 / 2) {x : Model} (hx : x ∈ overDisc η) :
    seamToDisc x ∈ nearRim η ∧ seamToDisc x ∈ discDomain η := by
  have h1 : radius (seamPair x) < η := hx.1
  have hn : ‖(seamToDisc x).2‖ < 1 := by
    rw [norm_seamToDisc hη hx.1, Real.sqrt_lt' one_pos]
    nlinarith [seamHeight_fst_pos hx]
  refine ⟨⟨hn, ?_⟩, ?_, hn⟩
  · rw [sqrt_one_sub_norm_seamToDisc hη hx, depth_seamToDisc hη hx.1, Prod.mk.eta,
      radius_seamHeight]
    exact h1
  · rw [depth_seamToDisc hη hx.1]
    exact (abs_snd_le_radius _).trans_lt ((radius_seamHeight x).trans_lt h1)

theorem discToSeam_seamToDisc {η : ℝ} (hη : η ≤ 1 / 2) {x : Model} (hx : x ∈ overDisc η) :
    discToSeam (seamToDisc x) = x := by
  have hx0 := norm_pos_iff.1 (norm_snd_pos hη hx.1)
  have hn : 0 < √(1 - (seamHeight x).1 ^ 2) :=
    Real.sqrt_pos.2 (by linarith [sq_seamHeight_lt hη hx.1])
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ side b * (seamPair x).2 := by
    rcases le_total 0 (seamPair x).2 with h | h
    · exact ⟨true, by simpa [side] using h⟩
    · exact ⟨false, by simpa [side] using h⟩
  have hw : halveSigned ((seamHeight x).1, (seamHeight x).2) = seamPair x := by
    rw [halveSigned_eq b (lt_add_of_nonneg_of_lt (radius_nonneg _) (seamHeight_fst_pos hx))
      (side_mul_seamHeight_nonneg x hb)]
    exact seamPair_eq_halveAngle x hb
  rw [discToSeam, sqrt_one_sub_norm_seamToDisc hη hx, depth_seamToDisc hη hx.1, hw,
    norm_seamToDisc hη hx.1]
  simp only [seamToDisc, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  exact seamCoord_seamPair hx0

theorem seamToDisc_discToSeam {η : ℝ} (hη : η ≤ 1 / 2) {y : Model} (hy : y ∈ nearRim η) :
    discToSeam y ∈ overDisc η ∧ seamToDisc (discToSeam y) = y := by
  obtain ⟨hv, hr⟩ := hy
  set ζ := √(1 - ‖y.2‖ ^ 2) with hζdef
  have hζ : 0 < ζ := Real.sqrt_pos.2 (by nlinarith [norm_nonneg y.2])
  have hζη : ζ < η := (le_abs_self _).trans_lt ((abs_fst_le_radius (ζ, depth y)).trans_lt hr)
  have hnv : √(1 - ζ ^ 2) = ‖y.2‖ := by
    rw [hζdef, Real.sq_sqrt (by nlinarith [norm_nonneg y.2]), sub_sub_cancel,
      Real.sqrt_sq (norm_nonneg _)]
  have hv0 : 0 < ‖y.2‖ := by
    rw [← hnv]
    exact Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ quadrantSign b * depth y := by
    rcases le_total 0 (depth y) with h | h
    · exact ⟨true, by simpa [quadrantSign] using h⟩
    · exact ⟨false, by simpa [quadrantSign] using h⟩
  have hw : halveSigned (ζ, depth y) = halveAngle b (ζ, |depth y|) :=
    halveSigned_eq b (lt_add_of_nonneg_of_lt (radius_nonneg _) hζ) hb
  have hrw : radius (halveAngle b (ζ, |depth y|)) = radius (ζ, depth y) := by
    rw [radius_halveAngle]
    simp [radius]
  obtain ⟨e1, e2⟩ := seamPair_seamCoord (w := halveSigned (ζ, depth y))
    (u := ‖y.2‖⁻¹ • y.2) (Real.sqrt_nonneg _) (by
      rw [hw]
      linarith [(abs_lt.1 ((abs_snd_le_radius _).trans_lt (hrw.trans_lt hr))).1])
    (norm_smul_inv_norm (norm_pos_iff.1 hv0))
  have e3 : seamHeight (discToSeam y) = (ζ, depth y) := by
    rw [seamHeight, discToSeam, e1, hw, doubleAngle_halveAngle b (abs_nonneg _)]
    refine Prod.ext rfl ?_
    cases b
    · simp only [quadrantSign, Bool.false_eq_true, if_false] at hb ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
    · simp only [quadrantSign, if_true] at hb ⊢
      rw [abs_of_nonneg (by linarith)]
      ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show radius (seamPair (discToSeam y)) < η
    rw [← radius_seamHeight, e3]
    exact hr
  · show |(seamPair (discToSeam y)).2| < (seamPair (discToSeam y)).1
    have h := congrArg Prod.fst e3
    simp only [seamHeight, doubleAngle] at h
    have hpos : 0 < (seamPair (discToSeam y)).1 ^ 2 - (seamPair (discToSeam y)).2 ^ 2 := by
      by_contra hn
      exact absurd (h ▸ div_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (radius_nonneg _))
        (not_le.2 hζ)
    exact abs_lt_of_sq_lt_sq (by linarith)
      (show 0 ≤ (seamPair (discToSeam y)).1 from halfLineCoord_nonneg (discToSeam y).1)
  · refine Prod.ext ?_ ?_
    · show halfLineMk ((seamHeight (discToSeam y)).2 + 2) = y.1
      rw [e3]
      simp [depth]
    · show √(1 - (seamHeight (discToSeam y)).1 ^ 2) • seamDir (discToSeam y) = y.2
      rw [e3, discToSeam, e2, hnv, smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]

end DefectTQFT.FRS.CapModel

end
