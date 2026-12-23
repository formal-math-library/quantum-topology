/-
Two blow-down maps of two half planes to the plane that no smooth map carries to one another.
-/
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.Inward
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.SphereBundle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two blow-ups of a line in the plane

The real blow-up of the line `ℝ × 0` in the plane is the union of two closed half planes, with the
blow-down map of polar coordinates, `(x, r, u) ↦ (x, r u)` for `r ≥ 0` and `u = ± 1`.  This file
composes this map with the bijection `(x, r, u) ↦ ((x ^ 3 + 3 r x) / 2, r, u)` of the half planes.
The bijection is smooth, and it is a diffeomorphism for `r > 0` but not for `r = 0`.

The composite is smooth, it is a diffeomorphism over the complement of the line, its boundary points
over the line are in bijection with the rays of the normal spaces of the line, and its derivative
sends inward vectors into these rays.  So these properties do not determine the blow-up: no smooth
map of the two half planes carries the composite to the first blow-down map.  What is missing is
that the bijection with the rays is smooth.

## Main definitions

* `ComplementaryLemmas.RealBlowUp.LineInPlane.twisted`: the composite blow-down map.
* `ComplementaryLemmas.RealBlowUp.LineInPlane.twistedSphereEquiv`: its points over the line, as rays.

## Main results

* `ComplementaryLemmas.RealBlowUp.LineInPlane.contMDiff_twisted`,
  `ComplementaryLemmas.RealBlowUp.LineInPlane.bijOn_twisted`,
  `ComplementaryLemmas.RealBlowUp.LineInPlane.isLocalDiffeomorphAt_twisted`,
  `ComplementaryLemmas.RealBlowUp.LineInPlane.preimage_subset_boundary`,
  `ComplementaryLemmas.RealBlowUp.LineInPlane.twisted_eq`,
  `ComplementaryLemmas.RealBlowUp.LineInPlane.mfderiv_twisted_inward`: the properties of the composite.
* `ComplementaryLemmas.RealBlowUp.LineInPlane.not_exists_contMDiff`: the two blow-down maps are different.
-/

open Set Metric Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.RealBlowUp.LineInPlane

/-- For `r ≥ 0` an increasing function of `x`, which for `r = 0` has the derivative zero at the
origin. -/
def cubic (r x : ℝ) : ℝ :=
  (x ^ 3 + 3 * r * x) / 2

theorem strictMono_cubic {r : ℝ} (hr : 0 ≤ r) : StrictMono (cubic r) := by
  intro x y hxy
  have h := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)) hxy
  have h' : x ^ 3 < y ^ 3 := h
  have := mul_le_mul_of_nonneg_left hxy.le hr
  unfold cubic
  linarith

/-- The number under the cube root in Cardano's formula for the equation `cubic r x = y`. -/
def disc (r y : ℝ) : ℝ :=
  y + √(y ^ 2 + r ^ 3)

theorem disc_pos {r : ℝ} (hr : 0 < r) (y : ℝ) : 0 < disc r y := by
  have h : |y| < √(y ^ 2 + r ^ 3) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (lt_add_of_pos_right _ (by positivity))
  have := neg_abs_le y
  unfold disc
  linarith

/-- Cardano's formula for the solution of the equation `cubic r x = y`, for `r > 0`. -/
def root (r y : ℝ) : ℝ :=
  disc r y ^ (1 / 3 : ℝ) - r / disc r y ^ (1 / 3 : ℝ)

theorem cubic_root {r : ℝ} (hr : 0 < r) (y : ℝ) : cubic r (root r y) = y := by
  have hd := disc_pos hr y
  set w := disc r y ^ (1 / 3 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hd _
  have hw3 : w ^ 3 = disc r y := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    norm_num
  have hs : √(y ^ 2 + r ^ 3) ^ 2 = y ^ 2 + r ^ 3 := Real.sq_sqrt (by positivity)
  have hq : w ^ 6 - 2 * y * w ^ 3 - r ^ 3 = 0 := by
    rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, hw3, disc]
    linear_combination hs
  have hroot : root r y = w - r / w := rfl
  rw [hroot, cubic]
  field_simp
  linear_combination hq

theorem root_cubic {r : ℝ} (hr : 0 < r) (x : ℝ) : root r (cubic r x) = x :=
  (strictMono_cubic hr.le).injective (cubic_root hr _)

theorem surjective_cubic {r : ℝ} (hr : 0 ≤ r) : Function.Surjective (cubic r) := by
  rcases hr.eq_or_lt with rfl | hr
  · have key : ∀ y : ℝ, 0 ≤ y → ∃ x, cubic 0 x = y := fun y hy => by
      have h : ((2 * y) ^ (1 / 3 : ℝ)) ^ 3 = 2 * y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      exact ⟨(2 * y) ^ (1 / 3 : ℝ), by rw [cubic, h]; ring⟩
    intro y
    rcases le_total 0 y with hy | hy
    · exact key y hy
    · obtain ⟨x, hx⟩ := key (-y) (neg_nonneg.2 hy)
      refine ⟨-x, ?_⟩
      unfold cubic at hx ⊢
      linear_combination -hx
  · exact fun y => ⟨_, cubic_root hr y⟩

theorem contDiffAt_root {r : ℝ} (hr : 0 < r) (y : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => root p.1 p.2) (r, y) := by
  have hne : y ^ 2 + r ^ 3 ≠ 0 := by positivity
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => disc p.1 p.2) (r, y) := by
    unfold disc
    exact contDiffAt_snd.add (ContDiffAt.sqrt (by fun_prop) hne)
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => disc p.1 p.2 ^ (1 / 3 : ℝ)) (r, y) :=
    hd.rpow_const_of_ne (disc_pos hr y).ne'
  unfold root
  exact hw.sub (contDiffAt_fst.div hw (Real.rpow_pos_of_pos (disc_pos hr y) _).ne')

/-- The plane with the line `ℝ × 0` replaced by its two sides: two closed half planes. -/
abbrev HalfPlanes : Type :=
  ℝ × EuclideanHalfSpace 1 × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1

/-- The model with corners of the two half planes. -/
abbrev halfModel : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0))
    (ModelProd ℝ (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 0)))) :=
  polarModel 𝓘(ℝ, ℝ) 0

/-- The model with corners of the plane. -/
abbrev planeModel : ModelWithCorners ℝ (ℝ × EuclideanSpace ℝ (Fin (0 + 1)))
    (ModelProd ℝ (EuclideanSpace ℝ (Fin (0 + 1)))) :=
  normalModel 𝓘(ℝ, ℝ) (0 + 1)

/-- The line in the plane. -/
abbrev line : ℝ → ℝ × EuclideanSpace ℝ (Fin (0 + 1)) :=
  zeroSection (0 + 1)

/-- The reparametrisation of the two half planes. -/
def shear (b : HalfPlanes) : HalfPlanes :=
  (cubic (halfLineCoord b.2.1) b.1, b.2)

theorem bijective_shear : Function.Bijective shear := by
  refine ⟨fun b c h => ?_, fun b => ?_⟩
  · have h2 : (shear b).2 = (shear c).2 := by rw [h]
    have h1 : (shear b).1 = (shear c).1 := by rw [h]
    change b.2 = c.2 at h2
    change cubic (halfLineCoord b.2.1) b.1 = cubic (halfLineCoord c.2.1) c.1 at h1
    rw [h2] at h1
    exact Prod.ext ((strictMono_cubic (halfLineCoord_nonneg _)).injective h1) h2
  · obtain ⟨x, hx⟩ := surjective_cubic (halfLineCoord_nonneg b.2.1) b.1
    exact ⟨(x, b.2), Prod.ext hx rfl⟩

theorem contMDiff_shear : ContMDiff halfModel halfModel ∞ shear := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => cubic p.1 p.2 := by
    unfold cubic
    fun_prop
  exact (h.contMDiff.comp ((contMDiff_halfLineCoord.comp (contMDiff_fst.comp
    contMDiff_snd)).prodMk_space contMDiff_fst)).prodMk contMDiff_snd

/-- The inverse of the reparametrisation in the interior of the two half planes. -/
def shearInv (b : HalfPlanes) : HalfPlanes :=
  (root (halfLineCoord b.2.1) b.1, b.2)

theorem contMDiffAt_shearInv {b : HalfPlanes} (hb : 0 < halfLineCoord b.2.1) :
    ContMDiffAt halfModel halfModel ∞ shearInv b := by
  have h := (contDiffAt_root hb b.1).contMDiffAt
  have h' : ContMDiffAt halfModel 𝓘(ℝ, ℝ × ℝ) ∞
      (fun c : HalfPlanes => (halfLineCoord c.2.1, c.1)) b :=
    ((contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space
      contMDiff_fst) b
  exact (h.comp b h').prodMk contMDiffAt_snd

/-- The reparametrisation of the interior of the two half planes. -/
def shearDiffeomorph : PartialDiffeomorph halfModel halfModel HalfPlanes HalfPlanes ∞ where
  toFun := shear
  invFun := shearInv
  source := {b | 0 < halfLineCoord b.2.1}
  target := {b | 0 < halfLineCoord b.2.1}
  map_source' _ hb := hb
  map_target' _ hb := hb
  left_inv' _ hb := Prod.ext (root_cubic hb _) rfl
  right_inv' _ hb := Prod.ext (cubic_root hb _) rfl
  open_source := isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_snd.fst)
  open_target := isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_snd.fst)
  contMDiffOn_toFun := contMDiff_shear.contMDiffOn
  contMDiffOn_invFun _ hb := (contMDiffAt_shearInv hb).contMDiffWithinAt

/-- The second blow-down map of the two half planes to the plane. -/
def twisted (b : HalfPlanes) : ℝ × EuclideanSpace ℝ (Fin (0 + 1)) :=
  polar (shear b)

theorem contMDiff_twisted : ContMDiff halfModel planeModel ∞ twisted :=
  (contMDiff_polar 𝓘(ℝ, ℝ)).comp contMDiff_shear

theorem twisted_mem_range_iff {b : HalfPlanes} :
    twisted b ∈ range line ↔ halfLineCoord b.2.1 = 0 :=
  polar_mem_range_iff

theorem bijOn_twisted : BijOn twisted (twisted ⁻¹' (range line)ᶜ) (range line)ᶜ := by
  have h : {p : ℝ × EuclideanSpace ℝ (Fin (0 + 1)) | p.2 ≠ 0} = (range line)ᶜ :=
    Set.ext fun p => not_congr ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩,
      fun ⟨_, h⟩ => (congrArg Prod.snd h).symm⟩
  have h1 := bijOn_polar (Y := ℝ) (k := 0)
  have h2 : BijOn shear (shear ⁻¹' {b | (polar b).2 ≠ 0}) {b | (polar b).2 ≠ 0} :=
    ⟨fun _ h => h, bijective_shear.1.injOn, fun b hb => by
      obtain ⟨c, rfl⟩ := bijective_shear.2 b
      exact ⟨c, hb, rfl⟩⟩
  rw [← h]
  exact h1.comp h2

theorem isLocalDiffeomorphAt_twisted (b : HalfPlanes) (hb : twisted b ∉ range line) :
    IsLocalDiffeomorphAt halfModel planeModel ∞ twisted b := by
  have hb' : halfLineCoord b.2.1 ≠ 0 := mt twisted_mem_range_iff.2 hb
  have h1 : IsLocalDiffeomorphAt halfModel halfModel ∞ shear b :=
    shearDiffeomorph.isLocalDiffeomorphAt halfModel halfModel ∞
      (lt_of_le_of_ne (halfLineCoord_nonneg _) hb'.symm)
  exact h1.comp planeModel _ (isLocalDiffeomorphAt_polar 𝓘(ℝ, ℝ) (b := shear b)
    (mt polar_snd_eq_zero_iff.1 hb'))

theorem preimage_subset_boundary : twisted ⁻¹' range line ⊆ halfModel.boundary HalfPlanes :=
  fun _ hb => isBoundaryPoint_of_halfLineCoord_eq_zero 𝓘(ℝ, ℝ) (twisted_mem_range_iff.1 hb)

/-- The reparametrisation of the boundary of the two half planes. -/
def shearBoundary : twisted ⁻¹' range line ≃ₜ polar ⁻¹' range line where
  toFun b := ⟨shear b.1, b.2⟩
  invFun b := ⟨(((strictMono_cubic le_rfl).orderIsoOfSurjective _ (surjective_cubic le_rfl)).symm
    b.1.1, b.1.2), twisted_mem_range_iff.2 ((polar_mem_range_iff (b := b.1)).1 b.2)⟩
  left_inv b := by
    have hb : halfLineCoord b.1.2.1 = 0 := twisted_mem_range_iff.1 b.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    refine (OrderIso.symm_apply_eq _).2 ?_
    show cubic (halfLineCoord b.1.2.1) b.1.1 = cubic 0 b.1.1
    rw [hb]
  right_inv b := by
    have hb : halfLineCoord b.1.2.1 = 0 := polar_mem_range_iff.1 b.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    show cubic (halfLineCoord b.1.2.1) _ = b.1.1
    rw [hb]
    exact ((strictMono_cubic le_rfl).orderIsoOfSurjective _
      (surjective_cubic le_rfl)).apply_symm_apply b.1.1
  continuous_toFun := (contMDiff_shear.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (((OrderIso.continuous _).comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- The points over the line, as the normal sphere bundle of the line. -/
def twistedSphereEquiv :
    twisted ⁻¹' range line ≃ₜ NormalSphereBundle planeModel 𝓘(ℝ, ℝ) line :=
  shearBoundary.trans (sphereEquiv 𝓘(ℝ, ℝ))

theorem twisted_eq (b : twisted ⁻¹' range line) :
    twisted b.1 = line (twistedSphereEquiv b).1 := by
  refine Prod.ext rfl ?_
  exact polar_snd_eq_zero_iff.2 ((twisted_mem_range_iff (b := b.1)).1 b.2)

theorem mkQ_mfderiv_twisted {b : HalfPlanes} (hb : halfLineCoord b.2.1 = 0)
    (v : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) :
    (zeroTangent 𝓘(ℝ, ℝ) (0 + 1) (shear b).1).mkQ
        (mfderiv halfModel planeModel twisted b v : ℝ × EuclideanSpace ℝ (Fin (0 + 1))) =
      v.2.1 0 • normalEquiv 𝓘(ℝ, ℝ) (shear b).1 (b.2.2 : EuclideanSpace ℝ (Fin (0 + 1))) := by
  have h : mfderiv halfModel planeModel twisted b v =
      mfderiv halfModel planeModel polar (shear b) (mfderiv halfModel halfModel shear b v) :=
    mfderiv_comp_apply b ((contMDiff_polar 𝓘(ℝ, ℝ)).mdifferentiable (by simp) _)
      (contMDiff_shear.mdifferentiable (by simp) _) v
  have hs : (mfderiv halfModel halfModel shear b v :
      ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)).2 = v.2 := by
    have h1 : MDifferentiableAt halfModel 𝓘(ℝ, ℝ) (fun c : HalfPlanes => (shear c).1) b :=
      (contMDiff_fst.comp contMDiff_shear).mdifferentiable (by simp) b
    have h2 := h1.hasMFDerivAt.prodMk (hasMFDerivAt_snd b)
    exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) => (L v).2) h2.mfderiv
  rw [h]
  refine (mkQ_mfderiv_polar 𝓘(ℝ, ℝ) (b := shear b) hb _).trans ?_
  rw [hs]
  rfl

/-- The derivative of the second blow-down map sends inward vectors into the normal ray of their
base point, and not all of them to zero. -/
theorem mfderiv_twisted_inward (b : twisted ⁻¹' range line) :
    let p := (twistedSphereEquiv b).1
    let q := (LinearMap.range (mfderiv 𝓘(ℝ, ℝ) planeModel line p :
      TangentSpace 𝓘(ℝ, ℝ) p →ₗ[ℝ] TangentSpace planeModel (line p))).mkQ
    let inward := fun v : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0) =>
      ∀ᶠ t in 𝓝[>] (0 : ℝ), extChartAt halfModel b.1 b.1 + t • v ∈ range halfModel
    (∀ v, inward v → SameRay ℝ (q (mfderiv halfModel planeModel twisted b.1 v :
      ℝ × EuclideanSpace ℝ (Fin (0 + 1)))) (twistedSphereEquiv b).2.someVector) ∧
      ∃ v, inward v ∧ q (mfderiv halfModel planeModel twisted b.1 v :
        ℝ × EuclideanSpace ℝ (Fin (0 + 1))) ≠ 0 := by
  intro p q inward
  have hb : halfLineCoord b.1.2.1 = 0 := twisted_mem_range_iff.1 b.2
  refine ⟨fun v hv => ?_, (0, EuclideanSpace.single 0 1, 0), inward_halfLine 𝓘(ℝ, ℝ) b.1, ?_⟩
  · refine (congrArg (fun w => SameRay ℝ w _) (mkQ_mfderiv_twisted hb v)).mpr ?_
    exact SameRay.nonneg_smul_left ((ray_eq_iff _ (Module.Ray.someVector_ne_zero _)).1
      (Module.Ray.someVector_ray _).symm) (nonneg_of_inward 𝓘(ℝ, ℝ) hb hv)
  · refine (congrArg (fun w => w ≠ 0) (mkQ_mfderiv_twisted hb _)).mpr ?_
    have h : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) 0 = 1 := by simp
    rw [h, one_smul]
    exact (normalEquiv 𝓘(ℝ, ℝ) _).map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere b.1.2.2)

/-- **The two blow-downs are different.** No smooth map of the two half planes carries one blow-down
map to the other. -/
theorem not_exists_contMDiff :
    ¬ ∃ f : HalfPlanes → HalfPlanes, ContMDiff halfModel halfModel ∞ f ∧
      ∀ b, twisted (f b) = polar b := by
  rintro ⟨f, hf, h⟩
  let u : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let g : ℝ → ℝ := fun x => (f (x, halfLineMk 0, u)).1
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g :=
    contMDiff_fst.comp (hf.comp (contMDiff_id.prodMk contMDiff_const))
  have h3 : ∀ x, g x ^ 3 = 2 * x := by
    intro x
    have hx := h (x, halfLineMk 0, u)
    have h2 : halfLineCoord (f (x, halfLineMk 0, u)).2.1 = 0 := by
      refine polar_snd_eq_zero_iff.1 ((congrArg Prod.snd hx).trans (polar_snd_eq_zero_iff.2 ?_))
      exact halfLineCoord_mk_of_nonneg le_rfl
    have h1 : cubic (halfLineCoord (f (x, halfLineMk 0, u)).2.1) (g x) = x := congrArg Prod.fst hx
    rw [h2, cubic] at h1
    linear_combination 2 * h1
  have hd := ((contMDiff_iff_contDiff.1 hg).differentiable (by simp) 0).hasDerivAt.pow 3
  have h0 : g 0 = 0 := by simpa using h3 0
  have hd' : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  have := (hd.congr_of_eventuallyEq (.of_forall fun x => (h3 x).symm)).unique hd'
  simp [h0] at this

end ComplementaryLemmas.RealBlowUp.LineInPlane
