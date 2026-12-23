/-
A smooth homeomorphism of the 3-sphere that is flat along a great circle.
-/
import Canon.Lemmas.BranchedCover.SphereSquareCover
import Canon.Lemmas.Topology.BranchedCover.BranchingIndex

/-!
# Flattening the 3-sphere along a great circle

The map `(z, w) ↦ (z √(1 + |w|² + |w|⁴), w |w|²)` of the 3-sphere is a smooth homeomorphism that
fixes the great circle `w = 0` pointwise and is an orientation-preserving local diffeomorphism
off it.  It is a 1-fold cyclic branched covering along the circle, but its differential kills the
normal directions there, so it has no smooth branching index `1` at the circle.

## Main results

* `IsCyclicBranchedCoveringOverKnot.comp_homeomorph`: a cyclic branched covering preceded by a
  homeomorphism.
* `Homeomorph.isCyclicBranchedCoveringOverKnot_greatCircle`: every homeomorphism of the 3-sphere
  is a 1-fold cyclic branched covering over the great circle.
* `SphereFlattening.isCyclic_flatten`, `SphereFlattening.contMDiff_flattenMap`,
  `SphereFlattening.preservesAt_flattenMap`,
  `SphereFlattening.not_hasSmoothBranchingIndex_flattenMap`.
-/

open Metric Set Topology Knot.OpenBook BranchedCover
open scoped Manifold ContDiff

noncomputable section

section

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A branched covering preceded by a homeomorphism onto its covering space is a branched
covering over the same link. -/
theorem IsBranchedCoveringOverLink.comp_homeomorph (h : IsBranchedCoveringOverLink K p)
    (g : M' ≃ₜ M) : IsBranchedCoveringOverLink K (p ∘ g) := by
  constructor
  case isClassicalLink => exact h.isClassicalLink
  case continuous => exact h.continuous.comp g.continuous
  case compactSpace => have := h.compactSpace; exact g.symm.compactSpace
  case t2Space => have := h.t2Space; exact g.symm.t2Space
  case isCoveringMapOn => exact h.isCoveringMapOn.comp_homeomorph g
  case dense_preimage_compl => exact h.dense_preimage_compl.preimage g.isOpenMap
  case hasBasis_nhds => exact fun x hx => hasBasis_nhds_preimage g (h.hasBasis_nhds (g x) hx)
  case spread =>
    intro x
    have hb := (h.spread (g x)).comap g
    rw [← g.nhds_eq_comap x] at hb
    refine hb.congr (fun _ => Iff.rfl) fun U hU => ?_
    rw [← g.image_symm, g.symm.image_connectedComponentIn hU.2, g.symm_apply_apply, g.image_symm]
    rfl
  all_goals exact h.surjective.comp g.surjective

/-- A cyclic branched covering preceded by a homeomorphism onto its covering space is a cyclic
branched covering over the same knot, with as many sheets. -/
theorem IsCyclicBranchedCoveringOverKnot.comp_homeomorph {n : ℕ}
    (h : IsCyclicBranchedCoveringOverKnot K n p) (g : M' ≃ₜ M) :
    IsCyclicBranchedCoveringOverKnot K n (p ∘ g) where
  toIsBranchedCoveringOverLink := h.toIsBranchedCoveringOverLink.comp_homeomorph g
  isTame := h.isTame
  isConnected_preimage_compl := by
    rw [preimage_comp, ← g.image_symm]
    exact h.isConnected_preimage_compl.image _ g.symm.continuous.continuousOn
  range_map x := by
    let r : ↥(p ∘ g ⁻¹' Kᶜ) ≃ₜ ↥(p ⁻¹' Kᶜ) := g.subtype fun _ => Iff.rfl
    let P : C(↥(p ⁻¹' Kᶜ), ↥Kᶜ) := ⟨Kᶜ.restrictPreimage p, h.continuous.restrictPreimage⟩
    have hr := FundamentalGroup.map_comp_apply P (r : C(↥(p ∘ g ⁻¹' Kᶜ), ↥(p ⁻¹' Kᶜ))) x
    refine Eq.trans (Subgroup.ext fun a => ⟨?_, ?_⟩) (h.range_map (r x))
    · rintro ⟨b, rfl⟩
      exact ⟨_, (hr b).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨c, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective r x).2 b
      exact ⟨c, hr c⟩

end

/-- Every homeomorphism of the 3-sphere is a 1-fold cyclic branched covering over the great
circle. -/
theorem Homeomorph.isCyclicBranchedCoveringOverKnot_greatCircle
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 1 h := by
  refine IsCyclicBranchedCoveringOverKnot.comp_homeomorph (p := id)
    { toIsBranchedCoveringOverLink := Sphere3.isBranchedCoveringOverLink_id
      isTame := Sphere3.isTame_greatCircle
      isConnected_preimage_compl := Sphere3.isConnected_compl_greatCircle
      range_map := fun x => ?_ } h
  have h1 : Abelianization.kerModPow (FundamentalGroup ↥Sphere3.greatCircleᶜ x) 1 = ⊤ :=
    Subgroup.eq_top_iff' _ |>.2 fun g => ⟨Abelianization.of g, pow_one _⟩
  exact (MonoidHom.range_eq_top.2 (FundamentalGroup.map_homeomorph_bijective
    (Homeomorph.refl ↥Sphere3.greatCircleᶜ) x).2).trans h1.symm

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace SphereFlattening

open SphereSquareCover (S3 crossing)

/-! ### The map -/

/-- The factor `√(1 + |w|² + |w|⁴)`. -/
def widen (w : ℂ) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2)

/-- The factor is positive. -/
theorem widen_pos (w : ℂ) : 0 < widen w := Real.sqrt_pos.2 (by positivity)

/-- The square of the factor. -/
theorem widen_sq (w : ℂ) : widen w ^ 2 = 1 + ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The map `(z, w) ↦ (z √(1 + |w|² + |w|⁴), w |w|²)` of the 3-sphere. -/
def flattenMap (x : S3) : S3 :=
  ⟨pt (z₁ x.1 * (widen (z₂ x.1) : ℂ)) (z₂ x.1 * ((‖z₂ x.1‖ ^ 2 : ℝ) : ℂ)), pt_mem_sphere (by
    have h := sq_add_sq_of_mem_sphere x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (widen_pos _).le, mul_pow, widen_sq,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖z₁ x.1‖ ^ 2 = 1 - ‖z₂ x.1‖ ^ 2 := by linarith
    rw [h1]; ring)⟩

/-- The first coordinate of the image. -/
theorem z₁_flattenMap (x : S3) : z₁ (flattenMap x).1 = z₁ x.1 * (widen (z₂ x.1) : ℂ) :=
  z₁_pt _ _

/-- The second coordinate of the image. -/
theorem z₂_flattenMap (x : S3) :
    z₂ (flattenMap x).1 = z₂ x.1 * ((‖z₂ x.1‖ ^ 2 : ℝ) : ℂ) :=
  z₂_pt _ _

/-- The map is smooth. -/
theorem contMDiff_flattenMap : ContMDiff (𝓡 3) (𝓡 3) ∞ flattenMap := by
  have hw : ContDiff ℝ ∞ widen :=
    ((contDiff_const.add (contDiff_id.norm_sq ℂ)).add ((contDiff_id.norm_sq ℂ).pow 2)).sqrt
      fun w => by positivity
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : S3 => pt (z₁ x.1 * (widen (z₂ x.1) : ℂ))
        (z₂ x.1 * ((‖z₂ x.1‖ ^ 2 : ℝ) : ℂ)) :=
    ((SphereSquareCover.contDiff_pt'.comp ((contDiff_fst.mul
      (Complex.ofRealCLM.contDiff.comp (hw.comp contDiff_snd))).prodMk
      (contDiff_snd.mul (Complex.ofRealCLM.contDiff.comp (contDiff_snd.norm_sq ℂ))))).contMDiff.comp
        (BranchedCover.contMDiff_z₁.prodMk_space BranchedCover.contMDiff_z₂))
  exact hf.codRestrict_sphere fun x => (flattenMap x).2

/-- The map is a bijection of the sphere. -/
theorem bijective_flattenMap : Function.Bijective flattenMap := by
  constructor
  · intro x y h
    have h₁ := congrArg (fun u : S3 => z₁ u.1) h
    have h₂ := congrArg (fun u : S3 => z₂ u.1) h
    simp only [z₁_flattenMap, z₂_flattenMap] at h₁ h₂
    have hn : ‖z₂ x.1‖ = ‖z₂ y.1‖ := by
      have := congrArg norm h₂
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
      rw [← pow_succ', ← pow_succ'] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 this
    have hw : z₂ x.1 = z₂ y.1 := by
      rcases eq_or_ne ‖z₂ x.1‖ 0 with h0 | h0
      · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (hn ▸ h0 : ‖z₂ y.1‖ = 0)]
      · rw [← hn] at h₂
        exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 h0)) h₂
    refine BranchedCover.sphere_ext ?_ hw
    rw [hw] at h₁
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (widen_pos _).ne') h₁
  · intro y
    set t : ℝ := ‖z₂ y.1‖ ^ ((3 : ℕ) : ℝ)⁻¹ with ht
    have ht0 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have ht3 : t ^ 3 = ‖z₂ y.1‖ := Real.rpow_inv_natCast_pow (norm_nonneg _) (by norm_num)
    set w : ℂ := z₂ y.1 * (((t ^ 2)⁻¹ : ℝ) : ℂ) with hw
    have hwn : ‖w‖ = t := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← ht3]
      rcases eq_or_ne t 0 with h0 | h0
      · simp [h0]
      · field_simp
    have hww : w * ((‖w‖ ^ 2 : ℝ) : ℂ) = z₂ y.1 := by
      rw [hwn, hw, mul_assoc, ← Complex.ofReal_mul]
      rcases eq_or_ne t 0 with h0 | h0
      · rw [h0] at ht3
        have hy : z₂ y.1 = 0 := norm_eq_zero.1 (by rw [← ht3]; norm_num)
        rw [hy, zero_mul]
      · rw [inv_mul_cancel₀ (pow_ne_zero 2 h0), Complex.ofReal_one, mul_one]
    set z : ℂ := z₁ y.1 * (((widen w)⁻¹ : ℝ) : ℂ) with hz
    have hzz : z * (widen w : ℂ) = z₁ y.1 := by
      rw [hz, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (widen_pos w).ne',
        Complex.ofReal_one, mul_one]
    have hmem : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h := sq_add_sq_of_mem_sphere y
      rw [← hzz, ← ht3, ← hwn, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (widen_pos _).le, mul_pow, widen_sq] at h
      refine mul_right_cancel₀ (b := 1 + ‖w‖ ^ 2 + (‖w‖ ^ 2) ^ 2) (by positivity) ?_
      linear_combination h
    refine ⟨⟨pt z w, pt_mem_sphere hmem⟩, BranchedCover.sphere_ext ?_ ?_⟩
    · rw [z₁_flattenMap, z₁_pt, z₂_pt, hzz]
    · rw [z₂_flattenMap, z₂_pt, hww]

/-- The map as a homeomorphism of the sphere. -/
def flatten : S3 ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_flattenMap)
    contMDiff_flattenMap.continuous

/-- The flattening is a 1-fold cyclic branched covering over the great circle. -/
theorem isCyclic_flatten :
    IsCyclicBranchedCoveringOverKnot Sphere3.greatCircle 1 flattenMap :=
  flatten.isCyclicBranchedCoveringOverKnot_greatCircle

/-! ### The orientation -/

/-- The flattening in the coordinates `(z, θ)` off the great circle. -/
def coordFlat (q : ℂ × ℝ) : ℂ × ℝ :=
  (Real.sqrt (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2) • q.1, q.2)

/-- The flattening in the coordinates `(z, θ)`. -/
theorem flattenMap_axisPoint (q : ℂ × ℝ) :
    flattenMap (axisPoint q) = axisPoint (coordFlat q) := by
  set A : ℝ := 1 + ‖q.1‖ ^ 2 with hA'
  have hA : 0 < A := by positivity
  have hB : (0 : ℝ) < 3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2 := by positivity
  have hn : Real.sqrt (1 + ‖(coordFlat q).1‖ ^ 2) = A * Real.sqrt A := by
    rw [coordFlat, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hB.le, show 1 + (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2) * ‖q.1‖ ^ 2 =
        A ^ 2 * A by rw [hA']; ring, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hw : ‖z₂ (axisPoint q).1‖ ^ 2 = A⁻¹ := by
    rw [norm_z₂_axisPoint, inv_pow, Real.sq_sqrt hA.le]
  have hst : widen (z₂ (axisPoint q).1) =
      Real.sqrt (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2) / A := by
    rw [widen, hw, show 1 + A⁻¹ + A⁻¹ ^ 2 =
      (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2) / A ^ 2 by
        rw [hA']; field_simp; ring, Real.sqrt_div hB.le, Real.sqrt_sq hA.le]
  refine BranchedCover.sphere_ext ?_ ?_
  · rw [z₁_flattenMap, z₁_axisPoint, z₁_axisPoint (coordFlat q), hn, hst, coordFlat,
      Complex.real_smul]
    push_cast
    field_simp
    rw [hA']
    push_cast
    ring
  · rw [z₂_flattenMap, hw, z₂_axisPoint, z₂_axisPoint (coordFlat q), hn]
    simp only [coordFlat, mul_inv]
    push_cast
    ring

/-- The derivative of the flattening in the coordinates `(z, θ)` is bijective, and a positive
multiple of the identity on the plane at the origin. -/
theorem exists_hasFDerivAt_coordFlat (q : ℂ × ℝ) :
    ∃ a c : ℝ, 0 < a ∧ 0 ≤ c ∧ ∀ v : ℂ × ℝ,
      fderiv ℝ coordFlat q v = (a • v.1 + (c * inner ℝ q.1 v.1) • q.1, v.2) := by
  have hn : HasFDerivAt (fun p : ℂ × ℝ => ‖p.1‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q :=
    hasFDerivAt_fst.norm_sq
  have hf := ((hn.const_mul (3 : ℝ)).const_add (3 : ℝ)).add (hn.pow 2)
  have hd := ((hf.sqrt (by simp only [Pi.add_apply]; positivity)).smul hasFDerivAt_fst).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  refine ⟨Real.sqrt (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2),
    (3 + 2 * ‖q.1‖ ^ 2) / Real.sqrt (3 + 3 * ‖q.1‖ ^ 2 + (‖q.1‖ ^ 2) ^ 2),
    Real.sqrt_pos.2 (by positivity), by positivity, fun v => ?_⟩
  rw [show fderiv ℝ coordFlat q v = _ from DFunLike.congr_fun hd.fderiv v]
  refine Prod.ext ?_ rfl
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Pi.add_apply]
  congr 2
  push_cast
  ring

/-- The derivative in the coordinates `(z, θ)` is bijective. -/
theorem bijective_fderiv_coordFlat (q : ℂ × ℝ) :
    Function.Bijective (fderiv ℝ coordFlat q) := by
  obtain ⟨a, c, ha, hc, hv⟩ := exists_hasFDerivAt_coordFlat q
  have hinj : Function.Injective (fderiv ℝ coordFlat q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
    rw [hv] at hv0
    have h1 : a • v.1 + (c * inner ℝ q.1 v.1) • q.1 = 0 := congrArg Prod.fst hv0
    have h3 := congrArg (fun w => inner ℝ v.1 w) h1
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, real_inner_comm q.1 v.1] at h3
    have h5 : 0 ≤ c * (inner ℝ q.1 v.1 * inner ℝ q.1 v.1) := mul_nonneg hc (mul_self_nonneg _)
    have h4 : ‖v.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.1‖]
    exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4))
      (congrArg Prod.snd hv0 : v.2 = 0)
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ coordFlat q).toLinearMap) hinj⟩

/-- The chain rule for the flattening and the coordinates `(z, θ)`. -/
theorem mfderiv_flattenMap_axisPoint (q : ℂ × ℝ) (v : ℂ × ℝ) :
    mfderiv (𝓡 3) (𝓡 3) flattenMap (axisPoint q)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (coordFlat q) (fderiv ℝ coordFlat q v) := by
  have hs := (contMDiff_flattenMap.mdifferentiable (by simp)) (axisPoint q)
  have ha := fun r => (contMDiff_axisPoint.mdifferentiable (by simp)) r
  have hcd : ContDiff ℝ ∞ coordFlat :=
    ((((contDiff_const.add (contDiff_const.mul (contDiff_fst.norm_sq ℂ))).add
      ((contDiff_fst.norm_sq ℂ).pow 2)).sqrt fun q => by positivity).smul contDiff_fst).prodMk
        contDiff_snd
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) coordFlat q :=
    hcd.contMDiff.mdifferentiable (by simp) q
  have h1 := mfderiv_comp q hs (ha q)
  have h2 := mfderiv_comp q (ha (coordFlat q)) hc
  rw [show flattenMap ∘ axisPoint = axisPoint ∘ coordFlat from funext flattenMap_axisPoint] at h1
  rw [mfderiv_eq_fderiv] at h2
  exact DFunLike.congr_fun (h1.symm.trans h2) v

/-- The flattening preserves the orientation of the sphere off the great circle. -/
theorem preservesAt_flattenMap {x : S3} (hx : x ∉ Sphere3.greatCircle) :
    (Manifold.sphereOrientation 3).PreservesAt (Manifold.sphereOrientation 3) flattenMap x := by
  set x₀ : S3 := axisPoint (0, 0) with hx₀
  have hmem : x₀ ∈ Sphere3.greatCircleᶜ := fun h =>
    z₂_axisPoint_ne_zero _ ((mem_greatCircle_iff_z₂ _).1 h)
  have hfix : flattenMap x₀ = x₀ := by
    rw [hx₀, flattenMap_axisPoint]; simp [coordFlat]
  have hopen : IsOpen (Sphere3.greatCircleᶜ : Set S3) := by
    rw [show Sphere3.greatCircle = {y : S3 | z₂ y.1 = 0} from Set.ext mem_greatCircle_iff_z₂]
    exact (isClosed_eq (continuous_z₂.comp continuous_subtype_val)
      continuous_const).isOpen_compl
  have hbij : ∀ y ∈ (Sphere3.greatCircleᶜ : Set S3),
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) flattenMap y) := by
    intro y hy
    obtain ⟨q, rfl⟩ := exists_axisPoint_eq (fun h => hy ((mem_greatCircle_iff_z₂ y).2 h))
    refine (Function.Bijective.of_comp_iff _
      (SphereSquareCover.bijective_mfderiv_axisPoint q)).1 ?_
    refine (?_ : Function.Bijective (fun v => mfderiv (𝓡 3) (𝓡 3) flattenMap (axisPoint q)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v)))
    have key : ∀ v, mfderiv (𝓡 3) (𝓡 3) flattenMap (axisPoint q)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint q v) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (coordFlat q) (fderiv ℝ coordFlat q v) :=
      mfderiv_flattenMap_axisPoint q
    simp only [key]
    exact (SphereSquareCover.bijective_mfderiv_axisPoint _).comp (bijective_fderiv_coordFlat q)
  refine Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected hopen
    Sphere3.isConnected_compl_greatCircle.isPreconnected
    ((contMDiff_flattenMap.of_le (by simp)).contMDiffOn) hbij hmem ?_ hx
  let D : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) :=
    LinearEquiv.ofBijective (fderiv ℝ coordFlat (0, 0)).toLinearMap (bijective_fderiv_coordFlat _)
  let P : (ℂ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (0, 0)).toLinearMap
      (SphereSquareCover.bijective_mfderiv_axisPoint _)
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (P.symm.trans D).trans P
  obtain ⟨a, c, ha, -, hv⟩ := exists_hasFDerivAt_coordFlat (0, 0)
  have hD : (D : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) =
      LinearMap.prodMap (a • LinearMap.id) LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    show fderiv ℝ coordFlat (0, 0) v = _
    rw [hv]
    simp
  have hdet : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    have : (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (P : (ℂ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ (D : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) ∘ₗ
          (P.symm : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (ℂ × ℝ)) := LinearMap.ext fun _ => rfl
    rw [this, LinearMap.det_conj, hD, LinearMap.det_prodMap, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id]
    positivity
  refine ⟨L, fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := P.surjective v
    have := mfderiv_flattenMap_axisPoint (0, 0) w
    show P (D (P.symm (P w))) = _
    rw [P.symm_apply_apply]
    refine Eq.trans ?_ this.symm
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (0, 0) _ = _
    rw [show coordFlat (0, 0) = ((0, 0) : ℂ × ℝ) by simp [coordFlat]]
    rfl
  · rw [hfix]
    simp only [finCongr_refl, _root_.Orientation.reindex_refl]
    exact SphereSquareCover.map_orientation_eq (E := EuclideanSpace ℝ (Fin 3)) L hdet
      ((Manifold.sphereOrientation 3).toFun x₀)

/-! ### The great circle -/

/-- The crossing curve is flattened to first order. -/
theorem mfderiv_flattenMap_comp_crossing :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (flattenMap ∘ crossing) 0 (1 : ℝ) = 0 := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (flattenMap ∘ crossing) 0 :=
    ((contMDiff_flattenMap.comp SphereSquareCover.contMDiff_crossing).mdifferentiable (by simp)) 0
  have hj : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) (flattenMap (crossing 0)) :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp) _
  refine mfderiv_coe_sphere_injective (n := 3) (flattenMap (crossing 0)) ?_
  rw [map_zero]
  have h := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hj hγ) (1 : ℝ)
  refine h.symm.trans ?_
  have hc : ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘ flattenMap ∘ crossing = fun r : ℝ =>
      pt ((Real.cos r * Real.sqrt (1 + Real.sin r ^ 2 + (Real.sin r ^ 2) ^ 2) : ℝ) : ℂ)
        ((Real.sin r * Real.sin r ^ 2 : ℝ) : ℂ) := by
    funext r
    simp only [Function.comp_apply, flattenMap, crossing, widen, z₁_pt, z₂_pt, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    push_cast
    rfl
  rw [hc, mfderiv_eq_fderiv]
  show fderiv ℝ (fun r : ℝ =>
      pt ((Real.cos r * Real.sqrt (1 + Real.sin r ^ 2 + (Real.sin r ^ 2) ^ 2) : ℝ) : ℂ)
        ((Real.sin r * Real.sin r ^ 2 : ℝ) : ℂ)) 0 (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 4))
  refine (fderiv_apply_one_eq_deriv).trans (HasDerivAt.deriv ?_)
  have h1 : HasDerivAt
      (fun r : ℝ => Real.cos r * Real.sqrt (1 + Real.sin r ^ 2 + (Real.sin r ^ 2) ^ 2)) 0 0 := by
    have := (Real.hasDerivAt_cos 0).fun_mul
      (((((Real.hasDerivAt_sin 0).fun_pow 2).const_add (1 : ℝ)).add
        (((Real.hasDerivAt_sin 0).fun_pow 2).fun_pow 2)).sqrt (by norm_num))
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun r : ℝ => Real.sin r * Real.sin r ^ 2) 0 0 := by
    exact ((Real.hasDerivAt_sin 0).fun_mul
      ((Real.hasDerivAt_sin 0).fun_pow 2)).congr_deriv (by simp)
  have hlin : ∀ a b : ℝ, pt (a : ℂ) (b : ℂ) = a • pt 1 0 + b • pt 0 1 := fun a b => by
    ext i
    fin_cases i <;> simp [pt]
  simp only [hlin]
  exact ((h1.smul_const (pt 1 0)).fun_add (h2.smul_const (pt 0 1))).congr_deriv (by simp)

/-- The flattening has no smooth branching index `1` on the great circle. -/
theorem not_hasSmoothBranchingIndex_flattenMap :
    ¬ HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) flattenMap Sphere3.greatCircle (crossing 0) 1 := by
  rintro ⟨-, e, e', hx, -, -, hmaps, -, heq, -⟩
  set x : S3 := crossing 0 with hx0
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e x := e.mdifferentiableAt (by simp) hx
  have hd' : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e' (flattenMap x) :=
    e'.mdifferentiableAt (by simp) (hmaps hx)
  have hp := (contMDiff_flattenMap.mdifferentiable (by simp)) x
  have hcd := (SphereSquareCover.contMDiff_crossing.mdifferentiable (by simp)) (0 : ℝ)
  have hev : e' ∘ flattenMap ∘ crossing =ᶠ[𝓝 (0 : ℝ)] e ∘ crossing := by
    filter_upwards [SphereSquareCover.contMDiff_crossing.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with r hr
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, heq _ hr, pow_one]
  have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (e ∘ crossing) 0 (1 : ℝ) = 0 := by
    have h := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (g := e') (f := flattenMap ∘ crossing) hd' (hp.comp 0 hcd)) (1 : ℝ)
    rw [← hev.mfderiv_eq]
    refine h.trans ?_
    show mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) e' (flattenMap x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (flattenMap ∘ crossing) 0 (1 : ℝ)) = 0
    rw [mfderiv_flattenMap_comp_crossing, map_zero]
  have hinv : e.symm ∘ e ∘ crossing =ᶠ[𝓝 (0 : ℝ)] crossing := by
    filter_upwards [SphereSquareCover.contMDiff_crossing.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with r hr
    exact e.left_inv hr
  have hdc : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) crossing 0 (1 : ℝ) = 0 := by
    have hs : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e.symm (e x) :=
      e.symm.mdifferentiableAt (by simp) (e.map_source hx)
    have h := DFunLike.congr_fun
      (mfderiv_comp (0 : ℝ) (g := e.symm) (f := e ∘ crossing) hs (hd.comp 0 hcd)) (1 : ℝ)
    rw [← hinv.mfderiv_eq]
    refine h.trans ?_
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) e.symm (e x)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (e ∘ crossing) 0 (1 : ℝ)) = 0
    rw [h0, map_zero]
  have hz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y : S3 => z₂ y.1) x :=
    BranchedCover.contMDiff_z₂.mdifferentiable (by simp) _
  have h3 := DFunLike.congr_fun (mfderiv_comp (0 : ℝ) hz hcd) (1 : ℝ)
  rw [show (fun y : S3 => z₂ y.1) ∘ crossing = fun r : ℝ => (Real.sin r : ℂ) by
    funext r; simp [crossing], mfderiv_eq_fderiv] at h3
  have h4 : fderiv ℝ (fun r : ℝ => (Real.sin r : ℂ)) 0 (1 : ℝ) = 1 := by
    rw [fderiv_apply_one_eq_deriv, (Real.hasDerivAt_sin 0).ofReal_comp.deriv, Real.cos_zero,
      Complex.ofReal_one]
  refine one_ne_zero (α := ℂ) (h4.symm.trans (h3.trans ?_))
  show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y : S3 => z₂ y.1) x
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) crossing 0 (1 : ℝ)) = 0
  rw [hdc, map_zero]

/-- Topologically the flattening has branching index `1` on the great circle. -/
theorem hasBranchingIndex_flattenMap {x : S3} (hx : x ∈ Sphere3.greatCircle) :
    HasBranchingIndex ℝ flattenMap Sphere3.greatCircle x 1 := by
  have hfx : flattenMap x ∈ Sphere3.greatCircle := by
    rw [mem_greatCircle_iff_z₂] at hx ⊢
    rw [z₂_flattenMap, hx, zero_mul]
  obtain ⟨h0, e, e', h1, h2, h3, h4, h5, h6, h7⟩ :=
    SphereSquareCover.hasSmoothBranchingIndex_id hfx
  refine HasBranchingIndex.iff_charts.2 ⟨h0, flatten.toOpenPartialHomeomorph.trans
    e.toOpenPartialHomeomorph, e'.toOpenPartialHomeomorph, ⟨mem_univ x, h1⟩, ?_, h3,
    fun y hy => h4 hy.2, h5, fun y hy => h6 _ hy.2, h7⟩
  simpa using h2

end SphereFlattening
