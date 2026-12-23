/-
The new solid tori about the belt circles of the double of a planar handlebody.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.PlaneSphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles

/-!
# The solid tori about the belt circles

About the belt circle over the rim of a hole the double of the planar handlebody is a product of
the circle and a disc.  These solid tori are glued to the tubes about the circles of the sphere by
the exchange of the two circles, so the double is surgery of the sphere on the circles framed in
their planes.

## Main definitions

* `Canon.DoubleModel.tubeRadius`, `Canon.DoubleModel.modelTube`,
  `Canon.DoubleModel.modelTubeInv`, `Canon.DoubleModel.modelTubeRegion`.

## Main results

* `Canon.DoubleModel.ofSphere_circleTube`: the gluing.
-/

noncomputable section

open Set Filter Complex
open scoped ContDiff Topology Manifold

namespace Canon.DoubleModel

open OpenPartialHomeomorph (univUnitBall)

variable {g : ℕ}

/-- The radius of the new tori in the fibre. -/
def tubeWidth : ℝ := √(edgeFun (1 / 8)) / 2

/-- The radius of the tubes about the circles of the sphere. -/
def tubeRadius (g : ℕ) : ℝ := holeScale * tubeWidth / √(discRadius g ^ 2 + 1)

/-- The width of a model tube is positive. -/
theorem tubeWidth_pos : 0 < tubeWidth :=
  half_pos (Real.sqrt_pos.2 (edgeFun_pos (by norm_num)))

/-- The radius of a tube about a circle of the sphere is positive. -/
theorem tubeRadius_pos (g : ℕ) : 0 < tubeRadius g :=
  div_pos (mul_pos holeScale_pos tubeWidth_pos) (sqrt_scale_pos g)

/-- The squared tube width is below the edge function at `1/8`. -/
theorem sq_tubeWidth_lt : tubeWidth ^ 2 < edgeFun (1 / 8) := by
  have h : 0 < edgeFun (1 / 8) := edgeFun_pos (by norm_num)
  rw [tubeWidth, div_pow, Real.sq_sqrt h.le]
  linarith

/-- The scaled tube width is below `1/2`. -/
theorem holeScale_mul_tubeWidth_lt : holeScale * tubeWidth < 1 / 2 := by
  have h := holeScale_mul_lt_one (f := 1 / 8)
  rw [tubeWidth, ← mul_div_assoc]
  linarith

/-- Each tube about a circle of the sphere stays within the unit interval of its coordinate. -/
theorem abs_sphereCentre_add_tubeRadius_le (i : Fin g) :
    |sphereCentre g i| + tubeRadius g ≤ 1 := by
  rw [abs_of_pos (sphereCentre_pos i), sphereCentre, tubeRadius, ← add_div,
    div_le_one (sqrt_scale_pos g)]
  refine le_trans ?_ (Real.le_sqrt_of_sq_le (show discRadius g ^ 2 ≤ discRadius g ^ 2 + 1 by
    linarith))
  linarith [holeCentre_add_one_le i, holeScale_mul_tubeWidth_lt]

/-- The tubes about different circles of the sphere do not meet. -/
theorem pairwise_tubeRadius_le (g : ℕ) :
    Pairwise fun i j => tubeRadius g + tubeRadius g ≤ |sphereCentre g i - sphereCentre g j| := by
  intro i j hij
  rw [sphereCentre, sphereCentre, ← sub_div, abs_div, abs_of_pos (sqrt_scale_pos g), tubeRadius,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sqrt_scale_pos g).le
  have h : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    have : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
      Int.one_le_abs fun e => hij (Fin.ext (by omega))
    exact_mod_cast this
  have e : holeCentre g i - holeCentre g j = 3 * (((i : ℕ) : ℝ) - (j : ℕ)) := by
    simp only [holeCentre]; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [holeScale_mul_tubeWidth_lt]

/-! ### The factor with a given profile -/

/-- The factor with a given value of the profile near a circle. -/
def edgeInv (t : ℝ) : ℝ := Function.invFunOn edgeFun (Iio (1 / 2)) t

/-- The edge function is strictly increasing below `1/2`. -/
theorem strictMonoOn_edgeFun : StrictMonoOn edgeFun (Iio (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iio _) contDiff_edgeFun.continuous.continuousOn fun f hf =>
    deriv_edgeFun_pos (by simpa using hf)

/-- The inverse of the edge function recovers a gap below `1/2`. -/
theorem edgeInv_edgeFun {f : ℝ} (h : f < 1 / 2) : edgeInv (edgeFun f) = f :=
  strictMonoOn_edgeFun.injOn.leftInvOn_invFunOn h

/-- On `[0, edgeFun (1/8)]` the inverse of the edge function takes values in `[0, 1/8]` and is a
right inverse. -/
theorem edgeInv_spec {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ edgeFun (1 / 8)) :
    0 ≤ edgeInv t ∧ edgeInv t ≤ 1 / 8 ∧ edgeFun (edgeInv t) = t := by
  obtain ⟨f, hf, rfl⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    contDiff_edgeFun.continuous.continuousOn
    (show t ∈ Icc (edgeFun 0) (edgeFun (1 / 8)) by rw [edgeFun_zero]; exact ⟨h0, h1⟩)
  rw [edgeInv_edgeFun (by linarith [hf.2])]
  exact ⟨hf.1, hf.2, rfl⟩

/-- The inverse of the edge function is smooth on `[0, edgeFun (1/8)]`. -/
theorem contDiffAt_edgeInv {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ edgeFun (1 / 8)) :
    ContDiffAt ℝ ∞ edgeInv t := by
  obtain ⟨-, hle, heq⟩ := edgeInv_spec h0 h1
  have := contDiffAt_invFunOn isOpen_Iio contDiff_edgeFun.contDiffOn strictMonoOn_edgeFun.injOn
    (mem_Iio.2 (by linarith : edgeInv t < 1 / 2)) (deriv_edgeFun_pos (by linarith))
  rwa [heq] at this

/-! ### The tori -/

/-- The fibre coordinate of a point of a new torus. -/
def tubeFibre (y : ℂ) : ℂ := tubeWidth • univUnitBall y

/-- The new solid torus about the belt circle of a hole. -/
def modelTube (g : ℕ) (i : Fin g) (p : Circle × ℂ) : ℂ × ℂ :=
  (holeCentre g i + √(1 + edgeInv (normSq (tubeFibre p.2))) • (p.1 : ℂ), tubeFibre p.2)

/-- The points of a new torus. -/
def modelTubeRegion (g : ℕ) (i : Fin g) : Set (ℂ × ℂ) :=
  {p | holeGap g i p.1 < 1 / 2 ∧ ‖p.2‖ < tubeWidth}

/-- The inverse of a new torus. -/
def modelTubeInv (g : ℕ) (i : Fin g) (p : ℂ × ℂ) : Circle × ℂ :=
  (Circle.exp (p.1 - holeCentre g i).arg, univUnitBall.symm (tubeWidth⁻¹ • p.2))

/-- The fibre coordinate of a model tube is shorter than the tube width. -/
theorem norm_tubeFibre_lt (y : ℂ) : ‖tubeFibre y‖ < tubeWidth := by
  have h : univUnitBall y ∈ Metric.ball (0 : ℂ) 1 :=
    univUnitBall.map_source (mem_univ y)
  rw [mem_ball_zero_iff] at h
  rw [tubeFibre, norm_smul, Real.norm_of_nonneg tubeWidth_pos.le]
  exact mul_lt_of_lt_one_right tubeWidth_pos h

/-- The squared fibre coordinate is at most the edge function at `1/8`. -/
theorem normSq_tubeFibre_le (y : ℂ) : normSq (tubeFibre y) ≤ edgeFun (1 / 8) := by
  rw [normSq_eq_norm_sq]
  nlinarith [norm_tubeFibre_lt y, norm_nonneg (tubeFibre y), sq_tubeWidth_lt]

/-- The gap belonging to a fibre coordinate lies in `[0, 1/8]` and has that squared length as edge
value. -/
theorem edgeInv_tubeFibre_spec (y : ℂ) :
    0 ≤ edgeInv (normSq (tubeFibre y)) ∧ edgeInv (normSq (tubeFibre y)) ≤ 1 / 8 ∧
      edgeFun (edgeInv (normSq (tubeFibre y))) = normSq (tubeFibre y) :=
  edgeInv_spec (normSq_nonneg _) (normSq_tubeFibre_le y)

/-- On a model tube the gap of its hole is the inverse edge value of the squared fibre length. -/
theorem holeGap_modelTube (i : Fin g) (p : Circle × ℂ) :
    holeGap g i (modelTube g i p).1 = edgeInv (normSq (tubeFibre p.2)) := by
  obtain ⟨h0, -, -⟩ := edgeInv_tubeFibre_spec p.2
  simp only [modelTube, holeGap, add_sub_cancel_left, normSq_smul, Circle.normSq_coe, mul_one]
  rw [Real.sq_sqrt (by linarith), add_sub_cancel_left]

/-- A model tube lies on the double and in its region. -/
theorem modelTube_mem (i : Fin g) (p : Circle × ℂ) :
    modelTube g i p ∈ modelSet g ∩ modelTubeRegion g i := by
  obtain ⟨-, h1, h2⟩ := edgeInv_tubeFibre_spec p.2
  have hg : holeGap g i (modelTube g i p).1 < 1 / 2 := by
    rw [holeGap_modelTube]; linarith
  refine ⟨?_, hg, norm_tubeFibre_lt p.2⟩
  show planeProfile g _ = normSq (tubeFibre p.2)
  rw [planeProfile_of_hole hg, holeGap_modelTube, h2]

/-- The inverse of a model tube is a left inverse. -/
theorem modelTubeInv_modelTube (i : Fin g) (p : Circle × ℂ) :
    modelTubeInv g i (modelTube g i p) = p := by
  obtain ⟨h0, -, -⟩ := edgeInv_tubeFibre_spec p.2
  refine Prod.ext ?_ ?_
  · simp only [modelTubeInv, modelTube, add_sub_cancel_left, real_smul,
      Complex.arg_real_mul _ (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 +
        edgeInv (normSq (tubeFibre p.2))))]
    exact Circle.exp_arg p.1
  · simp only [modelTubeInv, modelTube, tubeFibre, smul_smul,
      inv_mul_cancel₀ tubeWidth_pos.ne', one_smul]
    exact univUnitBall.left_inv (mem_univ _)

/-- On the double and in the region, the inverse of a model tube is a right inverse. -/
theorem modelTube_modelTubeInv {i : Fin g} {p : ℂ × ℂ} (hp : p ∈ modelSet g)
    (hr : p ∈ modelTubeRegion g i) : modelTube g i (modelTubeInv g i p) = p := by
  obtain ⟨hgap, hw⟩ := hr
  have hfib : tubeFibre (modelTubeInv g i p).2 = p.2 := by
    simp only [modelTubeInv, tubeFibre]
    rw [univUnitBall.right_inv (show tubeWidth⁻¹ • p.2 ∈ Metric.ball (0 : ℂ) 1 by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg tubeWidth_pos.le,
        inv_mul_lt_iff₀ tubeWidth_pos, mul_one]
      exact hw), smul_smul, mul_inv_cancel₀ tubeWidth_pos.ne', one_smul]
  have hf : edgeInv (normSq p.2) = holeGap g i p.1 := by
    rw [← show planeProfile g p.1 = normSq p.2 from hp, planeProfile_of_hole hgap,
      edgeInv_edgeFun hgap]
  refine Prod.ext ?_ hfib
  simp only [modelTube]
  rw [hfib, hf, sqrt_one_add_holeGap]
  simp only [modelTubeInv, real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I,
    add_sub_cancel]

/-- A model tube is smooth. -/
theorem contMDiff_modelTube (i : Fin g) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (modelTube g i) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  intro p
  obtain ⟨h0, -, -⟩ := edgeInv_tubeFibre_spec p.2
  have hfib : ContDiff ℝ ∞ tubeFibre :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (E := ℂ)).const_smul tubeWidth
  have hs : ContDiffAt ℝ ∞ (fun y => √(1 + edgeInv (normSq (tubeFibre y)))) p.2 :=
    (contDiffAt_const.add ((contDiffAt_edgeInv (normSq_nonneg _) (normSq_tubeFibre_le p.2)).comp p.2
      (contDiff_normSq.comp hfib).contDiffAt)).sqrt
        (show (1 + edgeInv (normSq (tubeFibre p.2)) : ℝ) ≠ 0 by linarith)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  exact (contMDiffAt_const.add ((hs.contMDiffAt.comp p contMDiffAt_snd).smul
    ((hcoe.comp contMDiff_fst) p))).prodMk_space (hfib.contMDiff.contMDiffAt.comp p contMDiffAt_snd)

/-- The inverse of a model tube is smooth off the centre of the hole and within the tube width. -/
theorem contMDiffAt_modelTubeInv {i : Fin g} {p : ℂ × ℂ} (hz : p.1 ≠ holeCentre g i)
    (hw : ‖p.2‖ < tubeWidth) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (modelTubeInv g i) p := by
  refine ContMDiffAt.prodMk ?_ ?_
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun q : ℂ × ℂ => ((1 : Circle), q.1 - holeCentre g i)) p :=
      contMDiffAt_const.prodMk (contDiffAt_fst.sub contDiffAt_const).contMDiffAt
    exact ((contMDiffOn_exchangeCircles.contMDiffAt (offCore.isOpen.mem_nhds
      (show ((1 : Circle), p.1 - holeCentre g i) ∈ offCore from sub_ne_zero.2 hz))).comp p h1).fst
  · have hball : tubeWidth⁻¹ • p.2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg tubeWidth_pos.le,
        inv_mul_lt_iff₀ tubeWidth_pos, mul_one]
      exact hw
    exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds hball)).comp (f := fun q : ℂ × ℂ => tubeWidth⁻¹ • q.2) p
      (contDiffAt_snd.const_smul tubeWidth⁻¹)).contMDiffAt

/-- The regions of the tubes about different holes are disjoint. -/
theorem disjoint_modelTubeRegion {i j : Fin g} (h : i ≠ j) :
    Disjoint (modelTubeRegion g i) (modelTubeRegion g j) :=
  disjoint_left.2 fun p hi hj => by linarith [hj.1, holeGap_half_le hi.1 h]

/-- The belt circle is the core of the torus. -/
theorem modelTube_zero (i : Fin g) (z : Circle) :
    modelTube g i (z, 0) = (holeCentre g i + (z : ℂ), 0) := by
  have e : edgeInv 0 = 0 := by
    conv_lhs => rw [← edgeFun_zero]
    exact edgeInv_edgeFun (by norm_num)
  have hf : tubeFibre 0 = 0 := by simp [tubeFibre]
  simp [modelTube, hf, e]

/-- A point of the double off the belts is on no core. -/
theorem notMem_offBelts_modelTube_zero (i : Fin g) (z : Circle) :
    modelTube g i (z, 0) ∉ offBelts g := fun h => by
  have h' := h.2 i
  rw [modelTube_zero] at h'
  simp [holeGap] at h'

/-- Every point of the double is off the belts or on one of them. -/
theorem exists_modelTube_zero_eq {p : ℂ × ℂ} (hp : p ∈ modelSet g) (h : p ∉ offBelts g) :
    ∃ i z, modelTube g i (z, 0) = p := by
  have hnn : 0 ≤ planeProfile g p.1 := by
    rw [show planeProfile g p.1 = normSq p.2 from hp]; exact normSq_nonneg _
  obtain ⟨i, hi⟩ : ∃ i, holeGap g i p.1 ≤ 0 := by
    by_contra hc
    push Not at hc
    exact h ⟨hp, hc⟩
  have hi0 : holeGap g i p.1 = 0 := le_antisymm hi ((le_of_planeProfile_nonneg hnn).2 i)
  have hw : p.2 = 0 := normSq_eq_zero.1 (by
    rw [← show planeProfile g p.1 = normSq p.2 from hp, planeProfile_of_hole (i := i) (by linarith),
      hi0, edgeFun_zero])
  have h1 : ‖p.1 - holeCentre g i‖ = 1 := by
    rw [← sqrt_one_add_holeGap, hi0, add_zero, Real.sqrt_one]
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = p.1 - holeCentre g i :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
  refine ⟨i, z, ?_⟩
  rw [modelTube_zero, hz]
  exact Prod.ext (add_sub_cancel _ _) hw.symm

/-- A circle of the sphere is the core of its tube. -/
theorem coreCircle_circleTube (i : Fin g) :
    coreCircle (circleTube (sphereCentre g i) (tubeRadius g)) =
      {q | uCoord q = sphereCentre g i} := by
  have hε := tubeRadius_pos g
  have hc := abs_sphereCentre_add_tubeRadius_le i
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact uCoord_circleTube_zero hε hc z
  · intro hq
    have hmem : q ∈ tubeRegion (sphereCentre g i) (tubeRadius g) := by
      show ‖uCoord q - _‖ < _
      rw [show uCoord q = _ from hq, sub_self, norm_zero]
      exact hε
    refine ⟨(circleTubeInv (sphereCentre g i) (tubeRadius g) q).1, ?_⟩
    conv_rhs => rw [← circleTube_circleTubeInv hε hc hmem]
    refine congrArg _ (Prod.ext rfl ?_)
    simp [circleTubeInv, show uCoord q = _ from hq]

/-- The chart of the unit disc divides by the square root of one plus the squared length. -/
theorem univUnitBall_eq (x : ℂ) : univUnitBall x = (√(1 + ‖x‖ ^ 2))⁻¹ • x :=
  OpenPartialHomeomorph.univUnitBall_apply x

/-- The new torus is glued to the tube by the exchange of the two circles. -/
theorem ofSphere_circleTube (i : Fin g) {θ : Circle} {x : ℂ} (hx : x ≠ 0) :
    ofSphere g (circleTube (sphereCentre g i) (tubeRadius g) (θ, x)) =
      modelTube g i (exchangeCircles (θ, x)) := by
  have hε := tubeRadius_pos g
  have hc := abs_sphereCentre_add_tubeRadius_le i
  set R := discRadius g
  set b := (√(1 + ‖x‖ ^ 2))⁻¹
  have hb : 0 < b := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set ρ := tubeWidth * (b * ‖x‖) with hρdef
  have hρ : 0 < ρ := mul_pos tubeWidth_pos (mul_pos hb hxn)
  have hy : tubeFibre (exchangeCircles (θ, x)).2 = ρ • (θ : ℂ) := by
    simp only [tubeFibre, exchangeCircles, univUnitBall_eq, norm_mul, Complex.norm_real,
      Circle.norm_coe, mul_one, norm_norm, real_smul, hρdef, ofReal_mul, b]
    ring
  have hn : normSq (tubeFibre (exchangeCircles (θ, x)).2) = ρ ^ 2 := by
    rw [hy, normSq_smul, Circle.normSq_coe, mul_one]
  obtain ⟨hf0, hf1, hf2⟩ := edgeInv_tubeFibre_spec (exchangeCircles (θ, x)).2
  rw [hn] at hf0 hf1 hf2
  set f := edgeInv (ρ ^ 2)
  have hfpos : 0 < f := hf0.lt_of_ne fun e => by
    rw [← e, edgeFun_zero] at hf2
    exact (pow_pos hρ 2).ne hf2
  have hrad : holeFactor (holeScale * ρ) = f := by
    rw [show holeScale * ρ = holeRadius f by
      rw [holeRadius_of_le hf1, hf2, Real.sqrt_sq hρ.le], holeFactor_holeRadius hfpos]
  -- the point of the plane
  set z₀ : ℂ := holeCentre g i + (holeScale * (tubeWidth * b)) • x with hz₀
  have hz₀n : ‖z₀ - holeCentre g i‖ = holeScale * ρ := by
    rw [hz₀, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_pos holeScale_pos (mul_pos tubeWidth_pos hb)).le, hρdef]
    ring
  have hsmall : holeScale * ρ < 1 := by
    have h := norm_tubeFibre_lt (exchangeCircles (θ, x)).2
    rw [hy, norm_smul, Real.norm_of_nonneg hρ.le, Circle.norm_coe, mul_one] at h
    nlinarith [holeScale_mul_tubeWidth_lt, holeScale_pos]
  have hgap₀ : holeGap g i z₀ < 1 / 2 := by
    rw [holeGap, normSq_eq_norm_sq, hz₀n]
    nlinarith [mul_pos holeScale_pos hρ]
  have hlo := normSq_le_of_holeGap hgap₀
  have hu : discPoint (sphereCentre g i) (tubeRadius g) x = (√(R ^ 2 + 1))⁻¹ • z₀ := by
    simp only [discPoint, univUnitBall_eq, hz₀, sphereCentre, tubeRadius, real_smul,
      div_eq_mul_inv, ofReal_mul, ofReal_inv, b, R]
    ring
  have hshare : sphereShare R (normSq z₀) =
    normSq (discPoint (sphereCentre g i) (tubeRadius g) x) := by
    rw [hu, normSq_smul, inv_pow, Real.sq_sqrt (by positivity), sphereShare, shareRatio_of_le hlo]
    ring
  have hR2 : 0 < R ^ 2 := by have := two_le_discRadius g; positivity
  have hplane : planePoint g (discPoint (sphereCentre g i) (tubeRadius g) x) = z₀ := by
    rw [planePoint, ← hshare, shareInv_sphereShare (by linarith), shareRatio_of_le hlo, hu,
      one_div, Real.sqrt_inv, inv_inv, smul_smul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne', one_smul]
  have hfst : unsqueezeHoles g z₀ =
      holeCentre g i + √(1 + f) • ((Circle.exp x.arg : Circle) : ℂ) := by
    have hxe : x = ‖x‖ • ((Circle.exp x.arg : Circle) : ℂ) := by
      rw [real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [unsqueezeHoles_of_near hgap₀, hz₀n, hrad, hz₀, add_sub_cancel_left]
    conv_lhs => arg 2; arg 2; arg 2; rw [hxe]
    rw [smul_smul, smul_smul]
    congr 2
    rw [hρdef]
    have h1 := holeScale_pos.ne'
    have h2 := tubeWidth_pos.ne'
    field_simp
  have hgap : holeGap g i (holeCentre g i + √(1 + f) • ((Circle.exp x.arg : Circle) : ℂ)) = f := by
    rw [holeGap, add_sub_cancel_left, normSq_smul, Circle.normSq_coe, mul_one,
      Real.sq_sqrt (by linarith), add_sub_cancel_left]
  have hprof : planeProfile g (holeCentre g i + √(1 + f) • ((Circle.exp x.arg : Circle) : ℂ)) =
      ρ ^ 2 := by
    rw [planeProfile_of_hole (by rw [hgap]; linarith), hgap, hf2]
  have hsq : squeezeHoles g (unsqueezeHoles g z₀) = z₀ := by
    refine squeezeHoles_unsqueezeHoles fun j e => ?_
    have hj : holeGap g j z₀ < 1 / 2 := by rw [e]; simp [holeGap]; norm_num
    rcases eq_or_ne i j with rfl | hij
    · rw [e, sub_self, norm_zero] at hz₀n
      exact (mul_pos holeScale_pos hρ).ne hz₀n
    · linarith [holeGap_half_le hgap₀ hij]
  refine Prod.ext ?_ ?_
  · show unsqueezeHoles g (planePoint g (uCoord _)) = _
    rw [uCoord_circleTube hε hc, hplane, hfst]
    show _ = (holeCentre g i : ℂ) + _
    rw [hn]
    rfl
  · show (fibreFactor g (unsqueezeHoles g (planePoint g (uCoord _))))⁻¹ • fibreCoord _ =
      tubeFibre (exchangeCircles (θ, x)).2
    rw [uCoord_circleTube hε hc, fibreCoord_circleTube hε hc, hplane,
      fibreFactor_of_pos (by rw [hfst, hprof]; positivity), hsq, hfst, hprof, hshare, hy,
      smul_smul, Real.sqrt_div' _ (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    congr 1
    have := (sqrt_discPoint_pos hε hc x).ne'
    field_simp

end Canon.DoubleModel

end
