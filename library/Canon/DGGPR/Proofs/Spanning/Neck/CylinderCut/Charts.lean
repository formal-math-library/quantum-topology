/-
The charts of space in the balls of a cut cylinder over the sphere.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Maps

/-!
# The charts of the balls

Space is squashed into the open unit ball by `p ↦ p / √(1 + |p|²)`, the third coordinate turned at
the side `out = false`, and read in a model of the ball.  The ball of radius one goes onto the
closed ball left out by the exterior, and in the shell between the radii one and four the
coverings of the cylinder by the two exteriors differ by the turn.

## Main definitions

* `DGGPR.Spanning.spaceSquash`, `DGGPR.Spanning.spaceChart`.

## Main results

* `DGGPR.Spanning.preserves_spaceChart`: it is a chart of space, of the ball read backwards at
  the side `out = false`.
* `DGGPR.Spanning.spaceSquash_spaceCone`: it carries the cone in space to the cone in the ball.
* `DGGPR.Spanning.eCut_spaceChart_turn`, `DGGPR.Spanning.exists_turn_of_eCut_eq`: two points of
  the exteriors have one image exactly by the turn.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter Manifold

noncomputable section

namespace DGGPR.Spanning

/-- The third coordinate turned at the side `out = false`. -/
def flipSide (out : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1, p.2.1, outward out * p.2.2)

/-- Space squashed into the open unit ball. -/
def spaceSquash (out : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 + sqRadius p))⁻¹ • flipSide out p

/-- The inverse of the squash. -/
def spaceUnsquash (out : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (√(1 - sqRadius p))⁻¹ • flipSide out p

theorem sqRadius_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ sqRadius p := by unfold sqRadius; positivity

theorem contDiff_sqRadius : ContDiff ℝ ∞ sqRadius := by unfold sqRadius; fun_prop

theorem contDiff_flipSide (out : Bool) : ContDiff ℝ ∞ (flipSide out) := by
  unfold flipSide; fun_prop

theorem flipSide_flipSide (out : Bool) (p : ℝ × ℝ × ℝ) : flipSide out (flipSide out p) = p := by
  cases out <;> simp [flipSide, outward]

theorem flipSide_smul (out : Bool) (c : ℝ) (p : ℝ × ℝ × ℝ) :
    flipSide out (c • p) = c • flipSide out p := by
  simp [flipSide, mul_left_comm]

theorem sqRadius_flipSide (out : Bool) (p : ℝ × ℝ × ℝ) :
    sqRadius (flipSide out p) = sqRadius p := by
  cases out <;> simp [flipSide, outward, sqRadius]

theorem sqRadius_spaceSquash (out : Bool) (p : ℝ × ℝ × ℝ) :
    sqRadius (spaceSquash out p) = sqRadius p / (1 + sqRadius p) := by
  rw [spaceSquash, sqRadius_smul, sqRadius_flipSide, inv_pow,
    Real.sq_sqrt (by linarith [sqRadius_nonneg p]), inv_mul_eq_div]

theorem sqRadius_spaceSquash_lt (out : Bool) (p : ℝ × ℝ × ℝ) :
    sqRadius (spaceSquash out p) < 1 := by
  have := sqRadius_nonneg p
  rw [sqRadius_spaceSquash, div_lt_one (by linarith)]
  linarith

theorem spaceUnsquash_spaceSquash (out : Bool) (p : ℝ × ℝ × ℝ) :
    spaceUnsquash out (spaceSquash out p) = p := by
  have h : 0 < 1 + sqRadius p := by linarith [sqRadius_nonneg p]
  rw [spaceUnsquash, sqRadius_spaceSquash, spaceSquash, flipSide_smul, flipSide_flipSide,
    smul_smul, show 1 - sqRadius p / (1 + sqRadius p) = (1 + sqRadius p)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem spaceSquash_spaceUnsquash (out : Bool) {p : ℝ × ℝ × ℝ} (hp : sqRadius p < 1) :
    spaceSquash out (spaceUnsquash out p) = p := by
  have h : 0 < 1 - sqRadius p := by linarith
  have e : sqRadius (spaceUnsquash out p) = sqRadius p / (1 - sqRadius p) := by
    rw [spaceUnsquash, sqRadius_smul, sqRadius_flipSide, inv_pow, Real.sq_sqrt h.le, inv_mul_eq_div]
  rw [spaceSquash, e, spaceUnsquash, flipSide_smul, flipSide_flipSide, smul_smul,
    show 1 + sqRadius p / (1 - sqRadius p) = (1 - sqRadius p)⁻¹ by field_simp; ring,
    Real.sqrt_inv, inv_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 h).ne', one_smul]

theorem contDiff_spaceSquash (out : Bool) : ContDiff ℝ ∞ (spaceSquash out) :=
  (((contDiff_const.add contDiff_sqRadius).sqrt fun p =>
      (show (0 : ℝ) < 1 + sqRadius p by linarith [sqRadius_nonneg p]).ne').inv fun p =>
    (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + sqRadius p by linarith [sqRadius_nonneg p])).ne').smul
    (contDiff_flipSide out)

theorem contDiffAt_spaceUnsquash (out : Bool) {p : ℝ × ℝ × ℝ} (hp : sqRadius p < 1) :
    ContDiffAt ℝ ∞ (spaceUnsquash out) p :=
  (((contDiff_const.sub contDiff_sqRadius).contDiffAt.sqrt
      (show (0 : ℝ) < 1 - sqRadius p by linarith).ne').inv
    (Real.sqrt_pos.2 (show (0 : ℝ) < 1 - sqRadius p by linarith)).ne').smul
    (contDiff_flipSide out).contDiffAt

/-- The squash carries the cone in space to the cone in the ball. -/
theorem spaceSquash_spaceCone (out : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    spaceSquash out (spaceCone out p) = ballCone out p := by
  obtain ⟨h0, h1⟩ := coneTime_mem_Ioo (out := out) hp
  have hlt : sqRadius (ballCone out p) < 1 := ballCone_mem_ball hp
  have e : spaceCone out p = spaceUnsquash out (ballCone out p) := by
    have hs : sqRadius (ballCone out p) = coneTime out p.2.2 ^ 2 := sqSum_ballCone out p
    rw [spaceUnsquash, hs]
    simp only [ballCone, flipSide_smul, smul_smul, spaceCone, coneRadius, planeScale]
    refine congrArg₂ (· • ·) ?_ rfl
    ring
  rw [e, spaceSquash_spaceUnsquash out hlt]

variable (M : CGP.UnitBall.Model)

/-- Space read in a model of the ball. -/
def spaceChart (out : Bool) (p : ℝ × ℝ × ℝ) : M.W.carrier := M.σ (spaceSquash out p)

theorem ι_spaceChart (out : Bool) (p : ℝ × ℝ × ℝ) :
    M.ι (spaceChart M out p) = spaceSquash out p :=
  M.ι_σ (sqRadius_spaceSquash_lt out p).le

theorem ballRho_spaceChart (out : Bool) (p : ℝ × ℝ × ℝ) :
    ballRho M (spaceChart M out p) = sqRadius p / (1 + sqRadius p) := by
  rw [ballRho, ι_spaceChart, sqRadius_spaceSquash]

theorem spaceChart_spaceCone (out : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab) :
    spaceChart M out (spaceCone out p) = ballChart M out p := by
  rw [spaceChart, spaceSquash_spaceCone out hp]
  rfl

theorem contMDiff_spaceChart (out : Bool) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (spaceChart M out) :=
  M.contMDiffOn_σ.comp_contMDiff (contDiff_spaceSquash out).contMDiff
    (sqRadius_spaceSquash_lt out)

theorem injective_spaceChart (out : Bool) : Function.Injective (spaceChart M out) := fun p q h => by
  rw [← spaceUnsquash_spaceSquash out p, ← ι_spaceChart M, h, ι_spaceChart,
    spaceUnsquash_spaceSquash]

theorem isLocalDiffeomorph_spaceChart (out : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (spaceChart M out) := by
  intro p
  have hf := contMDiff_spaceChart M out
  have hinj : Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (spaceChart M out) p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hu : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (spaceUnsquash out ∘ M.ι)
        (spaceChart M out p) :=
      ((contDiffAt_spaceUnsquash out (by
        rw [ι_spaceChart]; exact sqRadius_spaceSquash_lt out p)).contMDiffAt.comp _
        (contMDiff_ι M).contMDiffAt).mdifferentiableAt (by simp)
    have hid : (spaceUnsquash out ∘ M.ι) ∘ spaceChart M out = id := funext fun q => by
      simp [ι_spaceChart, spaceUnsquash_spaceSquash]
    have e := mfderiv_comp p hu (hf.mdifferentiable (by simp) p)
    rw [hid, mfderiv_id] at e
    refine (congrArg (fun L => L v) e).trans ?_
    show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (spaceUnsquash out ∘ M.ι) (spaceChart M out p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (spaceChart M out) p v) = 0
    rw [hv]
    exact map_zero _
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hf q)
    ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (spaceChart M out) p).toLinearMap)
    (by rw [finrank_space, finrank_euclideanSpace_fin])).1 hinj

/-- Space read in the ball is positive, at the side `out = false` for the ball read backwards. -/
theorem preserves_spaceChart (out : Bool) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (if out then M.W.orientation else M.W.reverse.orientation) (spaceChart M out) := by
  have hlt : sqRadius (spaceSquash out 0) < 1 := sqRadius_spaceSquash_lt out 0
  have hfd : HasFDerivAt (spaceSquash out)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (outward out • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) 0 := by
    set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (outward out • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have hflip : HasFDerivAt (flipSide out) L (0 : ℝ × ℝ × ℝ) := L.hasFDerivAt
    have hc : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => (√(1 + sqRadius p))⁻¹) 0 :=
      (((contDiff_const.add contDiff_sqRadius).contDiffAt.sqrt (by simp [sqRadius])).inv
        (by simp [sqRadius])).differentiableAt (n := ∞) (by simp)
    refine (hc.hasFDerivAt.smul hflip).congr_fderiv ?_
    ext <;> simp [flipSide, sqRadius]
  have hdet : ∀ s, s = (Module.Basis.ofEquivFun spaceCoord).det (fun i =>
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (spaceSquash out) 0
        ((Module.Basis.ofEquivFun spaceCoord) i)) → s = outward out := by
    rintro s rfl
    rw [mfderiv_eq_fderiv, hfd.fderiv]
    refine (CGP.UnitBall.det_spaceCoord_eq_det3 _).trans ?_
    rw [CGP.UnitBall.ofEquivFun_spaceCoord_apply.1, CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.1,
      CGP.UnitBall.ofEquivFun_spaceCoord_apply.2.2]
    show det3 (flipSide out (1, 0, 0)) (flipSide out (0, 1, 0)) (flipSide out (0, 0, 1)) = _
    simp [det3, flipSide]
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) M.σ (spaceSquash out 0) :=
    (M.contMDiffOn_σ.contMDiffAt
      (CGP.UnitBall.Model.isOpen_openBall.mem_nhds hlt)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (spaceSquash out) 0 :=
    hfd.differentiableAt.mdifferentiableAt
  have h0 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (if out then M.W.orientation else M.W.reverse.orientation) (spaceChart M out) 0 := by
    cases out
    · refine ((M.preservesAt_σ _ hlt).neg).comp
        (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 3) finrank_space finrank_space
          (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_)
        hσ hc
      exact lt_of_eq_of_lt (hdet _ rfl) (by norm_num [outward])
    · refine (M.preservesAt_σ _ hlt).comp
        (Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
          (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_)
        hσ hc
      exact lt_of_lt_of_eq (by norm_num [outward]) (hdet _ rfl).symm
  exact fun p => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun q _ => isLocalDiffeomorph_spaceChart M out q) (mem_univ _) (mem_univ p)

theorem sqRadius_spaceUnsquash_le_iff (out : Bool) {p : ℝ × ℝ × ℝ} (hp : sqRadius p < 1)
    {a : ℝ} (ha : 0 ≤ a) :
    sqRadius (spaceUnsquash out p) ≤ a ↔ sqRadius p ≤ a / (1 + a) := by
  rw [spaceUnsquash, sqRadius_smul, sqRadius_flipSide, inv_pow, Real.sq_sqrt (by linarith),
    inv_mul_eq_div, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The balls in space go onto balls. -/
theorem image_spaceBall (out : Bool) (r : ℝ) :
    spaceChart M out '' spaceBall r = {w | ballRho M w ≤ r ^ 2 / (1 + r ^ 2)} := by
  have hr := sq_nonneg r
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := sqRadius_nonneg p
    have hp' : sqRadius p ≤ r ^ 2 := hp
    show ballRho M _ ≤ _
    rw [ballRho_spaceChart, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro hw
    have h1 : sqRadius (M.ι w) < 1 := lt_of_le_of_lt hw ((div_lt_one (by linarith)).2 (by linarith))
    refine ⟨spaceUnsquash out (M.ι w), (sqRadius_spaceUnsquash_le_iff out h1 hr).2 hw, ?_⟩
    rw [spaceChart, spaceSquash_spaceUnsquash out h1, M.σ_ι]

theorem image_spaceBall_one (out : Bool) :
    spaceChart M out '' spaceBall 1 = (ballShell M)ᶜ := by
  rw [image_spaceBall]
  ext w
  simp [ballShell]
  norm_num

theorem spaceChart_mem_ballShell (out : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ cutShell) :
    spaceChart M out p ∈ ballShell M := by
  show 1 / 2 < ballRho M _
  rw [ballRho_spaceChart, div_lt_div_iff₀ two_pos (by linarith [hp.1])]
  linarith [hp.1]

theorem eCut_spaceChart (out : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ cutShell) :
    eCut M out (spaceChart M out p) = CGP.cylinderPoint twoSphere
      (if out then sqRadius p / (sqRadius p + 4) else 4 / (sqRadius p + 4))
      (Schoenflies.sphereRetraction 2 (Skein.ofCoords3 ((√(sqRadius p))⁻¹ • flipSide out p))) := by
  have hq : 0 < sqRadius p := by linarith [hp.1]
  set y : ℝ × ℝ × ℝ := (√(sqRadius p))⁻¹ • flipSide out p with hy
  have hy1 : ‖Skein.ofCoords3 y‖ = 1 := by
    rw [norm_ofCoords3, hy, sqRadius_smul, sqRadius_flipSide, inv_pow, Real.sq_sqrt hq.le,
      inv_mul_cancel₀ hq.ne', Real.sqrt_one]
  set x : twoSphere.carrier := Schoenflies.sphereRetraction 2 (Skein.ofCoords3 y) with hx
  have hxy : spacePoint x = y := by
    have h := Schoenflies.coe_sphereRetraction (norm_ne_zero_iff.1 (hy1.trans_ne one_ne_zero))
    rw [hy1, inv_one, one_smul, Skein.ofCoords3_apply] at h
    simp [spacePoint, hx, h, Skein.ofCoords3_apply]
  have hs : 0 < √(sqRadius p / (sqRadius p + 1)) := Real.sqrt_pos.2 (div_pos hq (by linarith))
  rw [eCut_of_eq out hs (x := x) (by
    rw [ι_spaceChart, hxy, hy, spaceSquash, smul_smul, Real.sqrt_div hq.le, add_comm 1 (sqRadius p),
      div_eq_mul_inv, mul_comm (√(sqRadius p)), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hq).ne', mul_one])]
  congr 1
  cases out
  · simp only [sideHeight, Bool.false_eq_true, if_false, cutHeight_sqrt_div hq.le hp.2.le]
    field_simp
    ring
  · simp [sideHeight, cutHeight_sqrt_div hq.le hp.2.le]

theorem sphereTurn_mem_cutShell {p : ℝ × ℝ × ℝ} (hp : p ∈ cutShell) :
    sphereTurn p ∈ cutShell ∧ sqRadius (sphereTurn p) = 16 / sqRadius p := by
  have hq : 0 < sqRadius p := by linarith [hp.1]
  have e : sqRadius (sphereTurn p) = 16 / sqRadius p := by
    rw [sphereTurn, sqRadius_smul, div_pow, show sqRadius (p.1, p.2.1, -p.2.2) = sqRadius p by
      simp [sqRadius]]
    field_simp
    ring
  refine ⟨?_, e⟩
  show sqRadius (sphereTurn p) ∈ Ioo (1 : ℝ) 16
  rw [e]
  exact ⟨by rw [lt_div_iff₀ hq]; linarith [hp.2], by rw [div_lt_iff₀ hq]; linarith [hp.1]⟩

/-- In the shell the coverings differ by the turn. -/
theorem eCut_spaceChart_turn {p : ℝ × ℝ × ℝ} (hp : p ∈ cutShell) :
    eCut M false (spaceChart M false p) = eCut M true (spaceChart M true (sphereTurn p)) := by
  obtain ⟨ht, e⟩ := sphereTurn_mem_cutShell hp
  have hq : 0 < sqRadius p := by linarith [hp.1]
  rw [eCut_spaceChart M false hp, eCut_spaceChart M true ht, e]
  have h1 : (√(16 / sqRadius p))⁻¹ • flipSide true (sphereTurn p) =
      (√(sqRadius p))⁻¹ • flipSide false p := by
    have h2 : flipSide true (sphereTurn p) = (4 / sqRadius p) • flipSide false p := by
      simp [sphereTurn, flipSide, outward]
    have h4 : (√(sqRadius p)) ^ 2 = sqRadius p := Real.sq_sqrt hq.le
    rw [h2, smul_smul, Real.sqrt_div (by norm_num), show √(16 : ℝ) = 4 by
      rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    refine congrArg (· • flipSide false p) ?_
    have := Real.sqrt_pos.2 hq
    field_simp
    linear_combination h4
  rw [h1]
  congr 1
  simp only [Bool.false_eq_true, if_false, if_true]
  field_simp
  ring

/-- Two points of the exteriors with one image lie in the shell and differ by the turn. -/
theorem exists_turn_of_eCut_eq {w z : M.W.carrier} (hw : w ∈ ballShell M) (hz : z ∈ ballShell M)
    (h : eCut M false w = eCut M true z) :
    ∃ p ∈ cutShell, w = spaceChart M false p ∧ z = spaceChart M true (sphereTurn p) := by
  have hs := sqrt_ballRho_mem hw
  have hs' := sqrt_ballRho_mem hz
  obtain ⟨h1, -⟩ := CGP.cylinderPoint_inj twoSphere (sideHeight_mem_Icc false hs)
    (sideHeight_mem_Icc true hs') h
  have h2 := (cutHeight_mem hs').1
  simp only [sideHeight, Bool.false_eq_true, if_false, if_true] at h1
  have h3 : cutHeight √(ballRho M w) < cutHeight √(16 / (16 + 1)) := by
    rw [cutHeight_sqrt_div (by norm_num) le_rfl]
    linarith
  have h4 : ballRho M w < 16 / 17 := by
    by_contra hc
    refine h3.not_ge (strictMonoOn_cutHeight.monotoneOn ⟨?_, ?_⟩
      ⟨by linarith [hs.1, sqrt_half_mem.1], hs.2⟩ (Real.sqrt_le_sqrt (by linarith [not_lt.1 hc])))
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · exact Real.sqrt_le_one.2 (by norm_num)
  have hmem : w ∈ spaceChart M false '' spaceBall 4 := by
    rw [image_spaceBall]
    show ballRho M w ≤ _
    norm_num
    linarith
  obtain ⟨p, -, rfl⟩ := hmem
  have hρ : 1 / 2 < ballRho M (spaceChart M false p) := hw
  have := sqRadius_nonneg p
  rw [ballRho_spaceChart] at hρ h4
  rw [div_lt_div_iff₀ two_pos (by linarith)] at hρ
  rw [div_lt_iff₀ (by linarith)] at h4
  have hp : p ∈ cutShell := ⟨by linarith, by linarith⟩
  refine ⟨p, hp, rfl, ?_⟩
  exact eCut_injOn true hz (spaceChart_mem_ballShell M true (sphereTurn_mem_cutShell hp).1)
    (h.symm.trans (eCut_spaceChart_turn M hp))

end DGGPR.Spanning

end
