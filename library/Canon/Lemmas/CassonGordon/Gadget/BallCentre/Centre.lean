/-
The ball centre with three arms.
-/
import Canon.Lemmas.CassonGordon.Gadget.BallCentre.Arm
import Canon.Lemmas.CassonGordon.Gadget.Centre
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The ball centre as a centre of a gadget

A leg of order `m n` with character `ζ ↦ ζᵐ` is glued to the ball centre by position and angle
`uᵐ`.  An arm is a local diffeomorphism as position, angle and their inverse data determine the
coordinates of the leg to first order; it carries the orientation of `ℂ²` to the reversed one of
the centre, as one sees at `(2, 0)`.

## Main definitions

* `CassonGordon.BallCentre.orientation`, `CassonGordon.BallCentre.centre`.

## Main results

* `CassonGordon.BallCentre.pos_armMap`, `angle_armMap`, `isLocalDiffeomorphAt_armMap`,
  `preservesAt_armMap`.
-/

open Set Function Filter Topology Manifold Complex
open Knot.CassonGordon.SquareSurface (pairEquiv)
open Knot.PretzelCover (disc discLongitude bandDirection bandAngle)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace CassonGordon

namespace BallCentre

variable {n : ℕ} [NeZero n]

/-- The conjugation of the first coordinate. -/
def reflect : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  pairEquiv.symm.trans ((conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)).trans pairEquiv)

/-- Its value. -/
theorem reflect_pairEquiv (z : ℂ × ℂ) : reflect (pairEquiv z) = pairEquiv (conj z.1, z.2) := by
  simp [reflect]

/-- The chart of the orientation. -/
def reflectedVal (z : BallCentre) : EuclideanSpace ℝ (Fin 4) := reflect z

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorph_reflectedVal :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ reflectedVal := fun z =>
  IsLocalDiffeomorphAt.comp (𝓡 4) _ (isLocalDiffeomorph_subtype_val ballPoints z)
    (reflect.toDiffeomorph.isLocalDiffeomorph _)

/-- The orientation opposite to that of `ℂ²`. -/
def orientation : Manifold.Orientation (𝓡 4) BallCentre :=
  (Manifold.Orientation.euclidean 4).comap reflectedVal
    (isLocalDiffeomorph_reflectedVal.contMDiff.of_le (by simp))
    fun z => ((isLocalDiffeomorph_reflectedVal z).mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The rotation of the second coordinate. -/
def rotSnd (g : rootsOfUnity n ℂ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (pairEquiv : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    (((ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.mul ℝ ℂ (twist g : ℂ))).comp
      (pairEquiv.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))

/-- The action is the rotation. -/
theorem val_smul (g : rootsOfUnity n ℂ) (z : BallCentre) :
    ((g • z : BallCentre) : EuclideanSpace ℝ (Fin 4)) = rotSnd g z :=
  coe_smul g z

/-- **The action is smooth.** -/
theorem contMDiff_smul (g : rootsOfUnity n ℂ) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : BallCentre → BallCentre) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
  rw [show Subtype.val ∘ (g • · : BallCentre → BallCentre) = rotSnd g ∘ Subtype.val from
    funext (val_smul g)]
  exact (rotSnd g).contDiff.contMDiff.comp contMDiff_subtype_val

/-- **The action keeps the orientation.** -/
theorem preserves_smul (g : rootsOfUnity n ℂ) :
    orientation.Preserves orientation (g • · : BallCentre → BallCentre) := fun z => by
  have hd : 0 < (fderiv ℝ (rotSnd g) (reflectedVal z)).det := by
    rw [(rotSnd g).fderiv, ContinuousLinearMap.det]
    show 0 < LinearMap.det ((pairEquiv.toLinearEquiv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      (LinearMap.id.prodMap (LinearMap.mul ℝ ℂ (twist g : ℂ))) ∘ₗ
        (pairEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ))
    rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h1 : Complex.normSq (twist g : ℂ) = 1 := Circle.normSq_coe _
    rw [Complex.normSq_apply] at h1
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
    linarith
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ (g • z)) ?_
    ((isLocalDiffeomorph_reflectedVal.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_smul g z).mdifferentiableAt (by simp))
  have hc : reflectedVal ∘ (g • · : BallCentre → BallCentre) = rotSnd g ∘ reflectedVal :=
    funext fun y => by
      show reflect (g • y : BallCentre) = rotSnd g (reflect y)
      rw [val_smul, ← Leg.pairEquiv_fst_snd (y : EuclideanSpace ℝ (Fin 4))]
      simp [rotSnd, reflect]
  rw [hc]
  exact (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hd).comp
    (Manifold.Orientation.preserves_comap _ _ _ _ z) (rotSnd g).differentiableAt.mdifferentiableAt
    ((isLocalDiffeomorph_reflectedVal.contMDiff _).mdifferentiableAt (by simp))

/-- **The action is free.** -/
theorem eq_one_of_smul {g : rootsOfUnity n ℂ} {z : BallCentre} (h : g • z = z) : g = 1 := by
  have h1 : twist g * (coords z).2 = (coords z).2 := by
    conv_rhs => rw [← h, coords_smul g z]
  exact Subtype.ext (Units.ext (congrArg (fun u : Circle => (u : ℂ)) (mul_eq_right.1 h1)))

/-! ### The arms -/

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (L : Leg (rootsOfUnity n ℂ)) (m : ℕ) (i : Fin 3)

/-- The point of an arm in `ℂ²`. -/
def armVal (σ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv ((ballArmPos σ i (‖(L.coord v).1‖, (L.coord v).2)).1,
    (Real.exp (ballArmPos σ i (‖(L.coord v).1‖, (L.coord v).2)).2 : ℂ) * Leg.unit v ^ m)

variable {v v' : EuclideanSpace ℝ (Fin 4)}

omit [NeZero n] in
/-- The length of the first entry is positive. -/
theorem norm_fst_coord_pos (hv : v ∈ Leg.region) : 0 < ‖(L.coord v).1‖ :=
  norm_pos_iff.2 (L.coord_fst_ne_zero hv)

/-- The unit vector of the first coordinate on the circle. -/
theorem coe_axisUnit_fst (hv : v ∈ Leg.region) :
    (axisUnit (Leg.fst v) : ℂ) = Leg.unit v :=
  coe_axisUnit (Leg.fst_ne_zero hv)

include hσ hσ1

omit [NeZero n] in
/-- The arm in `ℂ²`. -/
theorem coe_armMap (hv : v ∈ Leg.region) :
    (armMap σ L m i v : EuclideanSpace ℝ (Fin 4)) = armVal L m i σ v := by
  rw [armMap, dif_pos (ballArmPos_mem hσ hσ1 i (norm_fst_coord_pos L hv))]
  show point _ _ = _
  rw [point, armVal, Circle.coe_pow, coe_axisUnit_fst hv]

omit [NeZero n] in
/-- **The position in an arm.** -/
theorem pos_armMap (hv : v ∈ Leg.region) :
    ((armMap σ L m i v).pos : ℂ × ℝ) = ballArmPos σ i (‖(L.coord v).1‖, (L.coord v).2) := by
  rw [armMap, dif_pos (ballArmPos_mem hσ hσ1 i (norm_fst_coord_pos L hv))]
  exact ballPos_point _ _

omit [NeZero n] in
/-- **The angle in an arm.** -/
theorem angle_armMap (hv : v ∈ Leg.region) :
    ((armMap σ L m i v).angle : ℂ) = Leg.unit v ^ m := by
  rw [armMap, dif_pos (ballArmPos_mem hσ hσ1 i (norm_fst_coord_pos L hv)), angle,
    axisUnit_snd_point, Circle.coe_pow, coe_axisUnit_fst hv]

omit [NeZero n] in
/-- The point of an arm is smooth. -/
theorem contDiffAt_armVal (hv : v ∈ Leg.region) : ContDiffAt ℝ ∞ (armVal L m i σ) v := by
  have hc := L.contDiffAt_coord hv
  have hP : ContDiffAt ℝ ∞
      (fun y => ballArmPos σ i (‖(L.coord y).1‖, (L.coord y).2)) v :=
    ContDiffAt.comp (g := ballArmPos σ i) v
      (contDiffAt_ballArmPos hσ hσ1 i (q := (_, _)) (norm_fst_coord_pos L hv))
      (((contDiffAt_fst.comp v hc).norm ℝ (L.coord_fst_ne_zero hv)).prodMk
        (contDiffAt_snd.comp v hc))
  exact pairEquiv.contDiff.contDiffAt.comp v ((contDiffAt_fst.comp v hP).prodMk
    ((ofRealCLM.contDiff.contDiffAt.comp v (contDiffAt_snd.comp v hP).exp).mul
      ((Leg.contDiffAt_unit hv).pow m)))

omit [NeZero n] in
/-- Its differential is injective. -/
theorem injective_fderiv_armVal (hord : m * n = L.order) (hv : v ∈ Leg.region) :
    Injective (fderiv ℝ (armVal L m i σ) v) := by
  let l₀ : ℝ × ℂ := (‖(L.coord v).1‖, (L.coord v).2)
  have hl : 0 < l₀.1 := norm_fst_coord_pos L hv
  let back : EuclideanSpace ℝ (Fin 4) → (ℝ × ℂ) × ℂ := fun x =>
    (ballArmInv σ i (ballPos x), (Leg.snd x / (‖Leg.snd x‖ : ℂ)) ^ n)
  let polar : ℂ × ℂ → (ℝ × ℂ) × ℂ := fun p => ((‖p.1‖, p.2), p.1 / (‖p.1‖ : ℂ))
  have hne : Leg.snd (armVal L m i σ v) ≠ 0 := by
    rw [armVal, Leg.snd_pairEquiv]
    exact mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos _).ne')
      (pow_ne_zero _ (Leg.unit_ne_zero hv))
  have hpos : ∀ {y}, y ∈ Leg.region → ballPos (armVal L m i σ y) =
      ballArmPos σ i (‖(L.coord y).1‖, (L.coord y).2) := fun {y} hy => by
    rw [← coe_armMap hσ hσ1 L m i hy]
    exact pos_armMap hσ hσ1 L m i hy
  have hback : DifferentiableAt ℝ back (armVal L m i σ v) := by
    have hsn : ContDiffAt ℝ ∞ (fun x => ‖Leg.snd x‖) (armVal L m i σ v) :=
      Leg.contDiff_snd.contDiffAt.norm ℝ hne
    have hp : ContDiffAt ℝ ∞ ballPos (armVal L m i σ v) :=
      Leg.contDiff_fst.contDiffAt.prodMk (hsn.log (norm_ne_zero_iff.2 hne))
    refine (ContDiffAt.differentiableAt (n := ∞) (ContDiffAt.prodMk ?_ ?_) (by simp))
    · refine ContDiffAt.comp (g := ballArmInv σ i) _ ?_ hp
      rw [hpos hv]
      exact contDiffAt_ballArmInv hσ hσ1 i hl
    · exact (Leg.contDiff_snd.contDiffAt.mul ((ofRealCLM.contDiff.contDiffAt.comp _ hsn).inv
        (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)))).pow n
  have hcd := (L.contDiffAt_coord hv).differentiableAt (by simp)
  have hτ := L.coord_fst_ne_zero hv
  have hpolar : DifferentiableAt ℝ polar (L.coord v) := by
    have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => ‖p.1‖) (L.coord v) := contDiffAt_fst.norm ℝ hτ
    exact ((hn.prodMk contDiffAt_snd).prodMk (contDiffAt_fst.mul
      ((ofRealCLM.contDiff.contDiffAt.comp _ hn).inv
        (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hτ))))).differentiableAt (by simp)
  have hpinj : Injective (fderiv ℝ polar (L.coord v)) := by
    refine injective_fderiv_of_comp
      (g := fun q : (ℝ × ℂ) × ℂ => ((q.1.1 : ℂ) * q.2, q.1.2)) (q := id) ?_ hpolar ?_ ?_
    · exact (((ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst) : ContDiff ℝ ∞ _).differentiable (by simp) _
    · filter_upwards [continuous_fst.continuousAt.eventually_ne hτ] with p hp
      exact Prod.ext (mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp))) rfl
    · rw [fderiv_id]
      exact injective_id
  have hcinj : Injective (fderiv ℝ L.coord v) := by
    rw [← mfderiv_eq_fderiv]
    exact ((L.isLocalDiffeomorphAt_coord hv).mfderivToContinuousLinearEquiv
      (by simp)).bijective.injective
  have hdata : DifferentiableAt ℝ ballArmData (polar (L.coord v)).1 :=
    (contDiffAt_ballArmData (q := l₀) hl.le).differentiableAt (by simp)
  refine injective_fderiv_of_comp hback
    ((contDiffAt_armVal hσ hσ1 L m i hv).differentiableAt (by simp))
    (q := Prod.map ballArmData id ∘ (polar ∘ L.coord)) ?_ ?_
  · filter_upwards [Leg.isOpen_region.mem_nhds hv] with y hy
    refine Prod.ext ?_ ?_
    · show ballArmInv σ i (ballPos _) = ballArmData _
      rw [hpos hy, ballArmInv_ballArmPos hσ hσ1 i (q := (_, _)) (norm_fst_coord_pos L hy)]
    · show (Leg.snd (armVal L m i σ y) / _) ^ n = (L.coord y).1 / (‖(L.coord y).1‖ : ℂ)
      have hu : ‖Leg.unit y‖ = 1 := Leg.norm_unit hy
      rw [armVal, Leg.snd_pairEquiv, norm_mul, norm_pow, hu, one_pow, mul_one, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.exp_pos _).ne'), ← pow_mul, hord,
        L.norm_coord_fst hy, ofReal_inv, div_inv_eq_mul]
      show _ = Leg.unit y ^ L.order / ((‖Leg.fst y‖ - 1 : ℝ) : ℂ) * _
      rw [div_mul_cancel₀ _ (ofReal_ne_zero.2 (sub_ne_zero.2 (Leg.mem_region.1 hy).ne'))]
  · have hmap : HasFDerivAt (Prod.map ballArmData id : (ℝ × ℂ) × ℂ → (ℝ × ℂ) × ℂ)
        ((fderiv ℝ ballArmData (polar (L.coord v)).1).prodMap (ContinuousLinearMap.id ℝ ℂ))
        ((polar ∘ L.coord) v) :=
      hdata.hasFDerivAt.prodMap _ (hasFDerivAt_id _)
    have hcomp : DifferentiableAt ℝ (polar ∘ L.coord) v := hpolar.comp v hcd
    rw [fderiv_comp (g := Prod.map ballArmData id) (f := polar ∘ L.coord) v hmap.differentiableAt
        hcomp, hmap.fderiv, fderiv_comp v hpolar hcd,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_prodMap']
    exact ((injective_fderiv_ballArmData (q := l₀) hl).prodMap injective_id).comp
      (hpinj.comp hcinj)

omit [NeZero n] in
/-- The arm is continuous on the region. -/
theorem continuousAt_armMap (hv : v ∈ Leg.region) : ContinuousAt (armMap σ L m i) v := by
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine (contDiffAt_armVal hσ hσ1 L m i hv).continuousAt.congr ?_
  filter_upwards [Leg.isOpen_region.mem_nhds hv] with y hy
  exact (coe_armMap hσ hσ1 L m i hy).symm

omit [NeZero n] in
/-- **An arm is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_armMap (hord : m * n = L.order) (hv : v ∈ Leg.region) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (armMap σ L m i) v := by
  have hev : ∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ (armVal L m i σ) y := by
    filter_upwards [Leg.isOpen_region.mem_nhds hv] with y hy
    exact contDiffAt_armVal hσ hσ1 L m i hy
  have hinj := injective_fderiv_armVal hσ hσ1 L m i hord hv
  have h1 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (armVal L m i σ) v :=
    isLocalDiffeomorphAt_of_hasFDerivAt_bijective hev
      (hev.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ (armVal L m i σ) v).toLinearMap)).1 hinj⟩
  have h2 : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      ((Subtype.val : BallCentre → EuclideanSpace ℝ (Fin 4)) ∘ armMap σ L m i) v :=
    isLocalDiffeomorphAt_congr_of_eventuallyEq h1 (by
      filter_upwards [Leg.isOpen_region.mem_nhds hv] with y hy
      exact (coe_armMap hσ hσ1 L m i hy).symm)
  have hp := isLocalDiffeomorph_subtype_val (n := ∞) (I := 𝓡 4) ballPoints (armMap σ L m i v)
  exact isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp (𝓡 4) _ h2 hp.localInverse_isLocalDiffeomorphAt)
    ((continuousAt_armMap hσ hσ1 L m i hv).eventually hp.localInverse_eventuallyEq_left)

omit hσ hσ1 in
/-- The point of an arm with conjugate first entry, in pairs. -/
def reflectedPair (σ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (conj (Leg.fst (armVal L m i σ (pairEquiv p))), Leg.snd (armVal L m i σ (pairEquiv p)))

omit [NeZero n] in
/-- The determinant of the differential at `(2, 0)` is positive. -/
theorem det_pos_basePoint (hm : 0 < m) :
    0 < LinearMap.det (fderiv ℝ (reflectedPair L m i σ) (2, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) := by
  have hbase : pairEquiv ((2 : ℂ), (0 : ℂ)) ∈ Leg.region := by simp [Leg.mem_region]
  have hd : DifferentiableAt ℝ (reflectedPair L m i σ) (2, 0) := by
    have h := ((contDiffAt_armVal hσ hσ1 L m i hbase).comp ((2 : ℂ), (0 : ℂ))
      pairEquiv.contDiff.contDiffAt)
    exact ((conjCLE.contDiff.contDiffAt.comp _ (Leg.contDiff_fst.contDiffAt.comp _ h)).prodMk
      (Leg.contDiff_snd.contDiffAt.comp _ h)).differentiableAt (by simp)
  set D := fderiv ℝ (reflectedPair L m i σ) (2, 0)
  set a : ℂ := conj (bandDirection i : ℂ) with ha
  -- the value along a curve
  have hval : ∀ (r : ℝ) (u : Circle) (w : ℂ), 1 < r → reflectedPair L m i σ ((r : ℂ) * u, w) =
      (conj (ballArmPos σ i ((r - 1)⁻¹, w * (u : ℂ) ^ (-L.weight))).1,
        (Real.exp (ballArmPos σ i ((r - 1)⁻¹, w * (u : ℂ) ^ (-L.weight))).2 : ℂ) *
          (u : ℂ) ^ m) := fun r u w hr => by
    have hf : ‖Leg.fst (pairEquiv ((r : ℂ) * u, w))‖ = r := by
      rw [Leg.fst_pairEquiv, norm_mul, norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (zero_le_one.trans hr.le)]
    have hu : Leg.unit (pairEquiv ((r : ℂ) * u, w)) = u := by
      rw [Leg.unit, hf, Leg.fst_pairEquiv]
      exact mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (zero_lt_one.trans hr).ne')
    have hmem : pairEquiv ((r : ℂ) * u, w) ∈ Leg.region := by rw [Leg.mem_region, hf]; exact hr
    rw [reflectedPair, armVal, L.norm_coord_fst hmem, hf,
      show (L.coord (pairEquiv ((r : ℂ) * u, w))).2 = w * (u : ℂ) ^ (-L.weight) by
        rw [Leg.coord, hu, Leg.snd_pairEquiv], hu, Leg.fst_pairEquiv, Leg.snd_pairEquiv]
  have hS0 : √((2 : ℝ)⁻¹) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  -- the size along the second coordinate at `l = 1`
  let S : ℝ → ℝ := fun s => √(s ^ 2 + 2⁻¹ * ballCutoff (s ^ 2))
  have hSz : S 0 = √((2 : ℝ)⁻¹) := by simp [S, isBallCutoff_ballCutoff.apply_zero]
  have hSd : HasDerivAt S 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 :=
      ((hasDerivAt_id (0 : ℝ)).pow 2).congr_deriv (by simp)
    have h2 := ((isBallCutoff_ballCutoff.contDiff.differentiable (by simp)) _).hasDerivAt.comp
      (0 : ℝ) h1
    exact ((h1.add (h2.const_mul 2⁻¹)).sqrt
      (by simp [isBallCutoff_ballCutoff.apply_zero])).congr_deriv (by simp)
  have hsize : ∀ w : ℂ, ballArmSize (1, w) = √(‖w‖ ^ 2 + 2⁻¹ * ballCutoff (‖w‖ ^ 2)) := fun w => by
    norm_num [ballArmSize]
  have hz : HasDerivAt (fun s : ℝ => s / (2 * S s)) (1 / (2 * √((2 : ℝ)⁻¹))) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).div (hSd.const_mul 2) (by rw [hSz]; positivity)).congr_deriv ?_
    simp only [id_eq, mul_zero, sub_zero, one_mul, hSz]
    field_simp
  -- the four columns
  have hx : ∃ κ : ℝ, 0 < κ ∧ D (1, 0) = (-(κ : ℂ) * a, 0) := by
    refine ⟨1 / (4 * (2 * √((2 : ℝ)⁻¹))), by positivity, ?_⟩
    have hline : HasDerivAt (fun s : ℝ => ((2 : ℂ) + (s : ℂ), (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add (2 : ℂ) :
        HasDerivAt (fun s : ℝ => (2 : ℂ) + (s : ℂ)) 1 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := reflectedPair L m i σ)
      (by simpa using hd.hasFDerivAt) hline
    have hin : HasDerivAt (fun s : ℝ => (((√((2 + s)⁻¹) : ℝ) : ℂ) * a, (1 : ℂ)))
        (((-(1 / (4 * (2 * √((2 : ℝ)⁻¹)))) : ℝ) : ℂ) * a, (0 : ℂ)) 0 := by
      refine ((HasDerivAt.ofReal_comp ?_).mul_const a).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℂ))
      refine ((((hasDerivAt_id (0 : ℝ)).const_add 2).inv (by norm_num)).sqrt
        (by norm_num)).congr_deriv ?_
      norm_num
      field_simp
    have heq : (fun s : ℝ => (((√((2 + s)⁻¹) : ℝ) : ℂ) * a, (1 : ℂ))) =ᶠ[𝓝 0]
        reflectedPair L m i σ ∘ fun s : ℝ => ((2 : ℂ) + (s : ℂ), (0 : ℂ)) := by
      filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
      have h := hval (2 + s) 1 0 (by linarith)
      simp only [Circle.coe_one, mul_one, zero_mul, ofReal_add, ofReal_ofNat] at h
      rw [Function.comp_apply, h]
      have hl : (2 + s - 1)⁻¹ / (1 + (2 + s - 1)⁻¹) = (2 + s)⁻¹ := by
        have : (0 : ℝ) < 1 + s := by linarith
        have : (0 : ℝ) < 2 + s := by linarith
        rw [show 2 + s - 1 = 1 + s by ring, inv_eq_one_div, div_div,
          show (1 + s) * (1 + 1 / (1 + s)) = 2 + s by field_simp; ring, inv_eq_one_div]
      simp [ballArmPos, ballArmSize, hl, isBallCutoff_ballCutoff.apply_zero, disc, discLongitude,
        ha, bandDirection, Complex.conj_ofReal, Complex.real_smul]
    rw [hcomp.congr_of_eventuallyEq heq |>.unique hin]
    simp
  have hy : D (I, 0) = (0, ((m : ℝ) / 2 : ℝ) * I) := by
    have hcirc : HasDerivAt (fun s : ℝ => ((2 : ℂ) * exp ((s : ℂ) * I), (0 : ℂ)))
        (2 * I, (0 : ℂ)) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I).cexp.const_mul 2).congr_deriv
        (by simp)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := reflectedPair L m i σ)
      (by simpa using hd.hasFDerivAt) hcirc
    have hin : HasDerivAt (fun s : ℝ => (((√((2 : ℝ)⁻¹) : ℝ) : ℂ) * a, exp ((m : ℂ) * (s : ℂ) * I)))
        ((0 : ℂ), (m : ℂ) * I) 0 :=
      (hasDerivAt_const (0 : ℝ) _).prodMk
        (((((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (m : ℂ)).mul_const I).cexp.congr_deriv
          (by simp))
    have heq : (fun s : ℝ => (((√((2 : ℝ)⁻¹) : ℝ) : ℂ) * a, exp ((m : ℂ) * (s : ℂ) * I))) =ᶠ[𝓝 0]
        reflectedPair L m i σ ∘ fun s : ℝ => ((2 : ℂ) * exp ((s : ℂ) * I), (0 : ℂ)) := by
      refine Eventually.of_forall fun s => ?_
      have h := hval 2 (Circle.exp s) 0 one_lt_two
      rw [Circle.coe_exp, ofReal_ofNat] at h
      simp only [zero_mul] at h
      rw [Function.comp_apply, h]
      norm_num [ballArmPos, ballArmSize, isBallCutoff_ballCutoff.apply_zero, disc, discLongitude,
        ha, bandDirection, Complex.conj_ofReal, Complex.real_smul, ← exp_nat_mul, mul_assoc]
    have h := hcomp.congr_of_eventuallyEq heq |>.unique hin
    rw [show ((2 : ℂ) * I, (0 : ℂ)) = (2 : ℝ) • ((I, 0) : ℂ × ℂ) by
      ext <;> simp, map_smul] at h
    rw [show D (I, 0) = (2 : ℝ)⁻¹ • ((0 : ℂ), (m : ℂ) * I) by rw [← h, inv_smul_smul₀ two_ne_zero]]
    ext <;> simp
    ring
  have hcoord : ∀ w : ℂ, ballArmCoord (1, w) = ((1 / (2 * ballArmSize (1, w)) : ℝ) : ℂ) * w :=
    fun w => by norm_num [ballArmCoord]
  have hre : D (0, 1) = (-(I / 2) * a, 0) := by
    have hline : HasDerivAt (fun s : ℝ => ((2 : ℂ), (s : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 :=
      (hasDerivAt_const (0 : ℝ) (2 : ℂ)).prodMk
        (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := reflectedPair L m i σ)
      (by simpa using hd.hasFDerivAt) hline
    have hin : HasDerivAt (fun s : ℝ =>
        (((S s : ℝ) : ℂ) * exp (-((s / (2 * S s) : ℝ) : ℂ) * I) * a, (1 : ℂ)))
        (-(I / 2) * a, (0 : ℂ)) 0 := by
      refine (((hSd.ofReal_comp.mul ((hz.ofReal_comp.neg.mul_const I).cexp)).mul_const a
        ).congr_deriv ?_).prodMk (hasDerivAt_const (0 : ℝ) (1 : ℂ))
      rw [hSz]
      have hS0' : ((√((2 : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hS0
      simp
      field_simp
      simp
    have heq : (fun s : ℝ =>
        (((S s : ℝ) : ℂ) * exp (-((s / (2 * S s) : ℝ) : ℂ) * I) * a, (1 : ℂ))) =ᶠ[𝓝 0]
        reflectedPair L m i σ ∘ fun s : ℝ => ((2 : ℂ), (s : ℂ)) := by
      refine Eventually.of_forall fun s => ?_
      have h := hval 2 1 (s : ℂ) one_lt_two
      norm_num at h
      rw [Function.comp_apply, h, ballArmPos_eq, hcoord, hsize, norm_real, Real.norm_eq_abs, sq_abs]
      rw [show ((1 / (2 * √(s ^ 2 + 2⁻¹ * ballCutoff (s ^ 2))) : ℝ) : ℂ) * (s : ℂ) =
        ((s / (2 * S s) : ℝ) : ℂ) by push_cast; simp [S]; ring]
      refine Prod.ext ?_ (show (1 : ℂ) = _ by
        simp only [Prod.smul_snd, disc, ofReal_im, mul_zero, smul_zero]; simp)
      show ((S s : ℝ) : ℂ) * exp (-((s / (2 * S s) : ℝ) : ℂ) * I) * a = conj
        (((S s : ℝ) • disc σ i ((s / (2 * S s) : ℝ) : ℂ)).1)
      simp only [ha, bandDirection, Prod.smul_fst, Complex.real_smul, disc, discLongitude,
        ofReal_re, ofReal_im, mul_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, ofReal_one,
        one_mul, map_mul, Complex.conj_ofReal, Circle.coe_exp, ← exp_conj, Complex.conj_I,
        ofReal_add]
      rw [mul_assoc, ← exp_add, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
      ring_nf
    exact hcomp.congr_of_eventuallyEq heq |>.unique hin
  have him : D (0, I) = (0, ((σ / 2 : ℝ) : ℂ)) := by
    have hline : HasDerivAt (fun s : ℝ => ((2 : ℂ), (s : ℂ) * I)) ((0 : ℂ), I) 0 :=
      (hasDerivAt_const (0 : ℝ) (2 : ℂ)).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const I)
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := reflectedPair L m i σ)
      (by simpa using hd.hasFDerivAt) hline
    have hin : HasDerivAt (fun s : ℝ =>
        (((S s * √(1 - (σ * (s / (2 * S s))) ^ 2) : ℝ) : ℂ) * a,
          ((Real.exp (σ * s / 2) : ℝ) : ℂ))) ((0 : ℂ), ((σ / 2 : ℝ) : ℂ)) 0 := by
      refine (((hSd.mul ((((hz.const_mul σ).pow 2).const_sub 1).sqrt (by simp))).ofReal_comp
        ).mul_const a |>.congr_deriv ?_).prodMk ?_
      · simp
      · exact ((((hasDerivAt_id (0 : ℝ)).const_mul σ).div_const 2).exp.ofReal_comp).congr_deriv
          (by simp)
    have heq : (fun s : ℝ =>
        (((S s * √(1 - (σ * (s / (2 * S s))) ^ 2) : ℝ) : ℂ) * a,
          ((Real.exp (σ * s / 2) : ℝ) : ℂ))) =ᶠ[𝓝 0]
        reflectedPair L m i σ ∘ fun s : ℝ => ((2 : ℂ), (s : ℂ) * I) := by
      filter_upwards [hSd.continuousAt.eventually_ne (by rw [hSz]; exact hS0)] with s hs
      have h := hval 2 1 ((s : ℂ) * I) one_lt_two
      norm_num at h
      rw [Function.comp_apply, h, ballArmPos_eq, hcoord, hsize, norm_mul, norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
      rw [show ((1 / (2 * √(s ^ 2 + 2⁻¹ * ballCutoff (s ^ 2))) : ℝ) : ℂ) * ((s : ℂ) * I) =
        ((s / (2 * S s) : ℝ) : ℂ) * I by push_cast; simp [S]; ring]
      refine Prod.ext ?_ ?_
      · show ((S s * √(1 - (σ * (s / (2 * S s))) ^ 2) : ℝ) : ℂ) * a = conj
          (((S s : ℝ) • disc σ i (((s / (2 * S s) : ℝ) : ℂ) * I)).1)
        simp only [ha, bandDirection, Prod.smul_fst, Complex.real_smul, disc, discLongitude,
          re_ofReal_mul, im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
          map_mul, Complex.conj_ofReal, ofReal_mul]
        ring
      · show ((Real.exp (σ * s / 2) : ℝ) : ℂ) =
          exp ((((S s : ℝ) • disc σ i (((s / (2 * S s) : ℝ) : ℂ) * I)).2 : ℝ) : ℂ)
        rw [ofReal_exp]
        simp only [Prod.smul_snd, smul_eq_mul, disc, im_ofReal_mul, Complex.I_im, mul_one]
        congr 2
        field_simp
    exact hcomp.congr_of_eventuallyEq heq |>.unique hin
  obtain ⟨κ, hκ, hx⟩ := hx
  have ha1 : a.re ^ 2 + a.im ^ 2 = 1 := by
    have h := Circle.normSq_coe (bandDirection i)
    rw [Complex.normSq_apply] at h
    simp [ha]
    linarith
  have hdet : LinearMap.det (D : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      κ * (m : ℝ) * σ * (a.re ^ 2 + a.im ^ 2) / 8 := by
    rw [← LinearMap.det_toMatrix (Complex.basisOneI.prod Complex.basisOneI),
      ← Matrix.det_reindex_self finSumFinEquiv]
    have hM : Matrix.reindex finSumFinEquiv finSumFinEquiv
        (LinearMap.toMatrix (Complex.basisOneI.prod Complex.basisOneI)
          (Complex.basisOneI.prod Complex.basisOneI) (D : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) =
        !![-κ * a.re, 0, a.im / 2, 0; -κ * a.im, 0, -a.re / 2, 0;
          0, 0, 0, σ / 2; 0, (m : ℝ) / 2, 0, 0] := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [Matrix.reindex_apply, finSumFinEquiv, Fin.addCases, LinearMap.toMatrix_apply,
          Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hx, hy, hre, him] <;> ring
    rw [hM, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  rw [hdet, ha1]
  positivity

/-- **An arm carries the orientation of `ℂ²`** to that of the centre. -/
theorem preservesAt_armMap (hord : m * n = L.order) (hv : v ∈ Leg.region) :
    (Manifold.Orientation.euclidean 4).PreservesAt orientation (armMap σ L m i) v := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne L.order (by rw [← hord, h, zero_mul])
  have hbase : pairEquiv ((2 : ℂ), (0 : ℂ)) ∈ Leg.region := by simp [Leg.mem_region]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) Leg.isPreconnected_region
    (fun z hz => isLocalDiffeomorphAt_armMap hσ hσ1 L m i hord hz) hbase ?_ hv
  have hev : reflectedVal ∘ armMap σ L m i =ᶠ[𝓝 (pairEquiv ((2 : ℂ), (0 : ℂ)))]
      fun y => pairEquiv (reflectedPair L m i σ (pairEquiv.symm y)) := by
    filter_upwards [Leg.isOpen_region.mem_nhds hbase] with y hy
    show reflect _ = _
    rw [coe_armMap hσ hσ1 L m i hy, reflectedPair, pairEquiv.apply_symm_apply]
    conv_lhs => rw [← Leg.pairEquiv_fst_snd (armVal L m i σ y), reflect_pairEquiv]
  have hfd : HasFDerivAt (fun y => pairEquiv (reflectedPair L m i σ (pairEquiv.symm y)))
      ((pairEquiv : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((fderiv ℝ (reflectedPair L m i σ) (2, 0)).comp
          (pairEquiv.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ)))
      (pairEquiv ((2 : ℂ), (0 : ℂ))) := by
    have hd : DifferentiableAt ℝ (reflectedPair L m i σ) (2, 0) := by
      have h := ((contDiffAt_armVal hσ hσ1 L m i hbase).comp ((2 : ℂ), (0 : ℂ))
        pairEquiv.contDiff.contDiffAt)
      exact ((conjCLE.contDiff.contDiffAt.comp _ (Leg.contDiff_fst.contDiffAt.comp _ h)).prodMk
        (Leg.contDiff_snd.contDiffAt.comp _ h)).differentiableAt (by simp)
    have hF : HasFDerivAt (reflectedPair L m i σ) (fderiv ℝ (reflectedPair L m i σ) (2, 0))
        (pairEquiv.symm (pairEquiv ((2 : ℂ), (0 : ℂ)))) := by
      rw [pairEquiv.symm_apply_apply]
      exact hd.hasFDerivAt
    exact pairEquiv.hasFDerivAt.comp _ (hF.comp _ pairEquiv.symm.hasFDerivAt)
  refine Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_comap _ _ _ _ _)
    ((Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_).congr_of_eventuallyEq hev.symm)
    ((isLocalDiffeomorph_reflectedVal.contMDiff _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_armMap hσ hσ1 L m i hord hbase).mdifferentiableAt (by simp))
  rw [hfd.fderiv, ContinuousLinearMap.det]
  show 0 < LinearMap.det ((pairEquiv.toLinearEquiv : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
    (fderiv ℝ (reflectedPair L m i σ) (2, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
      (pairEquiv.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ))
  rw [LinearMap.det_conj]
  exact det_pos_basePoint hσ hσ1 L m i hm

/-! ### Equivariance -/

omit hσ hσ1 in
/-- The value of the twist. -/
theorem coe_twist (g : rootsOfUnity n ℂ) : (twist g : ℂ) = ((g : ℂˣ) : ℂ) := rfl

/-- **Equivariance along the character.** -/
theorem armMap_rot
    (hchar : ∀ h, ((L.char h : ℂˣ) : ℂ) = (ZMod.toCircle h.toAdd : ℂ) ^ m)
    (h : Multiplicative (ZMod L.order)) (hv : v ∈ Leg.region) :
    armMap σ L m i (L.rot h v) = L.char h • armMap σ L m i v := by
  have hv' := (L.rot_mem_region_iff h).2 hv
  refine coords.injective ?_
  rw [coords_smul]
  refine Prod.ext (Subtype.ext ?_) (Circle.ext ?_)
  · show ((armMap σ L m i (L.rot h v)).pos : ℂ × ℝ) = ((armMap σ L m i v).pos : ℂ × ℝ)
    rw [pos_armMap hσ hσ1 L m i hv', pos_armMap hσ hσ1 L m i hv, L.coord_rot]
  · show ((armMap σ L m i (L.rot h v)).angle : ℂ) =
      ((twist (L.char h) * (armMap σ L m i v).angle : Circle) : ℂ)
    rw [Circle.coe_mul, coe_twist, hchar, angle_armMap hσ hσ1 L m i hv',
      angle_armMap hσ hσ1 L m i hv, ← mul_pow, Leg.unit, Leg.unit, Leg.fst_rot, norm_mul,
      Circle.norm_coe, one_mul, mul_div_assoc]

end BallCentre

namespace BallCentre

variable {n : ℕ} [NeZero n] {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
  (L : Fin 3 → Leg (rootsOfUnity n ℂ)) (m : Fin 3 → ℕ) (hord : ∀ i, m i * n = (L i).order)
  (hchar : ∀ i h, (((L i).char h : ℂˣ) : ℂ) = (ZMod.toCircle h.toAdd : ℂ) ^ m i)

include hσ hσ1 hord hchar

/-- Translates of arms meet only where equivariance makes them. -/
theorem exists_rot_of_smul_armMap_eq {g : rootsOfUnity n ℂ} {i j : Fin 3}
    {v v' : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ Leg.region) (hv' : v' ∈ Leg.region)
    (e : g • armMap σ (L i) (m i) i v = armMap σ (L j) (m j) j v') :
    i = j ∧ ∃ h, (L i).char h = g ∧ (L i).rot h v = v' := by
  have ec := congrArg coords e
  rw [coords_smul] at ec
  have ep : ((armMap σ (L i) (m i) i v).pos : ℂ × ℝ) =
      (armMap σ (L j) (m j) j v').pos := congrArg (fun q => (q.1 : ℂ × ℝ)) ec
  have ea : ((twist g * (armMap σ (L i) (m i) i v).angle : Circle) : ℂ) =
      (armMap σ (L j) (m j) j v').angle := congrArg (fun q => (q.2 : ℂ)) ec
  rw [pos_armMap hσ hσ1 _ _ i hv, pos_armMap hσ hσ1 _ _ j hv',
    ballArmPos_injective_iff hσ hσ1 (norm_fst_coord_pos _ hv) (norm_fst_coord_pos _ hv')] at ep
  obtain ⟨rfl, eq⟩ := ep
  rw [Circle.coe_mul, coe_twist, angle_armMap hσ hσ1 _ _ i hv,
    angle_armMap hσ hσ1 _ _ i hv'] at ea
  have hN : Leg.unit v ^ (L i).order = Leg.unit v' ^ (L i).order := by
    rw [← hord i, pow_mul, pow_mul, ← ea, mul_pow, ← Units.val_pow_eq_pow_val,
      (_root_.mem_rootsOfUnity n _).1 g.2, Units.val_one, one_mul]
  have hr : ‖Leg.fst v‖ = ‖Leg.fst v'‖ := by
    have h1 := congrArg Prod.fst eq
    simp only [(L i).norm_coord_fst hv, (L i).norm_coord_fst hv', inv_inj] at h1
    linarith
  have hc : (L i).coord v = (L i).coord v' := Prod.ext (by
    show Leg.unit v ^ (L i).order / _ = Leg.unit v' ^ (L i).order / _
    rw [hN, hr]) (congrArg Prod.snd eq :)
  obtain ⟨h, hh⟩ := ((L i).coord_eq_iff hv hv').1 hc
  refine ⟨rfl, h, ?_, hh⟩
  refine Subtype.ext (Units.ext ?_)
  rw [hchar]
  have hu : Leg.unit v' = (ZMod.toCircle h.toAdd : ℂ) * Leg.unit v := by
    rw [← hh, Leg.unit, Leg.unit, Leg.fst_rot, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  rw [hu, mul_pow] at ea
  exact (mul_right_cancel₀ (pow_ne_zero _ (Leg.unit_ne_zero hv)) ea).symm

omit hord hchar in
/-- The points over positions with given invariant coordinates are those of the translates. -/
theorem iUnion_smul_armMap_image (i : Fin 3) (hm : 0 < m i) {c : ℝ} (hc : 1 < c) :
    ⋃ g : rootsOfUnity n ℂ, (fun v => g • armMap σ (L i) (m i) i v) ''
        (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ c}) =
      {z : BallCentre | (z.pos : ℂ × ℝ) ∈
        ballArmPos σ i '' (Ici (c - 1)⁻¹ ×ˢ Metric.closedBall 0 c)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨g, v, ⟨hv, h1, h2⟩, rfl⟩ := mem_iUnion.1 hz
    refine ⟨(‖((L i).coord v).1‖, ((L i).coord v).2), ⟨?_, ?_⟩, ?_⟩
    · show _ ≤ ‖((L i).coord v).1‖
      rw [(L i).norm_coord_fst hv]
      exact inv_anti₀ (sub_pos.2 hv) (by linarith)
    · rw [mem_closedBall_zero_iff, (L i).norm_coord_snd hv]
      exact h2
    · rw [show ((g • armMap σ (L i) (m i) i v).pos : ℂ × ℝ) = (armMap σ (L i) (m i) i v).pos from
        congrArg (fun q => (q.1 : ℂ × ℝ)) (coords_smul g _), pos_armMap hσ hσ1 _ _ i hv]
  · rintro ⟨q, ⟨hq1, hq2⟩, hq⟩
    have hl : 0 < q.1 := (inv_pos.2 (sub_pos.2 hc)).trans_le hq1
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z.angle : ℂ) hm
    have hu1 : ‖u‖ = 1 := by
      have h := congrArg norm hu
      rw [norm_pow, Circle.norm_coe] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) hm.ne').1 h
    set v := pairEquiv (((1 + q.1⁻¹ : ℝ) : ℂ) * u, q.2 * u ^ (L i).weight) with hvdef
    have hf : ‖Leg.fst v‖ = 1 + q.1⁻¹ := by
      rw [hvdef, Leg.fst_pairEquiv, norm_mul, norm_real, hu1, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hv : v ∈ Leg.region := by rw [Leg.mem_region, hf]; linarith [inv_pos.2 hl]
    have hunit : Leg.unit v = u := by
      rw [Leg.unit, hf, hvdef, Leg.fst_pairEquiv]
      exact mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (by positivity))
    refine mem_iUnion.2 ⟨1, v, ⟨hv, ?_, ?_⟩, ?_⟩
    · show ‖Leg.fst v‖ ≤ c
      rw [hf]
      have := (inv_le_comm₀ hl (sub_pos.2 hc)).2 hq1
      linarith
    · show ‖Leg.snd v‖ ≤ c
      rw [hvdef, Leg.snd_pairEquiv, norm_mul, norm_zpow, hu1, one_zpow, mul_one]
      exact mem_closedBall_zero_iff.1 hq2
    · show (1 : rootsOfUnity n ℂ) • _ = _
      rw [one_smul]
      refine coords.injective (Prod.ext (Subtype.ext ?_) (Circle.ext ?_))
      · show ((armMap σ (L i) (m i) i v).pos : ℂ × ℝ) = (z.pos : ℂ × ℝ)
        rw [pos_armMap hσ hσ1 _ _ i hv, ← hq]
        refine congrArg (ballArmPos σ i) (Prod.ext ?_ ?_)
        · show ‖((L i).coord v).1‖ = q.1
          rw [(L i).norm_coord_fst hv, hf, add_sub_cancel_left, inv_inv]
        · show Leg.snd v * Leg.unit v ^ (-(L i).weight) = q.2
          rw [hunit, hvdef, Leg.snd_pairEquiv, mul_assoc, ← zpow_add₀
            (norm_ne_zero_iff.1 (hu1.trans_ne one_ne_zero)), add_neg_cancel, zpow_zero, mul_one]
      · show ((armMap σ (L i) (m i) i v).angle : ℂ) = z.angle
        rw [angle_armMap hσ hσ1 _ _ i hv, hunit, hu]

omit hchar in
/-- The translates of a bounded part of an arm are closed. -/
theorem isClosed_armMap (i : Fin 3) (c : ℝ) :
    IsClosed (⋃ g : rootsOfUnity n ℂ, (fun v => g • armMap σ (L i) (m i) i v) ''
      (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ c})) := by
  rcases le_or_gt c 1 with hc | hc
  · rw [show Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ c} = ∅ from
      eq_empty_of_forall_notMem fun v ⟨h1, h2, _⟩ => not_le.2 (Leg.mem_region.1 h1) (h2.trans hc)]
    simp
  have hm : 0 < m i := Nat.pos_of_ne_zero fun h =>
    NeZero.ne (L i).order (by rw [← hord i, h, zero_mul])
  rw [iUnion_smul_armMap_image hσ hσ1 L m i hm hc]
  set r₀ : ℝ := (c - 1) / c with hr₀
  let S : ℝ × ℂ → ℝ := fun p => √(‖p.2‖ ^ 2 + (1 - p.1) * ballCutoff (‖p.2‖ ^ 2))
  let ext : ℝ × ℂ → ℂ × ℝ := fun p => S p • disc σ i ((p.1 / S p : ℝ) * p.2)
  set Kc : Set (ℝ × ℂ) := Icc 0 r₀ ×ˢ Metric.closedBall 0 c
  have hr1 : r₀ < 1 := (div_lt_one (zero_lt_one.trans hc)).2 (by linarith)
  have hS : ∀ p ∈ Kc, 0 < S p ∧ 1 - p.1 ≤ S p ^ 2 := fun p hp => by
    have hq : (1 - p.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
    have h := (strictMono_add_mul_ballCutoff hq).monotone (sq_nonneg ‖p.2‖)
    simp only [zero_add, isBallCutoff_ballCutoff.apply_zero, mul_one] at h
    have h0 : 0 < ‖p.2‖ ^ 2 + (1 - p.1) * ballCutoff (‖p.2‖ ^ 2) :=
      lt_of_lt_of_le (by linarith [hp.1.2]) h
    exact ⟨Real.sqrt_pos.2 h0, by rw [Real.sq_sqrt h0.le]; exact h⟩
  have hSc : Continuous S := by
    have := isBallCutoff_ballCutoff.contDiff.continuous
    fun_prop
  have hext : ContinuousOn ext Kc := by
    have hdc : Continuous (disc σ i) := by
      unfold disc discLongitude
      fun_prop
    exact hSc.continuousOn.smul (hdc.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.div hSc.continuousOn
        fun p hp => (hS p hp).1.ne')).mul continuous_snd.continuousOn))
  have hpos : ∀ p : ℝ × ℂ, p ∈ Kc → 0 < p.1 →
      ext p = ballArmPos σ i (p.1⁻¹ - 1, p.2) := fun p hp h0 => by
    have e1 : (p.1⁻¹ - 1) / (1 + (p.1⁻¹ - 1)) = 1 - p.1 := by
      rw [add_sub_cancel]
      field_simp
    have e2 : ballArmSize (p.1⁻¹ - 1, p.2) = S p := by simp only [ballArmSize, S, e1]
    rw [ballArmPos_eq, ballArmCoord, e2, add_sub_cancel, mul_inv, inv_inv, ← div_eq_mul_inv]
  have key : ∀ X ∈ ballDomain, X ∈ ext '' Kc ↔
      X ∈ ballArmPos σ i '' (Ici (c - 1)⁻¹ ×ˢ Metric.closedBall 0 c) := fun X hX => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp.1.1.eq_or_lt with h0 | h0
      · exfalso
        refine hX i ?_
        have hS1 : 1 ≤ S p :=
          (one_le_sq_iff₀ (hS p hp).1.le).1 (le_trans (by rw [← h0]; simp) (hS p hp).2)
        show S p • disc σ i ((p.1 / S p : ℝ) * p.2) ∈ centreRay i
        rw [← h0, zero_div, ofReal_zero, zero_mul]
        exact (smul_mem_centreRay_iff σ (hS p hp).1
          (Knot.PretzelCover.disc_mem_sphereTwo hσ hσ1 i (by simp))).2 ⟨rfl, hS1⟩
      · refine ⟨(p.1⁻¹ - 1, p.2), ⟨?_, hp.2⟩, (hpos p hp h0).symm⟩
        show (c - 1)⁻¹ ≤ p.1⁻¹ - 1
        have h2 : p.1 ≤ (c - 1) / c := hp.1.2
        have h3 : ((c - 1) / c)⁻¹ ≤ p.1⁻¹ := inv_anti₀ h0 h2
        have h4 : ((c - 1) / c)⁻¹ = (c - 1)⁻¹ + 1 := by
          have : c - 1 ≠ 0 := (sub_pos.2 hc).ne'
          field_simp
          ring
        linarith
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hc1 : 0 < c - 1 := sub_pos.2 hc
      have hl : 0 < q.1 := (inv_pos.2 hc1).trans_le hq1
      have hp : ((1 + q.1)⁻¹, q.2) ∈ Kc := by
        refine ⟨⟨by positivity, ?_⟩, hq2⟩
        show (1 + q.1)⁻¹ ≤ (c - 1) / c
        rw [show (c - 1) / c = (1 + (c - 1)⁻¹)⁻¹ by field_simp; ring]
        exact inv_anti₀ (by positivity) (by linarith [show (c - 1)⁻¹ ≤ q.1 from hq1])
      refine ⟨_, hp, (hpos _ hp (inv_pos.2 (by linarith))).trans ?_⟩
      simp
  rw [show {z : BallCentre | (z.pos : ℂ × ℝ) ∈
      ballArmPos σ i '' (Ici (c - 1)⁻¹ ×ˢ Metric.closedBall 0 c)} =
      (fun z : BallCentre => ((coords z).1 : ℂ × ℝ)) ⁻¹' (ext '' Kc) from
    Set.ext fun z => (key _ z.pos.2).symm]
  exact (((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn hext).isClosed
    ).preimage (continuous_subtype_val.comp (continuous_fst.comp coords.continuous))

/-- **The ball centre with three arms.** -/
def centre : Centre L BallCentre where
  arm i := armMap σ (L i) (m i) i
  isLocalDiffeomorphAt_arm i _ hv := isLocalDiffeomorphAt_armMap hσ hσ1 _ _ i (hord i) hv
  arm_rot i h _ hv := armMap_rot hσ hσ1 _ _ i (hchar i) h hv
  exists_rot_of_smul_arm_eq _ _ _ _ hv _ hv' e :=
    exists_rot_of_smul_armMap_eq hσ hσ1 L m hord hchar hv hv' e
  isClosed_arm := isClosed_armMap hσ hσ1 L m hord
  free _ _ h := eq_one_of_smul h
  contMDiff_smul := contMDiff_smul
  orientation := orientation
  preserves_smul := preserves_smul
  preservesAt_arm i _ hv := preservesAt_armMap hσ hσ1 _ _ i (hord i) hv

end BallCentre

end CassonGordon

end
