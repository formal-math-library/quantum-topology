/-
The tubes of the model of doubles are oriented tubes.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# The tubes about the circles preserve orientation

In the coordinates of the solid torus a tube is, after stereographic projection, a map of space
whose derivative at the origin has determinant `ε²`.

## Main results

* `Canon.DoubleModel.isOrientedTube_circleTube`
* `Canon.DoubleModel.isFramedLinkTubes_circleTube`
-/

noncomputable section

open Set Complex Topology Module
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open UnknotTube (coord)

/-- A tube read in space, in the coordinates of the solid torus. -/
def spaceLift (c ε : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ofSphereThree (circleTube c ε (solidTorusCoord v))

/-- The derivative of the space form of a tube at the origin. -/
def spaceLiftDeriv (c ε : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[ε * v 1 + c * ε * v 2,
        -(c * ε / √(1 - c ^ 2)) * v 1 + √(1 - c ^ 2) * ε * v 2, √(1 - c ^ 2) * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp <;> ring }

variable {c ε : ℝ}

/-- The centre of a tube inside the disc has square less than one. -/
theorem sq_lt_one (hε : 0 < ε) (hc : |c| + ε ≤ 1) : c ^ 2 < 1 := by
  rw [← sq_abs]
  exact pow_lt_one₀ (abs_nonneg c) (by linarith) two_ne_zero

/-- The derivative of a tube at the origin has determinant `ε²`. -/
theorem det_spaceLiftDeriv (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    LinearMap.det (spaceLiftDeriv c ε).toLinearMap = ε ^ 2 := by
  have h : 0 < 1 - c ^ 2 := sub_pos.2 (sq_lt_one hε hc)
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 h
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [spaceLiftDeriv, LinearMap.toMatrix_apply]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

/-- The explicit linear map is the derivative of the space form of a tube at the origin. -/
theorem hasFDerivAt_spaceLift (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    HasFDerivAt (spaceLift c ε) (spaceLiftDeriv c ε) 0 := by
  have h : 0 < 1 - c ^ 2 := sub_pos.2 (sq_lt_one hε hc)
  have hs : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 h
  let r : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => ε / √(1 + (v 1 ^ 2 + v 2 ^ 2))
  let a : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => c + r v * v 1
  let b : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => r v * v 2
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => √(1 - (a v ^ 2 + b v ^ 2))
  have hd : ∀ v : EuclideanSpace ℝ (Fin 3), discPoint c ε (solidTorusCoord v).2 = ⟨a v, b v⟩ := by
    intro v
    have e : ‖(⟨v 1, v 2⟩ : ℂ)‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; ring
    apply Complex.ext <;>
      simp [discPoint, solidTorusCoord, OpenPartialHomeomorph.univUnitBall_apply, e, a, b, r] <;>
      ring
  have e : spaceLift c ε = fun v => !₂[a v / (1 - b v), s v * Real.cos (v 0) / (1 - b v),
      s v * Real.sin (v 0) / (1 - b v)] := by
    funext v
    have hu := uCoord_circleTube hε hc (solidTorusCoord v)
    have hω := fibreCoord_circleTube hε hc (solidTorusCoord v)
    rw [hd] at hu hω
    have hq : ∀ q : SphereThree, ofSphereThree q = !₂[(uCoord q).re / (1 - (uCoord q).im),
        (fibreCoord q).re / (1 - (uCoord q).im), (fibreCoord q).im / (1 - (uCoord q).im)] :=
      fun q => rfl
    rw [spaceLift, hq, hu, hω]
    have hn : normSq (⟨a v, b v⟩ : ℂ) = a v ^ 2 + b v ^ 2 := by rw [normSq_apply]; ring
    ext i
    fin_cases i <;>
      simp [solidTorusCoord, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, hn, s]
  have hcoord : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i) (coord i) 0 :=
    fun i => (coord i).hasFDerivAt
  have hr : HasFDerivAt r (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h1 := ((hasDerivAt_inv (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 3))
      ((((hcoord 1).pow 2).add ((hcoord 2).pow 2)).const_add 1 |>.sqrt (by simp))).const_mul ε
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => by
      simp [r, div_eq_mul_inv])
    ext v; simp
  have ha : HasFDerivAt a (ε • coord 1) 0 := by
    refine ((hr.mul (hcoord 1)).const_add c).congr_fderiv ?_
    ext v; simp [r]
  have hb : HasFDerivAt b (ε • coord 2) 0 := by
    refine (hr.mul (hcoord 2)).congr_fderiv ?_
    ext v; simp [r]
  have ha0 : a 0 = c := by simp [a]
  have hb0 : b 0 = 0 := by simp [b]
  have hs' : HasFDerivAt s (-(c * ε / √(1 - c ^ 2)) • coord 1) 0 := by
    refine ((((ha.pow 2).add (hb.pow 2)).const_sub 1).sqrt ?_).congr_fderiv ?_
    · simp [ha0, hb0, h.ne']
    · ext v
      simp [ha0, hb0]
      field_simp
  have hden : HasFDerivAt (fun v => (1 - b v)⁻¹) (ε • coord 2) 0 := by
    refine ((hasDerivAt_inv (by simp [hb0])).comp_hasFDerivAt
      (0 : EuclideanSpace ℝ (Fin 3)) (hb.const_sub 1)).congr_fderiv ?_
    ext v; simp [hb0]
  rw [e, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((ha.mul hden).congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => by
      simp [div_eq_mul_inv])
    ext v
    simp [ha0, hb0, spaceLiftDeriv]
    ring
  · refine ((((hs'.mul (hcoord 0).cos)).mul hden).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun v => by simp [div_eq_mul_inv])
    ext v
    simp [ha0, hb0, s, spaceLiftDeriv]
    ring
  · refine ((((hs'.mul (hcoord 0).sin)).mul hden).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun v => by simp [div_eq_mul_inv])
    ext v
    simp [ha0, hb0, s, spaceLiftDeriv]

/-- A tube about a circle is oriented. -/
theorem isOrientedTube_circleTube (hε : 0 < ε) (hc : |c| + ε ≤ 1) :
    IsOrientedTube (ManifoldOrientation.sphere 3) (coreCircle (circleTube c ε))
      (circleTube c ε) := by
  refine .of_preservesOrientationAt (isOpenEmbedding_circleTube hε hc)
    (isLocalDiffeomorph_circleTube hε hc) rfl fun v => ?_
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (circleTube c ε ∘ solidTorusCoord) := fun w =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord w).comp _ _
      (isLocalDiffeomorph_circleTube hε hc _)
  refine PreservesOrientationAt.of_isPreconnected (s := univ) (x := 0) isPreconnected_univ
    (fun y _ => (hl y).contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hl y) (by simp)) (mem_univ _) ?_ (mem_univ _)
  have e : circleTube c ε ∘ solidTorusCoord = toSphereThree ∘ spaceLift c ε := funext fun w =>
    (toSphereThree_ofSphereThree (circleTube_ne_northPole hε hc _)).symm
  have hd := hasFDerivAt_spaceLift hε hc
  rw [e]
  refine (preservesOrientationAt_toSphereThree _).comp ?_
    ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  have e' : differential (𝓡 3) (𝓡 3) (spaceLift c ε) 0 = spaceLiftDeriv c ε :=
    hd.hasMFDerivAt.mfderiv
  unfold PreservesOrientationAt
  rw [e']
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by
    rw [det_spaceLiftDeriv hε hc]; positivity)

/-- Tubes about circles far enough apart are a framed link. -/
theorem isFramedLinkTubes_circleTube {ι : Type*} [Finite ι] {c ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hc : ∀ i, |c i| + ε i ≤ 1) (h : Pairwise fun i j => ε i + ε j ≤ |c i - c j|) :
    IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun i => circleTube (c i) (ε i) :=
  ⟨fun i => isOrientedTube_circleTube (hε i) (hc i), fun i j hij => by
    show Disjoint (range (circleTube (c i) (ε i))) (range (circleTube (c j) (ε j)))
    rw [range_circleTube (hε i) (hc i), range_circleTube (hε j) (hc j)]
    exact disjoint_tubeRegion (h hij), inferInstance⟩

end Canon.DoubleModel

end
