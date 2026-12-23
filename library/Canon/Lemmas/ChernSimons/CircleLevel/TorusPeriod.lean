/-
The period of the twisted circle bundle on the four-torus.
-/
import Canon.Lemmas.Analysis.RadialCone
import Canon.Lemmas.ChernSimons.CircleLevel.SimplexDivergence
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.FormUnique.TorusExtension
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Topology.ClassifyingMap

/-!
# The period of the twisted bundle

The loop `t ↦ exp (2π t)` twists a circle bundle over the four-torus. The Chern–Weil form of the
level of the circle is twice the volume form on it, so its period is not zero, and no multiple of
the form of the square of the winding cocycle by a number other than one is a form of that level.

## Main definitions

* `CircleLevel.TorusBundle.circleLoop`: the loop of the circle, whose bundle is the twisted one.

## Main results

* `CircleLevel.TorusBundle.chainIntegral_cubeChain`: the period of twice the volume form.
* `CircleLevel.not_isFormOfLevel_windingSquare_smul`: no other multiple is a form of the level.
-/

open Set Manifold MulOpposite Bundle AlgebraicTopology MeasureTheory
open scoped ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace CircleLevel.TorusBundle

/-- The model of the total space of the twisted circle bundle. -/
abbrev model :=
  ChernSimons.FormUnique.Loop.model (𝓡 1)

open ChernSimons.FormUnique (Loop)
open ChernSimons.FormUnique.Loop (Cover)

/-- The loop of the circle. -/
def circleLoop : Loop (𝓡 1) Circle where
  toFun t := Circle.exp (2 * π * t)
  contMDiff := contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  map_add s t := by rw [mul_add, Circle.exp_add]
  map_one := by rw [mul_one, Circle.exp_two_pi]

/-- The affine path in the covering space through `(x, exp r)`. -/
def path (x : Space) (r : ℝ) (X : (Fin 4 → ℝ) →L[ℝ] Space) (R : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (y : Fin 4 → ℝ) : Cover Circle :=
  (x + X y, Circle.exp (r + R y))

/-- An affine path is smooth. -/
theorem contMDiff_path (x : Space) (r : ℝ) (X : (Fin 4 → ℝ) →L[ℝ] Space)
    (R : (Fin 4 → ℝ) →L[ℝ] ℝ) : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) model ∞ (path x r X R) :=
  (contDiff_const.add X.contDiff).contMDiff.prodMk
    (contMDiff_circleExp.comp (contDiff_const.add R.contDiff).contMDiff)

/-- The differential of an affine path. -/
theorem mfderiv_path (x : Space) (r : ℝ) (X : (Fin 4 → ℝ) →L[ℝ] Space)
    (R : (Fin 4 → ℝ) →L[ℝ] ℝ) (y e : Fin 4 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (path x r X R) y e =
      (X e, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (r + R y) (R e)) := by
  have h1 : HasFDerivAt (fun y => x + X y) X y := X.hasFDerivAt.const_add x
  have h2 : HasFDerivAt (fun y => r + R y) R y := R.hasFDerivAt.const_add r
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (r + R y) :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  show mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (fun y => (x + X y, Circle.exp (r + R y))) y e = _
  refine (DFunLike.congr_fun (mfderiv_prodMk (g := fun y => Circle.exp (r + R y))
    h1.differentiableAt.mdifferentiableAt (he.comp y h2.differentiableAt.mdifferentiableAt))
    e).trans (Prod.ext ?_ ?_)
  · show mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 4) (fun y => x + X y) y e = X e
    rw [mfderiv_eq_fderiv, h1.fderiv]
    rfl
  · refine (mfderiv_comp_apply (g := Circle.exp) y he h2.differentiableAt.mdifferentiableAt e).trans
      ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (r + R y))
      (congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv.trans h2.fderiv)) e)

/-- The connection along the image of an affine path. -/
def pathForm (x : Space) (X : (Fin 4 → ℝ) →L[ℝ] Space) (R : (Fin 4 → ℝ) →L[ℝ] ℝ) : OneForm 4 :=
  fun y => R - (2 * π) • ((x + X y) 0 • (EuclideanSpace.proj (1 : Fin 4)).comp X +
    (x + X y) 2 • (EuclideanSpace.proj (3 : Fin 4)).comp X)

/-- The connection along the image of an affine path. -/
theorem connForm_path (x : Space) (r : ℝ) (X : (Fin 4 → ℝ) →L[ℝ] Space)
    (R : (Fin 4 → ℝ) →L[ℝ] ℝ) :
    connForm (P := circleLoop.bundle) circleLoop.connection (circleLoop.toTotal ∘ path x r X R)
      = pathForm x X R := by
  funext y
  refine ContinuousLinearMap.ext fun e => ?_
  show levelCoord (circleLoop.connection (circleLoop.toTotal (path x r X R y))
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (circleLoop.toTotal ∘ path x r X R) y e)) = pathForm x X R y e
  have hp : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) model (path x r X R) y :=
    (contMDiff_path x r X R).mdifferentiableAt (by simp)
  set L : (Fin 4 → ℝ) →L[ℝ] ℝ := pathForm x X R y
  have hfun : circleLoop.frame (path x r X R y) ∘ path x r X R =
    Circle.exp ∘ fun y' => L (y' - y) := by
    funext y'
    show (Circle.exp (r + R y))⁻¹ *
        Circle.exp (2 * π * -twistAngle (x + X y) (x + X y' - (x + X y))) *
          Circle.exp (r + R y') =
      Circle.exp (L (y' - y))
    rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]
    congr 1
    simp only [L, pathForm, twistAngle, sub_apply, add_apply, smul_apply, smul_eq_mul, map_sub,
      ContinuousLinearMap.comp_apply, add_sub_add_left_eq_sub, PiLp.sub_apply,
      EuclideanSpace.proj, PiLp.proj_apply]
    ring
  have hL : HasFDerivAt (fun y' => L (y' - y)) L y :=
    L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)
  have hc : mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 1) (circleLoop.frame (path x r X R y) ∘ path x r X R) y e =
      L e • expVector := by
    rw [hfun]
    refine (mfderiv_comp_apply_of_eq (g := Circle.exp) (y := (0 : ℝ)) y
      ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
      hL.differentiableAt.mdifferentiableAt (by simp) e).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0)
      (congrFun (congrArg DFunLike.coe (mfderiv_eq_fderiv.trans hL.fderiv)) e)).trans ?_
    refine Eq.trans ?_ ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0).map_smul (L e) (1 : ℝ))
    exact congrArg _ (mul_one (L e)).symm
  refine (congrArg (fun w => levelCoord
    (circleLoop.connection (circleLoop.toTotal (path x r X R y)) w))
    (mfderiv_comp_apply (g := circleLoop.toTotal) y
      (circleLoop.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp)) hp e)).trans ?_
  rw [Loop.connection_toTotal]
  refine (congrArg levelCoord ((mfderiv_comp_apply (g := circleLoop.frame (path x r X R y)) y
    ((circleLoop.contMDiff_frame_right _).mdifferentiableAt (by simp))
      hp e).symm.trans hc)).trans ?_
  rw [map_smul, levelCoord_expVector, smul_eq_mul, mul_one]

/-- The derivative of the connection along the image of an affine path. -/
theorem fderiv_pathForm (x : Space) (X : (Fin 4 → ℝ) →L[ℝ] Space) (R : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (y u w : Fin 4 → ℝ) :
    fderiv ℝ (pathForm x X R) y u w = -(2 * π) * (X u 0 * X w 1 + X u 2 * X w 3) := by
  have h : ∀ i : Fin 4, HasFDerivAt (fun y => (x + X y) i)
      ((EuclideanSpace.proj i).comp X : (Fin 4 → ℝ) →L[ℝ] ℝ) y := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp y (X.hasFDerivAt.const_add x)
  have hd := ((((h 0).smul_const ((EuclideanSpace.proj (1 : Fin 4)).comp X)).add
    ((h 2).smul_const ((EuclideanSpace.proj (3 : Fin 4)).comp X))).const_smul (2 * π)).const_sub R
  rw [HasFDerivAt.fderiv (f := pathForm x X R) hd]
  simp [EuclideanSpace.proj]
  ring

/-- Twice the volume form of the torus. -/
def squareForm (q : FlatTorus 4) : TangentSpace (𝓡 4) q [⋀^Fin 4]→L[ℝ] ℝ :=
  (2 : ℝ) • RadialCone.detForm.compContinuousLinearMap
    (EuclideanSpace.equiv (Fin 4) ℝ).toContinuousLinearMap

/-- The values of twice the volume form. -/
theorem squareForm_apply (q : FlatTorus 4) (v : Fin 4 → Space) :
    squareForm q v = 2 * (Matrix.of fun i j => v j i).det := by
  show (2 : ℝ) * RadialCone.detForm (fun i => EuclideanSpace.equiv (Fin 4) ℝ (v i)) = _
  rw [RadialCone.detForm_apply, Module.Basis.det_apply]
  rfl

/-- The Chern–Weil form of the level along the image of an affine path. -/
theorem chernWeilForm_path (x : Space) (r : ℝ) (X : (Fin 4 → ℝ) →L[ℝ] Space)
    (R : (Fin 4 → ℝ) →L[ℝ] ℝ) :
    LieGroup.invariantForms.chernWeilForm (𝓡 1) model levelForm circleLoop.connection
        ((circleLoop.toTotal ∘ path x r X R) 0)
        (fun i => mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (circleLoop.toTotal ∘ path x r X R) 0
          (Pi.single i 1)) =
      2 * (Matrix.of fun i j => X (Pi.single j 1) i).det := by
  rw [chernWeilForm_lift (P := circleLoop.bundle) (hP := circleLoop.isSmooth)
    circleLoop.isConnection
    (circleLoop.isLocalDiffeomorph_toTotal.contMDiff.comp (contMDiff_path x r X R)) 0,
      connForm_path]
  simp only [curl, fderiv_pathForm]
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove, Matrix.det_unique]
  field_simp
  ring

/-- Four tangent vectors are the velocities of the image of an affine path. -/
theorem exists_path (x : Space) (r : ℝ) (w : Fin 4 → Space × EuclideanSpace ℝ (Fin 1)) :
    ∃ (X : (Fin 4 → ℝ) →L[ℝ] Space) (R : (Fin 4 → ℝ) →L[ℝ] ℝ), ∀ i,
      X (Pi.single i 1) = (w i).1 ∧
        mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (path x r X R) 0 (Pi.single i 1) = w i := by
  let d : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp r (1 : ℝ)
  have hd : d 0 ≠ 0 := fun h => mfderiv_circleExp_ne_zero r
    (ContinuousLinearMap.ext_ring (PiLp.ext fun l => by rw [Subsingleton.elim l 0]; exact h))
  let X : (Fin 4 → ℝ) →L[ℝ] Space :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight (w i).1
  let R : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ).smulRight ((w i).2 0 / d 0)
  have hX : ∀ i, X (Pi.single i 1) = (w i).1 := fun i => by
    simp [X, Pi.single_apply, Finset.sum_ite_eq']
  have hR : ∀ i, R (Pi.single i 1) = (w i).2 0 / d 0 := fun i => by
    simp [R, Pi.single_apply, Finset.sum_ite_eq']
  refine ⟨X, R, fun i => ⟨hX i, (mfderiv_path x r X R 0 _).trans (Prod.ext (hX i) ?_)⟩⟩
  have key : ∀ (s t : ℝ), s = r → t = (w i).2 0 / d 0 →
      @id (EuclideanSpace ℝ (Fin 1)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s t) = (w i).2 := by
    intro s t hs ht
    rw [hs, ht]
    have h := (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp r).map_smul ((w i).2 0 / d 0) (1 : ℝ)
    erw [smul_eq_mul, mul_one] at h
    refine PiLp.ext fun l => ?_
    rw [Subsingleton.elim l 0]
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h).trans ?_
    show (w i).2 0 / d 0 * d 0 = (w i).2 0
    field_simp
  exact key _ _ (by simp) (hR i)

/-- The Chern–Weil form of the level is twice the volume form of the torus. -/
theorem pullback_squareForm :
    Manifold.pullback model (𝓡 4) circleLoop.bundle.proj squareForm =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) model levelForm circleLoop.connection := by
  funext p
  obtain ⟨⟨x, a⟩, rfl⟩ := circleLoop.toTotal_surjective p
  obtain ⟨r, rfl⟩ : ∃ r, Circle.exp r = a := ⟨Complex.arg a, Circle.exp_arg a⟩
  refine ContinuousAlternatingMap.ext fun u => ?_
  choose w hw using fun i => circleLoop.exists_mfderiv_toTotal_eq (x, Circle.exp r) (u i)
  obtain ⟨X, R, hXR⟩ := exists_path x r w
  have hz : path x r X R 0 = (x, Circle.exp r) := by simp [path]
  have hv : ∀ i, mfderiv 𝓘(ℝ, Fin 4 → ℝ) model (circleLoop.toTotal ∘ path x r X R) 0
    (Pi.single i 1) = u i :=
    fun i => ((mfderiv_comp_apply_of_eq (g := circleLoop.toTotal) 0
      (circleLoop.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_path x r X R).mdifferentiableAt (by simp)) hz _).trans
        (congrArg (mfderiv model model circleLoop.toTotal (x, Circle.exp r)) (hXR i).2)).trans
          (hw i)
  have hcongr : ∀ (p p' : circleLoop.Total) (t : Fin 4 → Space × EuclideanSpace ℝ (Fin 1)), p = p' →
      LieGroup.invariantForms.chernWeilForm (𝓡 1) model levelForm circleLoop.connection p t =
        LieGroup.invariantForms.chernWeilForm (𝓡 1) model levelForm circleLoop.connection p' t := by
    rintro p _ t rfl
    rfl
  have hproj : ∀ i, mfderiv model (𝓡 4) circleLoop.toTorus (circleLoop.toTotal (x, Circle.exp r))
    (u i) =
      X (Pi.single i 1) := fun i => by
    rw [← hw i, (hXR i).1]
    refine (mfderiv_comp_apply (g := circleLoop.toTorus) _
      (circleLoop.isSmooth.contMDiff_proj.mdifferentiableAt (by simp))
      (circleLoop.isLocalDiffeomorph_toTotal.contMDiff.mdifferentiableAt (by simp))
      (w i)).symm.trans
        ?_
    refine (mfderiv_comp_apply (g := FlatTorus.proj) (f := fun y : Cover Circle => y.1) _
      ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero)
      mdifferentiableAt_fst (w i)).trans ?_
    rw [FlatTorus.mfderiv_proj, mfderiv_fst]
    rfl
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  refine (congrArg (squareForm _) (funext hproj)).trans ((squareForm_apply _ _).trans ?_)
  refine (chernWeilForm_path x r X R).symm.trans ?_
  rw [funext hv]
  exact hcongr _ _ u (congrArg circleLoop.toTotal hz)

/-- The simplex of a permutation in the cube. -/
def cubeSimplex (σ : Equiv.Perm (Fin 4)) : SmoothSimplex (𝓡 4) (FlatTorus 4) 4 :=
  ⟨fun b => FlatTorus.proj (∑ i, b.1 i • FlatTorus.cubeVertex σ i), univ,
    fun b => FlatTorus.proj (∑ i, b i • FlatTorus.cubeVertex σ i), isOpen_univ, subset_univ _,
    ((FlatTorus.contMDiff_proj ∞).comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const).contMDiff).contMDiffOn,
    fun _ => rfl⟩

/-- The unit cube as a smooth chain. -/
def cubeChain : SmoothSimplex (𝓡 4) (FlatTorus 4) 4 →₀ ℤ :=
  ∑ σ : Equiv.Perm (Fin 4), Finsupp.single (cubeSimplex σ) ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- The smooth cube is the cube. -/
theorem toSingularChain_cubeChain : toSingularChain 4 cubeChain = FlatTorus.cubeCycle 4 := by
  rw [cubeChain, map_sum, FlatTorus.cubeCycle]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, toSingularChain_single]
  rfl

/-- The determinant of the edges of the simplex of a permutation is its sign. -/
theorem det_cubeVertex (σ : Equiv.Perm (Fin 4)) :
    (Matrix.of fun i j : Fin 4 =>
      (FlatTorus.cubeVertex σ j.succ - FlatTorus.cubeVertex σ 0) i).det =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j => if (i : ℕ) < (j.succ : Fin 5) then 1 else 0
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U) fun i j hij => if_neg (by
      simp only [id] at hij; simp only [Fin.val_succ]; omega)]
    simp [U]
  have h : (Matrix.of fun i j : Fin 4 =>
      (FlatTorus.cubeVertex σ j.succ - FlatTorus.cubeVertex σ 0) i) = U.submatrix σ.symm id := by
    ext i j
    simp [FlatTorus.cubeVertex_apply, U]
  rw [h, Matrix.det_permute, hU, mul_one, Equiv.Perm.sign_symm]

/-- The integral of twice the volume form over the simplex of a permutation. -/
theorem integral_cubeSimplex (σ : Equiv.Perm (Fin 4)) :
    (cubeSimplex σ).integral (𝓡 4) squareForm =
      volume.real (affineSimplex 4) * (2 * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) := by
  rw [← smul_eq_mul, ← setIntegral_const]
  refine setIntegral_congr_fun (AffineSimplex.isClosed 4).measurableSet fun y hy => ?_
  let L : (Fin 4 → ℝ) →L[ℝ] Space :=
    ∑ i, ((ContinuousLinearMap.proj i).comp
      (baryLin (m := 4)).toContinuousLinearMap).smulRight (FlatTorus.cubeVertex σ i)
  let f : (Fin 4 → ℝ) → FlatTorus 4 := fun y =>
    FlatTorus.proj ((∑ i, bary 0 i • FlatTorus.cubeVertex σ i) + L y)
  have hf : ∀ y, f y = FlatTorus.proj (∑ i, bary y i • FlatTorus.cubeVertex σ i) := fun y => by
    refine congrArg FlatTorus.proj ?_
    rw [bary_eq y]
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rfl
  refine ((cubeSimplex σ).integrand_eq squareForm isOpen_univ (subset_univ _) (f := f)
    (((FlatTorus.contMDiff_proj ∞).comp
      (contDiff_const.add L.contDiff).contMDiff).contMDiffOn) (fun x hx => ?_) hy).trans ?_
  · rw [hf, SmoothSimplex.affine, dif_pos hx]
    rfl
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  have hd : ∀ j, mfderiv 𝓘(ℝ, Fin 4 → ℝ) (𝓡 4) f y (Pi.single j 1) =
      FlatTorus.cubeVertex σ j.succ - FlatTorus.cubeVertex σ 0 := fun j => by
    have hL : HasFDerivAt (fun y => (∑ i, bary 0 i • FlatTorus.cubeVertex σ i) + L y) L y :=
      L.hasFDerivAt.const_add _
    refine (mfderiv_comp_apply (g := FlatTorus.proj) y
      ((FlatTorus.contMDiff_proj 1).mdifferentiableAt one_ne_zero)
      hL.differentiableAt.mdifferentiableAt _).trans ?_
    rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, hL.fderiv]
    show L (Pi.single j 1) = _
    simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [Fin.sum_univ_succ]
    simp [baryLin, Pi.single_apply, Finset.sum_ite_eq']
    abel
  refine (congrArg (squareForm _) (funext hd)).trans ((squareForm_apply _ _).trans ?_)
  rw [det_cubeVertex]

/-- **The period of the twisted bundle.** -/
theorem chainIntegral_cubeChain :
    chainIntegral (𝓡 4) squareForm cubeChain = 48 * volume.real (affineSimplex 4) := by
  rw [cubeChain, map_sum]
  simp only [chainIntegral_single, integral_cubeSimplex]
  rw [Finset.sum_congr rfl fun σ _ => show _ = 2 * volume.real (affineSimplex 4) from ?_]
  · simp [Finset.card_univ, Fintype.card_perm, Nat.factorial]
    ring
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] <;> ring

/-- The period is not zero. -/
theorem chainIntegral_cubeChain_ne_zero : chainIntegral (𝓡 4) squareForm cubeChain ≠ 0 := by
  rw [chainIntegral_cubeChain]
  obtain ⟨h, h'⟩ := volume_affineSimplex_ne_zero 4
  exact mul_ne_zero (by norm_num) (ENNReal.toReal_ne_zero.2 ⟨h, h'⟩)

end CircleLevel.TorusBundle

namespace CircleLevel

open TorusBundle

/-- **No other multiple is a form of the level.** For `c ≠ 1` the multiple by `c` of the form of
the square of the winding cocycle is not a form of that level. -/
theorem not_isFormOfLevel_windingSquare_smul {c : ℝ} (hc : c ≠ 1) :
    ¬ ChernSimons.IsFormOfLevel (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (windingSquare MilnorJoin.isPrincipalBundle_proj))
      (c • levelForm) := by
  intro h
  let _ : MulAction Circle circleLoop.bundle.E :=
    MulAction.compHom circleLoop.bundle.E (MulEquiv.inv' Circle).toMonoidHom
  obtain ⟨γ, hγ⟩ := isUniversalPrincipalBundle_circle.exists_isClassifyingMap
    circleLoop.bundle.isPrincipalBundle_inv
  have hz : IsFundamentalCycle (FlatTorus.orientation 4) (toSingularChain 4 cubeChain) := by
    rw [toSingularChain_cubeChain]
    exact FlatTorus.isFundamentalCycle_cubeCycle 3
  have h1 := isFormOfLevel_windingSquare.2 (FlatTorus 4) (FlatTorus.orientation 4) model
    circleLoop.bundle
    circleLoop.isSmooth circleLoop.connection circleLoop.isConnection
      squareForm pullback_squareForm γ hγ cubeChain hz
    _ rfl
  have hsmul : Manifold.pullback model (𝓡 4) circleLoop.bundle.proj (c • squareForm) =
      LieGroup.invariantForms.chernWeilForm (𝓡 1) model (c • levelForm) circleLoop.connection := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    have e := DFunLike.congr_fun (congrFun pullback_squareForm p) v
    refine (congrArg (fun t => c * t) e).trans ?_
    rw [LieGroup.chernWeilForm_apply_four, LieGroup.chernWeilForm_apply_four]
    show c * _ = 2 * (c * _ - c * _ + c * _)
    ring
  have h2 := h.2 (FlatTorus 4) (FlatTorus.orientation 4) model circleLoop.bundle circleLoop.isSmooth
    circleLoop.connection circleLoop.isConnection (c • squareForm) hsmul γ hγ cubeChain hz _ rfl
  rw [chainIntegral_const_smul, ← h1] at h2
  exact hc (mul_right_cancel₀ chainIntegral_cubeChain_ne_zero (h2.trans (one_mul _).symm))

end CircleLevel
