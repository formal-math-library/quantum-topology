/-
A holomorphic disc over the solid tube transverse to the Reeb vector, and a structure that does
not kill the Reeb vector.
-/
import Canon.Lemmas.EmbeddedContact.StandardTube

/-!
# The disc over the standard tube

For the form `dz + (x dy - y dx) / 2` and the standard structure the map
`x + i y ↦ (|x + i y|² / 4, (x, y, 0))` to the line times the tube is holomorphic, with a
differential that is not vertical.  Adding `α(v) e` to the standard structure, with `e` the lift of
`∂/∂y` to the contact planes, gives a smooth field with the same restriction to the contact
planes that does not kill the Reeb vector.

## Main definitions

* `EmbeddedContact.StandardTube.discMap`: the disc.
* `EmbeddedContact.StandardTube.shiftedStructure`: the shifted field.
-/

open scoped Manifold ContDiff Topology
open Set Manifold3

noncomputable section

namespace EmbeddedContact.StandardTube

open RadialForm (Space3)

/-- The point of three-space over a point of the plane, at height zero. -/
def discPoint : ℂ →L[ℝ] Space3 :=
  Complex.reCLM.smulRight (basisVec 0) + Complex.imCLM.smulRight (basisVec 1)

/-- The disc in the line times the tube. -/
def discMap (w : ℂ) : ℝ × SolidTube :=
  ((w.re * w.re + w.im * w.im) / 4, SolidTube.proj (discPoint w))

/-- The differential of the height of the disc. -/
def discHeight (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (w.re / 2) • Complex.reCLM + (w.im / 2) • Complex.imCLM

theorem hasMFDerivAt_discMap_fst (w : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (discMap z).1) w (discHeight w) := by
  have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  refine ((((hre.fun_mul hre).fun_add (him.fun_mul him)).mul_const (4 : ℝ)⁻¹).congr_fderiv
    (ContinuousLinearMap.ext fun h => ?_)).hasMFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => ?_)
  · simp [discHeight]; ring
  · simp [discMap, div_eq_mul_inv]

theorem hasMFDerivAt_discMap_snd (w : ℂ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (discMap z).2) w discPoint := by
  have hp := ((SolidTube.contMDiff_proj 1).mdifferentiable one_ne_zero (discPoint w)).hasMFDerivAt
  rw [SolidTube.mfderiv_proj] at hp
  exact hp.comp (f := discPoint) w discPoint.hasFDerivAt.hasMFDerivAt

/-- The standard structure turns the lift of a vector of the plane. -/
theorem structureMap_discPoint (w h : ℂ) :
    (structureMap (discMap w).2 (discPoint h) : Space3) =
      !₂[-h.im, h.re, -(w.im * h.im + w.re * h.re) / 2] := by
  have e : (!₂[-(discPoint h 1), discPoint h 0,
      -((discMap w).2.1.2 * discPoint h 1 + (discMap w).2.1.1 * discPoint h 0) / 2] : Space3) =
      !₂[-h.im, h.re, -(w.im * h.im + w.re * h.re) / 2] := by
    ext i
    fin_cases i <;> simp [discPoint, discMap, SolidTube.proj, basisVec]
  exact (structureMap_apply _ _).trans e

/-- The disc satisfies the first equation. -/
theorem discHeight_mul_I (w h : ℂ) :
    discHeight w (Complex.I * h) =
      -SaddleTube.saddleForm 0 (discMap w).2 (fun _ => discPoint h) := by
  rw [SaddleTube.saddleForm_apply]
  simp [discHeight, discPoint, discMap, SolidTube.proj, basisVec]

/-- The disc satisfies the second equation. -/
theorem extDeriv_discPoint_mul_I (w h : ℂ) (v : Space3) :
    Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (discMap w).2
      ![discPoint (Complex.I * h) -
        (show Space3 from structureMap (discMap w).2 (discPoint h)), v] = 0 := by
  refine (SaddleTube.extDeriv_saddleForm 0 _ _ v).trans ?_
  erw [structureMap_discPoint w h]
  simp [discPoint, basisVec]

/-- The disc does not satisfy the second equation with the sign of the structure changed. -/
theorem extDeriv_discPoint_add :
    Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm 0) (discMap 0).2
      ![discPoint (Complex.I * 1) +
        (show Space3 from structureMap (discMap 0).2 (discPoint 1)), basisVec 0] ≠ 0 := by
  intro h
  have e := (SaddleTube.extDeriv_saddleForm 0 _ _ _).symm.trans h
  erw [structureMap_discPoint 0 1] at e
  simp [discPoint, basisVec] at e

/-- The lift of `∂/∂y` to the contact plane at a point upstairs. -/
def liftY (p : Space3) : Space3 := basisVec 1 + (-(p 0 / 2)) • basisVec 2

/-- The value of the contact form at a point upstairs, as a linear map. -/
def formUpstairs (p : Space3) : Space3 →L[ℝ] ℝ :=
  (-(p 1 / 2)) • EuclideanSpace.proj (0 : Fin 3) + (p 0 / 2) • EuclideanSpace.proj (1 : Fin 3) +
    EuclideanSpace.proj (2 : Fin 3)

/-- The shifted structure at a point upstairs. -/
def shiftedUpstairs (p : Space3) : Space3 →L[ℝ] Space3 :=
  structureUpstairs p + (formUpstairs p).smulRight (liftY p)

/-- The standard structure shifted by the form times a vector of the contact plane. -/
def shiftedStructure (q : SolidTube) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  show Space3 →L[ℝ] Space3 from shiftedUpstairs !₂[q.1.1, q.1.2, 0]

theorem shiftedStructure_apply (q : SolidTube) (v : Space3) :
    (shiftedStructure q v : Space3) = (show Space3 from structureMap q v) +
      SaddleTube.saddleForm 0 q (fun _ => v) • liftY !₂[q.1.1, q.1.2, 0] := by
  refine congrArg₂ (· + ·) rfl (congrArg (fun c : ℝ => c • liftY !₂[q.1.1, q.1.2, 0]) ?_)
  rw [SaddleTube.saddleForm_apply]
  simp [formUpstairs]

theorem saddleForm_liftY (q : SolidTube) :
    SaddleTube.saddleForm 0 q (fun _ => liftY !₂[q.1.1, q.1.2, 0]) = 0 := by
  rw [SaddleTube.saddleForm_apply]
  simp [liftY, basisVec]

/-- The shifted field is smooth in the charts. -/
theorem contDiffOn_shiftedStructure (x₀ : SolidTube) :
    ContDiffOn ℝ ∞
      (fun z : Space3 =>
        let x := (extChartAt (𝓡 3) x₀).symm z
        (tangentCoordChange (𝓡 3) x x₀ x).comp
          ((show Space3 →L[ℝ] Space3 from shiftedStructure x).comp
            (tangentCoordChange (𝓡 3) x₀ x x)))
      (extChartAt (𝓡 3) x₀).target := by
  have h1 : ContDiff ℝ ∞ fun p : Space3 => -(p 1 / 2) :=
    (((EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).div_const 2).neg
  have h0 : ContDiff ℝ ∞ fun p : Space3 => p 0 / 2 :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).div_const 2
  have hsm : ContDiff ℝ ∞ shiftedUpstairs := by
    have hs : ContDiff ℝ ∞ structureUpstairs :=
      (contDiff_const (c := _)).add
        ((h1.smul (contDiff_const (c := _))).add (h0.neg.smul (contDiff_const (c := _))))
    have hf : ContDiff ℝ ∞ formUpstairs :=
      ((h1.smul (contDiff_const (c := _))).add (h0.smul (contDiff_const (c := _)))).add
        (contDiff_const (c := _))
    exact hs.add (hf.smulRight (contDiff_const.add (h0.neg.smul contDiff_const)))
  refine hsm.contDiffOn.congr fun z hz => ?_
  have hq := (extChartAt (𝓡 3) x₀).map_target hz
  have h2 : ∀ w : SolidTube, w = SolidTube.proj z → w ∈ (extChartAt (𝓡 3) x₀).source →
      (tangentCoordChange (𝓡 3) w x₀ w).comp
        ((show Space3 →L[ℝ] Space3 from shiftedStructure w).comp
          (tangentCoordChange (𝓡 3) x₀ w w)) = shiftedUpstairs z := by
    rintro w rfl h
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) h,
      SolidTube.tangentCoordChange_eq_id h (mem_extChartAt_source _)]
    refine ContinuousLinearMap.ext fun v => ?_
    show shiftedUpstairs !₂[z 0, z 1, 0] v = shiftedUpstairs z v
    simp [shiftedUpstairs, structureUpstairs, formUpstairs, liftY]
  exact h2 _ (SolidTube.extChartAt_symm_apply x₀ z) hq

/-- On the contact planes the shifted field is the standard structure. -/
theorem shiftedStructure_eq_of_ker (q : SolidTube) (v : Space3)
    (hv : SaddleTube.saddleForm 0 q (fun _ => v) = 0) :
    (shiftedStructure q v : Space3) = structureMap q v := by
  rw [shiftedStructure_apply, hv, zero_smul, add_zero]

/-- The shifted field has values in the contact planes. -/
theorem saddleForm_shiftedStructure (q : SolidTube) (v : Space3) :
    SaddleTube.saddleForm 0 q (fun _ => shiftedStructure q v) = 0 := by
  have key : ∀ (a b : Space3) (c : ℝ), SaddleTube.saddleForm 0 q (fun _ => a + c • b) =
      SaddleTube.saddleForm 0 q (fun _ => a) + c * SaddleTube.saddleForm 0 q (fun _ => b) :=
    fun a b c => by
      simp only [SaddleTube.saddleForm_apply]
      simp
      ring
  refine ((congrArg (fun u : Space3 => SaddleTube.saddleForm 0 q fun _ => u)
    (shiftedStructure_apply q v)).trans (key _ _ _)).trans ?_
  rw [saddleForm_liftY, mul_zero, add_zero]
  exact saddleForm_structureMap q v

/-- The shifted field does not kill the Reeb vector `∂/∂z` on the axis. -/
theorem shiftedStructure_reeb_ne_zero :
    (shiftedStructure (SaddleTube.axis 0) (basisVec 2) : Space3) ≠ 0 := fun h => by
  have e1 := congrArg (fun u : Space3 => u 1)
    (show shiftedUpstairs !₂[(SaddleTube.axis 0).1.1, (SaddleTube.axis 0).1.2, 0] (basisVec 2) = 0
      from h)
  simp [shiftedUpstairs, structureUpstairs, formUpstairs, liftY, basisVec] at e1

end EmbeddedContact.StandardTube

end
