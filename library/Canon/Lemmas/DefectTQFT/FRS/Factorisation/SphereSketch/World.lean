/-
The drawing of the two-point sphere read in the sphere times the line.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Plane
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Lines
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets

/-!
# The drawing read over the round sphere

The plane is laid on the sphere with the second axis along the germs at both poles.  A point of
the drawing with height `η`, place `X` and level `y` is the point over `(X - shear η, y)` at the
height `η`.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.worldPt`: the plane in the world sheet.
* `DefectTQFT.FRS.SphereSketch.world`: the drawing in the sheet times the line.
-/

open scoped Manifold ContDiff Topology
open BordismB Set DefectTQFT.RoundSphere DefectTQFT.RoundSheets

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The slope of the coordinates of the drawing against those of the plane. -/
def tilt : ℝ :=
  scale / (2 + 2 * scale)

/-- The coordinates of the drawing in the plane. -/
def planeTilt : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ - tilt • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The place of the slot of the column of a side, in units of the scale. -/
def slot (above : Bool) : ℝ :=
  if above then scale else 3 * scale

theorem planeTilt_apply (q : ℝ × ℝ) : planeTilt q = (q.1, q.2 - tilt * q.1) := by
  simp [planeTilt]

theorem planeTilt_injective : Function.Injective planeTilt := fun q q' h => by
  simp only [planeTilt_apply, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by have := h.2; rw [h.1] at this; linarith)

/-- **The plane of the drawing in the world sheet.** -/
def worldPt (q : ℝ × ℝ) : Sheet :=
  toSheet (planePt (planeTilt q))

theorem contMDiff_worldPt : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ worldPt :=
  toSheet.contMDiff.comp (contMDiff_planePt.comp planeTilt.contDiff.contMDiff)

theorem worldPt_injective : Function.Injective worldPt :=
  toSheet.injective.comp (planePt_injective.comp planeTilt_injective)

theorem worldPt_pole (b : Bool) : worldPt (0, poleLevel b) = toSheet (polePt b) := by
  rw [worldPt, planeTilt_apply, ← planePt_pole b]
  simp [poleLevel]

theorem mfderiv_worldPt (q v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q v =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (planePt (planeTilt q))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt (planeTilt q) (planeTilt v)) := by
  have h1 := mfderiv_comp_apply q (toSheet.mdifferentiable (by simp) _)
    ((contMDiff_planePt.comp planeTilt.contDiff.contMDiff).mdifferentiableAt (by simp) (x := q)) v
  refine h1.trans (congrArg _ ?_)
  refine (mfderiv_comp_apply q (contMDiff_planePt.mdifferentiableAt (by simp))
    planeTilt.differentiableAt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv, planeTilt.fderiv]
  rfl

theorem injective_mfderiv_worldPt (q : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q) := by
  intro u v e
  have e' := (mfderiv_worldPt q u).symm.trans (e.trans (mfderiv_worldPt q v))
  exact planeTilt_injective (injective_mfderiv_planePt _
    ((toSheet.isLocalDiffeomorph _).bijective_mfderiv (by simp) |>.1 e'))

/-- The differential of the plane in space. -/
theorem mfderiv_worldPt_eq (q v : ℝ × ℝ) {w : ℝ × ℝ} (hw : planeTilt q = w) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q v =
      mfderiv (𝓡 2) (𝓡∂ 2) toSheet (planePt w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace (planeSpace w)
          (-(2 * w.1 * v.1) - 2 * w.2 * (v.2 - tilt * v.1), 2 * v.1, 2 * (v.2 - tilt * v.1))) := by
  subst hw
  refine (mfderiv_worldPt q v).trans (congrArg _ ?_)
  refine (mfderiv_planePt _ _).trans (congrArg _ ?_)
  rw [planeTilt_apply v]

/-- **The drawing read in the sheet times the line.** -/
def world (p : ℝ × ℝ × ℝ) : Sheet × ℝ :=
  (worldPt (p.2.1 - shear p.1, p.2.2), p.1)

theorem world_injective : Function.Injective world := fun p p' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj (worldPt_injective h1)
  rw [h2] at h3
  exact Prod.ext h2 (Prod.ext (sub_left_injective h3) h4)

theorem contMDiff_world : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ world :=
  (contMDiff_worldPt.comp ((contDiff_snd.fst.sub (contDiff_shear.comp contDiff_fst)).prodMk
    contDiff_snd.snd).contMDiff).prodMk contDiff_fst.contMDiff

/-- The differential of the drawing. -/
theorem mfderiv_world (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world p v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (p.2.1 - shear p.1, p.2.2)
        (v.2.1 - deriv shear p.1 * v.1, v.2.2), v.1) := by
  have hg : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.2.1 - shear p.1, p.2.2))
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
        (deriv shear p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    refine HasFDerivAt.prodMk (HasFDerivAt.sub hasFDerivAt_snd.fst ?_) hasFDerivAt_snd.snd
    exact ((contDiff_shear.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst)
  have h := (((contMDiff_worldPt.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    hg.hasMFDerivAt).prodMk hasFDerivAt_fst.hasMFDerivAt).mfderiv
  erw [h]
  rfl

theorem injective_mfderiv_world (p : ℝ × ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) world p) := by
  intro u v e
  erw [mfderiv_world, mfderiv_world] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e3, e4⟩ := Prod.mk.inj (injective_mfderiv_worldPt _ e1)
  rw [e2] at e3
  exact Prod.ext e2 (Prod.ext (sub_left_injective e3) e4)

/-- The plane of the drawing is positive in the sheet. -/
theorem isPositivePair_worldPt (q : ℝ × ℝ) : IsPositivePair sheetOrientation (worldPt q)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q (1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt q (0, 1)) := by
  set w := planeTilt q
  obtain ⟨hn, β, hβ, ho⟩ := positive_basis_ofSpace (sqLength_planeSpace_pos w)
    (v := (-(2 * w.1 * 1) - 2 * w.2 * -tilt, 2 * 1, 2 * -tilt))
    (w := (-(2 * w.1 * 0) - 2 * w.2 * 1, 2 * 0, 2 * 1)) (by
      simp only [RibbonGraphB.det3, planeSpace]
      nlinarith [sq_nonneg w.1, sq_nonneg w.2])
  obtain ⟨A, hA, hAo⟩ := preserves_toSheet (planePt w)
  refine ⟨β.map A, fun i => ?_, ?_⟩
  · refine ((Module.Basis.map_apply β A i).trans (hA (β i))).trans ?_
    rw [hβ]
    generalize Fin.cast _ i = j
    fin_cases j
    · refine Eq.trans ?_ (mfderiv_worldPt_eq q (1, 0) rfl).symm
      refine congrArg _ ?_
      simp [w]
    · refine Eq.trans ?_ (mfderiv_worldPt_eq q (0, 1) rfl).symm
      refine congrArg _ ?_
      simp [w]
  · refine ((Module.Basis.orientation_map β A).trans (congrArg _ ho)).trans (Eq.trans ?_ hAo)
    exact (DFunLike.congr_fun (Orientation.reindex_refl ℝ _) _).symm

/-- A multiple of the point goes to zero on the sphere. -/
theorem mfderiv_ofSpace_add_smul {q : ℝ × ℝ × ℝ} (hq : 0 < sqLength q) (v : ℝ × ℝ × ℝ) (c : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q (v + c • q) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v := by
  refine CGP.spaceVector_injective _ ((spaceVector_mfderiv_ofSpace hq).trans
    (Eq.trans (congrArg toE3 ?_) (spaceVector_mfderiv_ofSpace hq).symm))
  have hs : Real.sqrt (sqLength q) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hl : q.1 * q.1 + q.2.1 * q.2.1 + q.2.2 * q.2.2 = sqLength q := by
    rw [sqLength]; ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] <;>
    field_simp [hq.ne'] <;> rw [← hl] <;> ring

/-- The second axis of the drawing starts along the germs. -/
theorem mfderiv_worldPt_germ (b : Bool) :
    ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) worldPt (0, poleLevel b) (0, 1) :
        EuclideanSpace ℝ (Fin 2)) =
      a • (sheetVec b (-heightSign b, 0, 0) : EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨2, two_pos, ?_⟩
  have hsp : planeSpace (0, poleLevel b) = shifted b (0, 0, heightSign b) := by
    cases b <;> norm_num [planeSpace, shifted, heightSign, poleLevel]
  have hw : planeTilt (0, poleLevel b) = (0, poleLevel b) := by simp [planeTilt_apply]
  refine (mfderiv_worldPt_eq _ _ hw).trans ?_
  unfold sheetVec poleVec
  erw [← map_smul, ← map_smul]
  congr 1
  · rw [← planePt_pole b]
    rfl
  rw [hsp]
  refine Eq.trans ?_ (mfderiv_ofSpace_add_smul (sqLength_polePt_pos b) _ (heightSign b))
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show -(2 * 0 * 0) - 2 * poleLevel b * (1 - tilt * 0) = 2 * -heightSign b + heightSign b * (0 + 0)
    cases b <;> norm_num [heightSign, poleLevel]
  · show 2 * 0 = 2 * 0 + heightSign b * (0 + 0)
    norm_num
  · show 2 * (1 - tilt * 0) = 2 * 0 + heightSign b * (heightSign b + heightSign b)
    cases b <;> norm_num [heightSign]

end DefectTQFT.FRS.SphereSketch

end
