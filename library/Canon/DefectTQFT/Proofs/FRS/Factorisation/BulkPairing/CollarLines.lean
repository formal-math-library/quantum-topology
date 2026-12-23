/-
The lines of the collars of the shell over the insertions.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ShellReading

/-!
# The lines of the collars over the poles

For negative depths outside the shell the collar of a side slides linearly; over a pole it carries
the framing of the mark to a horizontal vector on the straight move of the column of that side.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.doublePt`: a point of the double on a side.

## Main results

* `DefectTQFT.FRS.SphereSketch.sideCollar_eq`: the collars in the cylinder.
* `DefectTQFT.FRS.SphereSketch.mfderiv_slide_poleVec`: the vector of the mark along it.
* `DefectTQFT.FRS.SphereSketch.slid_of_le`: the depths outside.
-/

open Set Function Metric Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

theorem slid_of_le {t : ℝ} (h : t ≤ 1 / 16) : slid t = 2 * t := by
  rw [slid, Canon.Manifold.collarProfile_of_le h]

theorem sideFlip_polePt (above b : Bool) : sideFlip above (polePt b) = polePt b := by
  cases above
  · exact flip_polePt b
  · rfl

theorem smul_shift_add (above b : Bool) (c : ℝ) :
    (0, poleLevel b) + c • shift above = planeTilt (c * slot above, poleLevel b + c * scale) := by
  rw [show (c * slot above, poleLevel b + c * scale) =
      ((0, poleLevel b) : ℝ × ℝ) + c • (slot above, scale) by simp, map_add, map_smul,
    planeTilt_apply (0, _)]
  simp [shift, slot]

/-- **The collar of a side slides the sphere at the height of its depth.** -/
theorem sideCollar_eq (above : Bool) (y : S2) (t : ℝ) :
    sideCollar above (y, t) = cylinderSpace
      (translateFun (slid t • shift above) (sideFlip above y), side above * (1 - slid t)) := by
  rw [sideCollar, slide_apply]
  simp only [Canon.Manifold.RadialCollar.collarMap, cylinderSpace]
  congr 2
  simp only [Canon.Manifold.RadialCollar.radius, heightRadius, slid]
  cases above
  · simp only [sheetRadius, inward, side, Bool.false_eq_true, if_false, one_mul]
    congr 1
    ring
  · simp only [sheetRadius, inward, side, if_true, ← exp_add]
    congr 1
    ring

/-- A point of the double on a side. -/
def doublePt (above : Bool) (y : S2) : S2 ⊕ S2 :=
  if above then Sum.inl y else Sum.inr y

/-- Over the plane a map which moves it by an affine map moves its vectors by the linear one. -/
theorem mfderiv_of_planePt {f : S2 → S2} (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) {m : ℝ} {c : ℝ × ℝ}
    (h : ∀ w, f (planePt w) = planePt ((m * w.1, w.2) + c)) (w v : ℝ × ℝ) :
    (mfderiv (𝓡 2) (𝓡 2) f (planePt w) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt w v) :
        EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt ((m * w.1, w.2) + c) (m * v.1, v.2) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hL : HasFDerivAt (fun w : ℝ × ℝ => (m * w.1, w.2) + c)
      ((m • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) w :=
    ((hasFDerivAt_fst.const_mul m).prodMk hasFDerivAt_snd).add_const c
  have h1 := mfderiv_comp_apply w (hf.mdifferentiableAt (by simp) (x := planePt w))
    (contMDiff_planePt.mdifferentiableAt (by simp)) v
  have h2 : f ∘ planePt = planePt ∘ fun w : ℝ × ℝ => (m * w.1, w.2) + c := funext h
  rw [h2] at h1
  refine h1.symm.trans ((mfderiv_comp_apply w (contMDiff_planePt.mdifferentiableAt (by simp))
    hL.hasMFDerivAt.mdifferentiableAt v).trans ?_)
  rw [hL.hasMFDerivAt.mfderiv]
  rfl

theorem flip_planePt (w : ℝ × ℝ) : flip (planePt w) = planePt (-w.1, w.2) := by
  have hp : 0 < sqLength (planeSpace w) := sqLength_planeSpace_pos w
  refine (flip_ofSpace hp).trans ?_
  simp [planePt, planeSpace]

theorem sideFlip_planePt (above : Bool) (w : ℝ × ℝ) :
    sideFlip above (planePt w) = planePt (side above * w.1, w.2) := by
  cases above
  · show flip (planePt w) = _
    simp [flip_planePt, side]
  · simp [sideFlip, side]

/-- **The framing of a mark along the line is horizontal.** -/
theorem mfderiv_slide_poleVec (above b : Bool) (c : ℝ × ℝ) {f : S2 → S2}
    (hf : ∀ y, f y = translateFun c (sideFlip above y)) :
    (mfderiv (𝓡 2) (𝓡 2) f (polePt b) (poleVec b (0, 1, 0)) : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt ((0, poleLevel b) + c) (side above / 2, 0) :
        EuclideanSpace ℝ (Fin 2)) := by
  have hf' : ContMDiff (𝓡 2) (𝓡 2) ∞ f := by
    rw [funext hf]
    exact (contMDiff_translateFun_right c).comp (contMDiff_sideFlip above)
  have hvec : (poleVec b (0, 1, 0) : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) planePt (0, poleLevel b) (1 / 2, 0) :
        EuclideanSpace ℝ (Fin 2)) := by
    refine Eq.trans ?_ (mfderiv_planePt _ _).symm
    unfold poleVec
    rw [show planeSpace (0, poleLevel b) = shifted b (0, 0, heightSign b) by
      cases b <;> norm_num [planeSpace, shifted, heightSign, poleLevel]]
    congr 1
    norm_num
    rfl
  have hplane : ∀ w, f (planePt w) = planePt ((side above * w.1, w.2) + c) := fun w => by
    rw [hf, sideFlip_planePt, translateFun_planePt]
  have h := mfderiv_of_planePt hf' hplane (0, poleLevel b) (1 / 2, 0)
  rw [← hvec] at h
  refine Eq.trans ?_ (h.trans ?_)
  · rw [show planePt (0, poleLevel b) = polePt b from planePt_pole b]
  · rw [show ((side above * ((0, poleLevel b) : ℝ × ℝ).1, (0, poleLevel b).2) : ℝ × ℝ) =
      (0, poleLevel b) by simp]
    simp [div_eq_inv_mul, mul_comm]
    rfl

end DefectTQFT.FRS.SphereSketch

end
