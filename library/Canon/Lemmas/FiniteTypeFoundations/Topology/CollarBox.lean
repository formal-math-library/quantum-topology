/-
A shrinking of three-space into the open box.
-/
import Canon.Lemmas.Clasper.LinkingBox
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedBoxY
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryCollar

/-!
# The shrinking of space into the box

Three-space has an orientation-preserving embedding into the open box which is a local
diffeomorphism.

## Main results

* `FiniteTypeFoundations.boxShrink`, `isLocalDiffeomorph_boxShrink`, `preserves_boxShrink`.
-/

open Set Topology Filter
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- Three-space squeezed into a small box about the centre of the open box. -/
def boxShrinkAmbient (q : Space) : Space :=
  (200⁻¹ : ℝ) • Clasper.linkingBox 0 0 q + boxCentre

theorem boxShrinkAmbient_mem (q : Space) : boxShrinkAmbient q ∈ openBox := by
  obtain ⟨p, hp⟩ := Clasper.modelToEuclidean.surjective (Clasper.linkingBox 0 0 q)
  have hm := (Clasper.mem_range_linkingBox (m := 0) (k := 0) (p := p)).1 ⟨q, hp.symm⟩
  have hk : (starRingEnd ℂ) (Clasper.slotDir 0) = 1 := by simp [Clasper.slotDir]
  simp only [hk, one_mul, sub_zero] at hm
  obtain ⟨h1, h2, h3⟩ := hm
  rw [abs_lt] at h1 h2 h3
  have h : ‖p.2‖ ≤ 12 ∧ |p.1 / 2| ≤ 1 := by
    refine ⟨(Complex.norm_le_abs_re_add_abs_im _).trans ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have := abs_le.2 (⟨by linarith, by linarith⟩ : -8 ≤ p.2.re ∧ p.2.re ≤ 8)
    have := abs_le.2 (⟨by linarith, by linarith⟩ : -4 ≤ p.2.im ∧ p.2.im ≤ 4)
    linarith
  have e : boxShrinkAmbient q = boxScale (p.1 / 2, (1 / 2 : ℝ) • p.2) := by
    rw [boxShrinkAmbient, ← hp, boxScale,
      show ((p.1 / 2, (1 / 2 : ℝ) • p.2) : ℝ × ℂ) = (1 / 2 : ℝ) • p from
        Prod.ext (by simp [div_eq_inv_mul]) rfl, map_smul, smul_smul]
    norm_num
  rw [e]
  refine boxScale_mem_openBox h.2 ?_
  rw [norm_smul]
  norm_num
  linarith [h.1]

theorem contMDiff_boxShrinkAmbient : ContMDiff (𝓡 3) (𝓡 3) ∞ boxShrinkAmbient :=
  (((Clasper.contMDiff_linkingBox 0 0).contDiff.const_smul (200⁻¹ : ℝ)).add
    contDiff_const).contMDiff

theorem preserves_boxShrinkAmbient :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      boxShrinkAmbient := by
  intro q
  let F : Space → Space := fun z => (200⁻¹ : ℝ) • z + boxCentre
  have hd : ∀ z, HasFDerivAt F ((200⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Space) z := fun z =>
    ((hasFDerivAt_id z).const_smul (200⁻¹ : ℝ)).add_const boxCentre
  have hF : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) F
      (Clasper.linkingBox 0 0 q) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hd _).fderiv, ContinuousLinearMap.det]
    simp [LinearMap.det_smul]
  exact Manifold.Orientation.PreservesAt.comp (g := F) (f := Clasper.linkingBox 0 0) hF
    (Clasper.preserves_linkingBox 0 0 q) ((hd _).differentiableAt.mdifferentiableAt)
    ((Clasper.contMDiff_linkingBox 0 0).mdifferentiableAt (by simp))

/-- Three-space embedded in the open box. -/
def boxShrink : Space → openBox :=
  Clasper.opensLift openBox boxShrinkAmbient

theorem coe_boxShrink (q : Space) : (boxShrink q : Space) = boxShrinkAmbient q :=
  Clasper.coe_opensLift (boxShrinkAmbient_mem q)

theorem injective_boxShrink : Function.Injective boxShrink := fun p q h => by
  have e := congrArg (Subtype.val : openBox → Space) h
  rw [coe_boxShrink, coe_boxShrink, boxShrinkAmbient, boxShrinkAmbient, add_left_inj] at e
  exact Clasper.injective_linkingBox 0 0 (smul_right_injective Space (by norm_num) e)

theorem contMDiff_boxShrink : ContMDiff (𝓡 3) (𝓡 3) ∞ boxShrink := fun q =>
  (Clasper.contMDiffOn_opensLift contMDiff_boxShrinkAmbient.contMDiffOn
    (fun p _ => boxShrinkAmbient_mem p)).contMDiffAt univ_mem

theorem preserves_boxShrink :
    (Manifold.Orientation.euclidean 3).Preserves boxOrientation boxShrink := fun q =>
  Clasper.preservesAt_opensLift isOpen_univ (mem_univ q) contMDiff_boxShrinkAmbient.contMDiffOn
    (fun p _ => boxShrinkAmbient_mem p) (preserves_boxShrinkAmbient q)

theorem isLocalDiffeomorph_boxShrink : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ boxShrink := fun q => by
  obtain ⟨A, hA, -⟩ := preserves_boxShrink q
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => contMDiff_boxShrink y) ?_
  have : ⇑(mfderiv (𝓡 3) (𝓡 3) boxShrink q) = A := funext fun v => (hA v).symm
  rw [this]
  exact A.bijective

end FiniteTypeFoundations

end
