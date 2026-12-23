/-
The collars of the shell over the two-point sphere reverse orientation.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Shell
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation

/-!
# Orientation of the shell

The two collars of the shell reverse the orientation of two round spheres times the half line:
the sliding is a deformation of the identity, which fixes the point at infinity of the plane, and
the reflection of the lower sphere makes up for the radii that point out of the ball.

## Main results

* `DefectTQFT.FRS.SphereSketch.preserves_drift`: the sliding preserves orientation.
* `DefectTQFT.FRS.SphereSketch.isOrientationReversing_shellCollar`: the collars of the shell
  reverse orientation.
-/

open Set Function Metric Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

open Canon.Manifold (RadialCollar.halfCollar halfLineCoord contMDiff_halfLineCoord)
open BordismB (halfLine)

/-- The sliding over the half line, without the reflection. -/
def drift (above : Bool) (p : S2 × EuclideanHalfSpace 1) : S2 × EuclideanHalfSpace 1 :=
  (translateFun (slid (halfLineCoord p.2) • shift above) p.1, p.2)

theorem contMDiff_drift (above : Bool) :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ (drift above) :=
  (contMDiff_translateFun.comp (((contDiff_slid.smul contDiff_const).contMDiff.comp
    (contMDiff_halfLineCoord.comp contMDiff_snd)).prodMk contMDiff_fst)).prodMk contMDiff_snd

/-- The sliding over the half line, backwards. -/
def driftInv (above : Bool) (p : S2 × EuclideanHalfSpace 1) : S2 × EuclideanHalfSpace 1 :=
  (translateFun (-(slid (halfLineCoord p.2) • shift above)) p.1, p.2)

theorem contMDiff_driftInv (above : Bool) :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ (driftInv above) :=
  (contMDiff_translateFun.comp (((contDiff_slid.smul contDiff_const).neg.contMDiff.comp
    (contMDiff_halfLineCoord.comp contMDiff_snd)).prodMk contMDiff_fst)).prodMk contMDiff_snd

/-- The sliding over the half line is a diffeomorphism. -/
def driftDiffeomorph (above : Bool) :
    (S2 × EuclideanHalfSpace 1) ≃ₘ^∞⟮(𝓡 2).prod (𝓡∂ 1), (𝓡 2).prod (𝓡∂ 1)⟯
      (S2 × EuclideanHalfSpace 1) where
  toFun := drift above
  invFun := driftInv above
  left_inv p := Prod.ext (by
    simp [drift, driftInv, translateFun_translateFun, translateFun_zero]) rfl
  right_inv p := Prod.ext (by
    simp [drift, driftInv, translateFun_translateFun, translateFun_zero]) rfl
  contMDiff_toFun := contMDiff_drift above
  contMDiff_invFun := contMDiff_driftInv above

/-- **The sliding preserves orientation.** -/
theorem preserves_drift (above : Bool) :
    ((Manifold.sphereOrientation 2).prod halfLine).Preserves
      ((Manifold.sphereOrientation 2).prod halfLine) (drift above) := by
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    Subtype.preconnectedSpace
      (Convex.isPreconnected fun x hx y hy a b ha hb _ =>
        add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  set q : S2 := ofSpace (-1, 0, 0)
  have hq : ¬0 < 1 + (spherePos q).1 := by
    rw [spherePos_ofSpace (by norm_num [sqLength])]
    norm_num [sqLength]
  have fixq : ∀ c, translateFun c q = q := fun c => translateFun_missing c hq
  set t₀ : EuclideanHalfSpace 1 := Canon.Manifold.halfLineMk 0
  have h0 : halfLineCoord t₀ = 0 := by simp [t₀, Canon.Manifold.halfLineCoord_mk]
  have hfix : drift above (q, t₀) = (q, t₀) := Prod.ext (fixq _) rfl
  have e1 : (fun z : S2 × EuclideanHalfSpace 1 => drift above (z.1, t₀)) =
      fun z => (z.1, t₀) := funext fun z => by
    simp [drift, h0, slid_zero, translateFun_zero]
  have e2 : (fun z : S2 × EuclideanHalfSpace 1 => drift above (q, z.2)) =
      fun z => (q, z.2) := funext fun z =>
    Prod.ext (fixq _) rfl
  have d1 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡∂ 1) (q, t₀)).prodMk
    (hasMFDerivAt_const (I := (𝓡 2).prod (𝓡∂ 1)) (I' := 𝓡∂ 1) t₀ (q, t₀))
  have d2 := (hasMFDerivAt_const (I := (𝓡 2).prod (𝓡∂ 1)) (I' := 𝓡 2) q (q, t₀)).prodMk
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡∂ 1) (q, t₀))
  have hd : mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) (drift above) (q, t₀) =
      ContinuousLinearMap.id ℝ _ := by
    rw [mfderiv_prod_eq_add ((contMDiff_drift above).mdifferentiableAt (by simp))]
    show mfderiv _ _ (fun z : S2 × EuclideanHalfSpace 1 => drift above (z.1, t₀)) (q, t₀) +
      mfderiv _ _ (fun z : S2 × EuclideanHalfSpace 1 => drift above (q, z.2)) (q, t₀) = _
    rw [e1, e2, d1.mfderiv, d2.mfderiv]
    exact ContinuousLinearMap.ext fun v => Prod.ext (add_zero _) (zero_add _)
  refine Manifold.Orientation.preserves_of_connected (x₀ := (q, t₀))
    (driftDiffeomorph above).isLocalDiffeomorph ?_
  obtain ⟨A, hA, hAo⟩ :=
    Manifold.Orientation.preservesAt_id ((Manifold.sphereOrientation 2).prod halfLine) (q, t₀)
  refine ⟨A, fun v => ((hA v).trans (congrArg (fun L => L v) (mfderiv_id.trans hd.symm))), ?_⟩
  refine hAo.trans ?_
  show ((Manifold.sphereOrientation 2).prod halfLine).toFun (q, t₀) = _
  congr 1
  exact hfix.symm

/-- A side of the shell reverses the orientation of the sphere times the half line. -/
theorem preserves_sideCollar (above : Bool) :
    ((Manifold.sphereOrientation 2).prod halfLine).Preserves (-Manifold.Orientation.euclidean 3)
      (fun p : S2 × EuclideanHalfSpace 1 => sideCollar above (p.1, halfLineCoord p.2)) := by
  set o := (Manifold.sphereOrientation 2).prod halfLine
  set c := RadialCollar.halfCollar shellCentre (inward above) (sheetRadius above)
  have hc : ∀ p, MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) c p := fun p =>
    ((Canon.Manifold.RadialCollar.isLocalDiffeomorph_collarMap (sheetRadius_pos above)
      (inward_ne_zero above) _).mdifferentiableAt (by simp)).comp p
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero))
  have hh : ∀ p, o.PreservesAt (if above then -Manifold.Orientation.euclidean 3
      else Manifold.Orientation.euclidean 3) c p := fun p => by
    rw [Manifold.Orientation.preservesAt_iff_other]
    have h := Canon.Manifold.RadialCollar.preservesOrientationAt_halfCollar (c := shellCentre)
      (sheetRadius_pos above) (inward_ne_zero above) p
    have e : o.toOther =
        (Canon.ManifoldOrientation.sphere 2).prod (Canon.ManifoldOrientation.halfSpace 1) := by
      rw [Manifold.Orientation.toOther_prod, Manifold.toOther_sphereOrientation,
        BordismB.toOther_halfLine]
    rw [← e, ← Manifold.Orientation.toOther_euclidean] at h
    cases above
    · rw [if_pos (show (0 : ℝ) < inward false by simp [inward])] at h
      exact h
    · rw [if_neg (show ¬(0 : ℝ) < inward true by simp [inward])] at h
      exact h
  have hm : ∀ p : S2 × EuclideanHalfSpace 1, MDifferentiableAt ((𝓡 2).prod (𝓡∂ 1))
      ((𝓡 2).prod (𝓡∂ 1)) (Prod.map (sideFlip above) id) p := fun p =>
    ((contMDiff_sideFlip above).mdifferentiableAt (by simp)).prodMap mdifferentiableAt_id
  intro p
  show o.PreservesAt _ (c ∘ drift above ∘ Prod.map (sideFlip above) id) p
  have hdm := ((contMDiff_drift above).mdifferentiableAt (x := Prod.map (sideFlip above) id p)
    (by simp)).comp p (hm p)
  cases above
  · have hf : o.PreservesAt (-o) (Prod.map (sideFlip false) id) p := by
      have hneg : ((-Manifold.sphereOrientation 2).prod halfLine) = -o :=
        Manifold.Orientation.neg_prod _ _
      rw [← hneg]
      exact (reverses_flip p.1).prodMap (Manifold.Orientation.preservesAt_id halfLine p.2)
        ((contMDiff_sideFlip false).mdifferentiableAt (by simp)) mdifferentiableAt_id
    exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hh _)).comp
      ((Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_drift false _)).comp hf
        ((contMDiff_drift _).mdifferentiableAt (by simp)) (hm p)) (hc _) hdm
  · exact (hh _).comp ((preserves_drift true _).comp
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ p.1)
        (Manifold.Orientation.preservesAt_id _ p.2) mdifferentiableAt_id mdifferentiableAt_id)
      ((contMDiff_drift _).mdifferentiableAt (by simp)) (hm p)) (hc _) hdm

/-- A side of the shell reverses the orientation of the sphere times the line. -/
theorem preserves_sideCollar_line (above : Bool) :
    ((Manifold.sphereOrientation 2).prod
      (Manifold.Orientation.ofOther Canon.ManifoldOrientation.real)).Preserves
      (-Manifold.Orientation.euclidean 3) (sideCollar above) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  set ℓ := Manifold.Orientation.ofOther Canon.ManifoldOrientation.real
  have hco : halfLine.Preserves ℓ halfLineCoord :=
    (Manifold.Orientation.preserves_toOther_iff halfLine ℓ halfLineCoord).1 (by
      rw [BordismB.toOther_halfLine]
      exact Canon.isOrientationPreserving_halfLineCoord)
  have hcd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero
  set t₀ : EuclideanHalfSpace 1 := Canon.Manifold.halfLineMk 0
  refine Manifold.Orientation.preserves_of_connected
    (x₀ := Prod.map id halfLineCoord (polePt true, t₀)) (isLocalDiffeomorph_sideCollar above) ?_
  exact Manifold.Orientation.PreservesAt.of_comp_right
    ((Manifold.Orientation.preservesAt_id (Manifold.sphereOrientation 2) (polePt true)).prodMap
      (hco t₀) mdifferentiableAt_id (hcd t₀))
    (preserves_sideCollar above (polePt true, t₀))
    ((isLocalDiffeomorph_sideCollar above _).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap (hcd t₀))

/-- **The collars of the shell reverse the orientation of two spheres times the line.** -/
theorem isOrientationReversing_shellCollar :
    Canon.IsOrientationReversing
      (((BordismB.ClosedOrientedManifold.sphere 2).sum
        (BordismB.ClosedOrientedManifold.sphere 2)).toOther.orientation.prod
          Canon.ManifoldOrientation.real)
      (Canon.standardOrientation 3) shell.collarMap := by
  set S := (BordismB.ClosedOrientedManifold.sphere 2).sum
    (BordismB.ClosedOrientedManifold.sphere 2)
  set ℓ := Manifold.Orientation.ofOther Canon.ManifoldOrientation.real
  suffices h : (S.orientation.prod ℓ).Preserves (-Manifold.Orientation.euclidean 3) shellCollar by
    have h' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 h
    rw [Manifold.Orientation.toOther_prod, Manifold.Orientation.toOther_neg,
      Manifold.Orientation.toOther_euclidean] at h'
    exact h'
  have hd := shell.isLocalDiffeomorph_collarMap.mdifferentiable (by simp)
  have side : ∀ (above : Bool) (i : S2 → S.carrier), MDifferentiable (𝓡 2) (𝓡 2) i →
      (Manifold.sphereOrientation 2).Preserves S.orientation i →
      (∀ q, shellCollar (i q.1, q.2) = sideCollar above q) →
      ∀ y t, (S.orientation.prod ℓ).PreservesAt (-Manifold.Orientation.euclidean 3) shellCollar
        (i y, t) := by
    intro above i hi ho he y t
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map i id) (w := (y, t))
      ((ho y).prodMap (Manifold.Orientation.preservesAt_id ℓ t) (hi y) mdifferentiableAt_id)
      ((preserves_sideCollar_line above (y, t)).congr_of_eventuallyEq
        (.of_forall fun q => (he q).symm))
      (hd _) ((hi y).prodMap mdifferentiableAt_id)
  rintro ⟨y | y, t⟩
  · exact side true Sum.inl (fun _ => Canon.mdifferentiableAt_inl _)
      (Manifold.Orientation.preserves_inl _ _) (fun _ => rfl) y t
  · exact side false Sum.inr (fun _ => Canon.mdifferentiableAt_inr _)
      (Manifold.Orientation.preserves_inr _ _) (fun _ => rfl) y t

end DefectTQFT.FRS.SphereSketch

end
