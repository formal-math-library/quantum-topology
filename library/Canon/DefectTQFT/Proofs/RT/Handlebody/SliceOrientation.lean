/-
The sign of an annulus of slice circles at a flat point of the upper sheet.
-/
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelOrientation
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceTwist
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The sign of an annulus at a flat point

Over a flat part of the upper sheet the feet in the collar have the horizontal coordinates of
the points over them.  So an annulus of slice circles is positive where the horizontal projection
of its parametrisation by angle and height has positive determinant.

## Main results

* `DefectTQFT.HandlebodyModel.collarCoord_flat`: the feet over a flat part.
* `DefectTQFT.HandlebodyModel.SliceTurn.preservesAt_annulus`: the sign of the annulus.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (PreservesOrientationAt)
open Canon.HandlebodyProfile (rounded profile edge)
open Canon.StandardSurface (plane lift InRegion)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-- **Over a flat part of the upper sheet the collar is vertical.** -/
theorem collarCoord_flat {q : ℝ × ℝ × ℝ} (hz : 0 < q.2.2)
    (hflat : profile (g + 1) =ᶠ[𝓝 (Skein.ofCoords3 q)] fun _ => edge)
    (hq : rounded (g + 1) (Skein.ofCoords3 q) = Canon.StandardCollar.level (g + 1) / 2) :
    0 < Canon.RegularFunction.incl (collarCoord g q).1 2 ∧
      (profile (g + 1) =ᶠ[𝓝 (Canon.RegularFunction.incl (collarCoord g q).1)] fun _ => edge) ∧
      plane (collarCoord g q).1 = (q.1, q.2.1) := by
  set a := Skein.ofCoords3 q with ha
  have ha0 : a 0 = q.1 := by simp [ha, Skein.ofCoords3_apply]
  have ha1 : a 1 = q.2.1 := by simp [ha, Skein.ofCoords3_apply]
  have ha2 : a 2 = q.2.2 := by simp [ha, Skein.ofCoords3_apply]
  have hpa : profile (g + 1) a = edge := hflat.self_of_nhds
  have hreg : InRegion (g + 1) (q.1, q.2.1) := fun k => by
    refine Canon.HandlebodyProfile.factor_nonneg (le_of_lt ?_) k
    rw [Canon.HandlebodyProfile.profile_congr (q' := a) (by simp [ha0]) (by simp [ha1]), hpa]
    exact Canon.HandlebodyProfile.edge_pos
  set y := lift (g + 1) true (q.1, q.2.1)
  have hy : Canon.RegularFunction.incl y = !₂[q.1, q.2.1, √edge] := by
    rw [Canon.StandardSurface.incl_lift true hreg,
      Canon.HandlebodyProfile.profile_congr (q' := a) (by simp [ha0]) (by simp [ha1]), hpa]
    simp [Canon.StandardSurface.sign]
  have hy2 : 0 < Canon.RegularFunction.incl y 2 := by
    simp [hy, Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos]
  -- the profile forgets the height
  let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => !₂[x 0, x 1, q.2.2]
  have hTy : T (Canon.RegularFunction.incl y) = a := by
    ext i
    fin_cases i <;> simp [T, hy, ha0, ha1, ha2]
  have hTc : Continuous T := by fun_prop
  have hflat' : profile (g + 1) =ᶠ[𝓝 (Canon.RegularFunction.incl y)] fun _ => edge := by
    have h : Tendsto T (𝓝 (Canon.RegularFunction.incl y)) (𝓝 a) := hTy ▸ hTc.tendsto _
    filter_upwards [h.eventually hflat] with x hx
    exact (Canon.HandlebodyProfile.profile_congr (by simp [T]) (by simp [T])).trans hx
  let t : Canon.openUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨hE, hcol⟩ := Canon.StandardSurface.eventually_collar_flat hy2 hflat' t
  have hcol' := hcol.self_of_nhds
  have hlev : Canon.StandardCollar.levelPoint (g + 1) (y, t) =
      Canon.DoubleModel.levelMap (g + 1) (y, 0) := by
    refine Prod.ext rfl ?_
    show Canon.StandardCollar.level (g + 1) * (1 - 1 / 2) =
      Canon.DoubleModel.collarLevel (g + 1) 0
    rw [Canon.DoubleModel.collarLevel_zero]
    ring
  set n := Canon.DoubleModel.spaceCollar (g + 1) (y, 0) with hn
  change Canon.HandlebodyProfile.squeeze (g + 1) (Canon.StandardCollar.normalMap (g + 1)
    (Canon.StandardCollar.sink (g + 1) (Canon.StandardCollar.levelPoint (g + 1) (y, t)))) = _
    at hcol'
  rw [hlev] at hcol'
  change Canon.HandlebodyProfile.squeeze (g + 1) n = _ at hcol'
  have h0 : n 0 = q.1 := by
    simpa [Canon.HandlebodyProfile.squeeze, Canon.StandardSurface.raiseTo, plane, hy] using
      congrArg (· 0) hcol'
  have h1 : n 1 = q.2.1 := by
    simpa [Canon.HandlebodyProfile.squeeze, Canon.StandardSurface.raiseTo, plane, hy] using
      congrArg (· 1) hcol'
  have hpn : profile (g + 1) n = edge :=
    (Canon.HandlebodyProfile.profile_congr (h0.trans ha0.symm) (h1.trans ha1.symm)).trans hpa
  have hzq : q.2.2 ^ 2 = edge - Canon.StandardCollar.level (g + 1) / 2 := by
    rw [← hq, rounded, hpa, ha2]
    ring
  have h2 : n 2 = q.2.2 := by
    have h := congrArg (· 2) hcol'
    simp [Canon.HandlebodyProfile.squeeze, Canon.StandardSurface.raiseTo,
      Canon.StandardSurface.flatHeight, hpn, t] at h
    have he := Real.sqrt_pos.2 Canon.HandlebodyProfile.edge_pos
    field_simp at h
    rw [← Real.sqrt_sq hz.le, hzq]
    convert h using 2
    ring
  have hcc : collarCoord g q = (y, 0) := by
    show invFun (Canon.DoubleModel.spaceCollar (g + 1)) a = (y, 0)
    have : a = n := by
      ext i
      fin_cases i <;> simp [ha0, ha1, ha2, h0, h1, h2]
    rw [this]
    exact leftInverse_invFun (Canon.DoubleModel.injective_spaceCollar _) _
  rw [hcc]
  exact ⟨hy2, hflat', by simp [plane, hy]⟩

namespace SliceTurn

variable (S : SliceTurn g) {a b : ℝ}
  (hann : ∀ t ∈ Icc a b, ∀ w, Complex.normSq w = S.rimSq → (t, w) ∈ S.discs)

include hann in
/-- **The sign of an annulus at a flat point of the upper sheet.** -/
theorem preservesAt_annulus (hab : a < b) {θ : ℝ} {P : ℝ × ℝ → ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (hz : 0 < (S.place (S.unround (S.rim a b
      (Circle.exp θ, Set.projIcc 0 1 zero_le_one (1 / 2))))).2.2)
    (hflat : profile (g + 1) =ᶠ[𝓝 (Skein.ofCoords3 (S.place (S.unround (S.rim a b
      (Circle.exp θ, Set.projIcc 0 1 zero_le_one (1 / 2))))))] fun _ => edge)
    (hP : (fun u : ℝ × ℝ => ((S.place (S.unround (S.rim a b
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2)))).1,
      (S.place (S.unround (S.rim a b
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2)))).2.1)) =ᶠ[𝓝 (θ, 1 / 2)] P)
    (hD : HasFDerivAt P D (θ, 1 / 2)) (hdet : 0 < LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (DGGPR.StateSpace.Handlebody.surface g).orientation (S.annulus a b)
      (Circle.exp θ, Set.projIcc 0 1 zero_le_one (1 / 2)) := by
  let j : ℝ × ℝ → Circle × Icc (0 : ℝ) 1 := Prod.map Circle.exp (Set.projIcc 0 1 zero_le_one)
  have hsm := S.contMDiff_annulus hann hab.le
  have hjd₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) (1 / 2) :=
    ((contMDiffOn_projIcc (n := 1) (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩).contMDiffAt
      (Icc_mem_nhds (by norm_num) (by norm_num))).mdifferentiableAt one_ne_zero
  have hjd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) j (θ, 1 / 2) :=
    (Manifold.mdifferentiableAt_circleExp θ).prodMap hjd₂
  have hj : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) j (θ, 1 / 2) :=
    Manifold.Orientation.PreservesAt.prodMap (Surface.preserves_circleExp θ)
      (Manifold.Orientation.preservesAt_projIcc (by norm_num) (by norm_num))
      (Manifold.mdifferentiableAt_circleExp θ) hjd₂
  -- the collar orientation makes the projection positive
  have hflat' := collarCoord_flat hz hflat (S.rounded_place_rim hann hab.le _)
  have hπd : ∀ y, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g + 1)) y := fun y =>
    Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp)
  have hπ : (DGGPR.StateSpace.Handlebody.surface g).orientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation)
      (plane (g := g + 1)) (S.annulus a b (j (θ, 1 / 2))) := by
    rw [DefectTQFT.AGS.handlebodySurface_orientation, Canon.StandardSurface.leftOrientation,
      Manifold.Orientation.preservesAt_iff_other]
    exact Canon.StandardSurface.preservesOrientationAt_plane hflat'.1 hflat'.2.1
  have hhd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) (S.annulus a b ∘ j) (θ, 1 / 2) :=
    (hsm.mdifferentiable (by simp) _).comp _ hjd
  have hev : plane ∘ (S.annulus a b ∘ j) =ᶠ[𝓝 (θ, 1 / 2)] P := by
    have hc : ContinuousAt (fun u : ℝ × ℝ => S.place (S.unround (S.rim a b (j u))))
        (θ, 1 / 2) := by
      obtain ⟨-, e2⟩ := S.unround_mem (S.rim_mem_discs hann hab.le (j (θ, 1 / 2)))
      refine ContinuousAt.comp (g := S.place)
        (S.contDiffOn_place.continuousOn.continuousAt (S.isOpen_domain.mem_nhds e2)) ?_
      refine ContinuousAt.comp (g := S.unround)
        (SliceField.contDiffOn_unround.continuousOn.continuousAt (SliceField.isOpen_image.mem_nhds
          (S.discs_subset (S.rim_mem_discs hann hab.le (j (θ, 1 / 2)))))) ?_
      exact ((S.contMDiff_rim a b).continuous.comp
        (Circle.exp.continuous.prodMap continuous_projIcc)).continuousAt
    have h1 : ∀ᶠ u in 𝓝 (θ, 1 / 2), 0 < (S.place (S.unround (S.rim a b (j u)))).2.2 :=
      (continuous_snd.comp continuous_snd).continuousAt.comp hc |>.eventually
        (eventually_gt_nhds hz)
    have h2 : ∀ᶠ u in 𝓝 (θ, 1 / 2),
        profile (g + 1) =ᶠ[𝓝 (Skein.ofCoords3 (S.place (S.unround (S.rim a b (j u)))))]
          fun _ => edge :=
      (Skein.ofCoords3.continuous.continuousAt.comp hc).eventually hflat.eventuallyEq_nhds
    filter_upwards [h1, h2, hP] with u hu1 hu2 hu3
    exact (collarCoord_flat hu1 hu2 (S.rounded_place_rim hann hab.le (j u))).2.2.trans hu3
  have hD' : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) P (θ, 1 / 2) D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hD.hasMFDerivAt
  have hcomp : (Manifold.lineOrientation.prod Manifold.lineOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) Canon.Skein.Torus.planeOrientation)
      (plane ∘ (S.annulus a b ∘ j)) (θ, 1 / 2) := by
    refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm
    exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos
      (_root_.Orientation.prod_singleton_orientation (R := ℝ)) rfl hD'.mfderiv hdet
  exact (Manifold.Orientation.PreservesAt.of_comp_right (j := j) (ψ := S.annulus a b) hj
    (Manifold.Orientation.PreservesAt.of_comp_left hπ hcomp (hπd _) hhd)
    (hsm.mdifferentiable (by simp) _) hjd :)

end SliceTurn

end DefectTQFT.HandlebodyModel

end
