/-
Maps of the plane read on the two sheets of the surface of the rounded handlebody.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.Region
import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ModelOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SelfIntersectionSign
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# The two sheets

A point of the disc with holes has a point of the surface above and one below, the same exactly
on the boundary circles.  A map of the plane with invertible derivative into the flat part, read
on a sheet, is a local diffeomorphism; it keeps the orientation above if its Jacobian is positive
and below if it is negative.

## Main results

* `FieldTheoryResults.Orbifold.lift_eq_lift_iff`: the fibres of the two sheets.
* `FieldTheoryResults.Orbifold.isLocalDiffeomorphAt_lift_comp`, `preservesAt_lift_comp`: germs on a sheet.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.HandlebodyProfile (profile rounded factor edge Surface)
open Canon.StandardSurface (lift plane InRegion incl_lift halfTurn leftOrientation sign)
open Canon.RegularFunction (incl)
open Manifold.WhitneyPlane (planeOrientation oPlane)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {c c' : Bool} {u u' : ℝ × ℝ}

/-- The profile over a point of the plane, in the coordinates of space. -/
theorem planeProfile_eq (g : ℕ) (u : ℝ × ℝ) : planeProfile g u = profile g !₂[u.1, u.2, 0] :=
  Canon.HandlebodyProfile.profile_congr (by simp [Skein.ofCoords3]) (by simp [Skein.ofCoords3])

/-- The profile depends continuously on the point of the plane. -/
theorem continuous_planeProfile (g : ℕ) : Continuous (planeProfile g) :=
  (Canon.HandlebodyProfile.contDiff_profile g).continuous.comp (by fun_prop)

/-- The disc with holes is where the profile is not negative. -/
theorem inRegion_of_nonneg (hu : 0 ≤ planeProfile g u) : InRegion g u :=
  Canon.HandlebodyProfile.factor_nonneg (planeProfile_eq g u ▸ hu)

/-- The coordinates of a point of a sheet. -/
theorem incl_sheet (hu : 0 ≤ planeProfile g u) :
    incl (lift g c u) = !₂[u.1, u.2, sign c * √(planeProfile g u)] := by
  rw [incl_lift c (inRegion_of_nonneg hu), planeProfile_eq]

/-- A point of a sheet lies over its point of the plane. -/
theorem plane_sheet (hu : 0 ≤ planeProfile g u) : plane (lift g c u) = u := by
  simp [plane, incl_sheet hu]

/-- **The fibres of the two sheets**: they meet over the boundary circles only. -/
theorem lift_eq_lift_iff (hu : 0 ≤ planeProfile g u) (hu' : 0 ≤ planeProfile g u') :
    lift g c u = lift g c' u' ↔ u = u' ∧ (c = c' ∨ planeProfile g u = 0) := by
  constructor
  · intro e
    obtain rfl : u = u' := by rw [← plane_sheet (c := c) hu, e, plane_sheet hu']
    refine ⟨rfl, or_iff_not_imp_left.2 fun hc => ?_⟩
    have h2 := congrArg (fun p => incl p 2) e
    simp only [incl_sheet hu] at h2
    have hs : √(planeProfile g u) = 0 := by
      cases c <;> cases c' <;> simp [sign] at hc h2 <;> linarith
    exact le_antisymm (Real.sqrt_eq_zero'.1 hs) hu
  · rintro ⟨rfl, rfl | h0⟩
    · rfl
    · exact Canon.RegularFunction.isEmbedding_incl.injective
        (by simp [incl_sheet hu, h0])

/-- Turning the plane over keeps the profile. -/
theorem planeProfile_flip (g : ℕ) (u : ℝ × ℝ) : planeProfile g (u.1, -u.2) = planeProfile g u := by
  rw [planeProfile_eq, planeProfile_eq, profile, profile]
  refine congrArg (edge - ·) (Finset.sum_congr rfl fun k _ => ?_)
  cases k <;> simp [factor]

/-- The lower sheet is the upper one after the half turn. -/
theorem lift_false_eq (hu : 0 ≤ planeProfile g u) :
    lift g false u = halfTurn g (lift g true (u.1, -u.2)) := by
  refine Canon.RegularFunction.isEmbedding_incl.injective ?_
  rw [Canon.StandardSurface.incl_halfTurn, incl_sheet hu,
    incl_sheet (by rwa [planeProfile_flip])]
  simp [Canon.StandardSurface.axisTurn_apply, planeProfile_flip, sign]

/-- Over the open disc with holes a sheet is smooth. -/
theorem contMDiffAt_sheet (hu : 0 < planeProfile g u) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (lift g c) u := by
  let S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[v.1, v.2, sign c * √(planeProfile g v)]
  have hp : ContDiff ℝ ∞ (planeProfile g) :=
    (Canon.HandlebodyProfile.contDiff_profile g).comp
      (Skein.ofCoords3.contDiff.comp (by fun_prop))
  have hS : ContDiffAt ℝ ∞ S u := by
    have hsq : ContDiffAt ℝ ∞ (fun v => √(planeProfile g v)) u :=
      hp.contDiffAt.sqrt hu.ne'
    refine contDiffAt_piLp _ |>.2 fun i => ?_
    fin_cases i
    · simpa [S] using contDiffAt_fst
    · simpa [S] using contDiffAt_snd
    · simpa [S] using contDiffAt_const.mul hsq
  have hev : incl ∘ lift g c =ᶠ[𝓝 u] S := by
    filter_upwards [(continuous_planeProfile g).continuousAt.eventually (eventually_gt_nhds hu)]
      with v hv using incl_sheet hv.le
  rw [contMDiffAt_iff_target]
  refine ⟨Canon.RegularFunction.isEmbedding_incl.isInducing.continuousAt_iff.2
    (hS.continuousAt.congr hev.symm), ?_⟩
  refine (((Canon.RegularFunction.proj (lift g c u)).contDiff.contDiffAt.comp u
    hS).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hev] with v hv
  exact congrArg (Canon.RegularFunction.proj (lift g c u)) hv

/-- Over the flat part the projection of the upper sheet is positive. -/
theorem preservesAt_plane_upper {p : Surface g} (hp : 0 < incl p 2)
    (hflat : ∀ᶠ v in 𝓝 (plane p), planeProfile g v = edge) :
    (leftOrientation g).PreservesAt oPlane plane p := by
  rw [oPlane, leftOrientation, Manifold.Orientation.preservesAt_iff_other]
  refine Canon.StandardSurface.preservesOrientationAt_plane hp ?_
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1) := by fun_prop
  filter_upwards [(hc.tendsto (incl p)).eventually hflat] with x hx
  rw [planeProfile_eq] at hx
  exact (Canon.HandlebodyProfile.profile_congr (by simp) (by simp)).trans hx

/-- The half turn keeps the orientation. -/
theorem preservesAt_halfTurn (p : Surface g) :
    (leftOrientation g).PreservesAt (leftOrientation g) (halfTurn g) p := by
  rw [leftOrientation, Manifold.Orientation.preservesAt_iff_other]
  exact Canon.StandardSurface.isOrientationPreserving_halfTurn _ p

variable {f : ℝ × ℝ → ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} {z : ℝ × ℝ}

/-- A map into the flat part read on a sheet is smooth. -/
theorem eventually_contMDiffAt_lift_comp (c : Bool) (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hflat : ∀ᶠ v in 𝓝 (f z), planeProfile g v = edge) :
    ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (lift g c ∘ f) y := by
  filter_upwards [hf, hf.self_of_nhds.continuousAt.eventually hflat] with y hy hy'
  exact (contMDiffAt_sheet (hy' ▸ Canon.HandlebodyProfile.edge_pos)).comp y hy.contMDiffAt

/-- A map into the flat part read on the upper sheet, by the sign of its Jacobian. -/
theorem preservesAt_upper_comp (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (hD : HasFDerivAt f D z)
    (hflat : ∀ᶠ v in 𝓝 (f z), planeProfile g v = edge) (s : Bool)
    (hs : 0 < (bif s then 1 else -1) * LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) :
    (if s then oPlane else -oPlane).PreservesAt (leftOrientation g) (lift g true ∘ f) z := by
  have h0 : 0 < planeProfile g (f z) := hflat.self_of_nhds ▸ Canon.HandlebodyProfile.edge_pos
  have hd := (eventually_contMDiffAt_lift_comp true hf hflat).self_of_nhds.mdifferentiableAt
    (by simp)
  have hp : 0 < incl (lift g true (f z)) 2 := by
    simp [incl_sheet h0.le, sign, Real.sqrt_pos.2 h0]
  have hπ : (leftOrientation g).PreservesAt oPlane plane ((lift g true ∘ f) z) :=
    preservesAt_plane_upper hp (by rwa [comp_apply, plane_sheet h0.le])
  have hev : f =ᶠ[𝓝 z] plane ∘ (lift g true ∘ f) := by
    filter_upwards [hD.continuousAt.eventually hflat] with y hy
    exact (plane_sheet (hy ▸ Canon.HandlebodyProfile.edge_pos.le)).symm
  have hpd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) plane ((lift g true ∘ f) z) :=
    Canon.StandardSurface.contMDiff_plane.mdifferentiableAt (by simp)
  cases s with
  | true =>
    simp only [cond_true, one_mul] at hs
    refine Manifold.Orientation.PreservesAt.of_comp_left hπ ?_ hpd hd
    exact (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (o := oPlane) (o₂ := oPlane) rfl rfl
      hD.hasMFDerivAt.mfderiv hs).congr_of_eventuallyEq hev
  | false =>
    simp only [cond_false, neg_one_mul, neg_pos] at hs
    rw [if_neg Bool.false_ne_true, Manifold.Orientation.preservesAt_neg_left_iff]
    refine Manifold.Orientation.PreservesAt.of_comp_left hπ.neg ?_ hpd hd
    exact (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg (o := oPlane) (o₂ := oPlane) rfl
      rfl hD.hasMFDerivAt.mfderiv hs).congr_of_eventuallyEq hev

/-- **A map into the flat part read on a sheet**: above it keeps the orientation if its Jacobian
is positive, below if it is negative. -/
theorem preservesAt_lift_comp (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) (hD : HasFDerivAt f D z)
    (hflat : ∀ᶠ v in 𝓝 (f z), planeProfile g v = edge) (s : Bool)
    (hs : 0 < (bif s then 1 else -1) * LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (c : Bool) :
    (if s == c then oPlane else -oPlane).PreservesAt (leftOrientation g) (lift g c ∘ f) z := by
  cases c with
  | true => simpa using preservesAt_upper_comp hf hD hflat s hs
  | false =>
    let R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hR : LinearMap.det (R : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = -1 := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [R, LinearMap.toMatrix_apply]
    have hRf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (R ∘ f) y :=
      hf.mono fun y hy => R.contDiff.contDiffAt.comp y hy
    have hRflat : ∀ᶠ v in 𝓝 (R (f z)), planeProfile g v = edge := by
      have hc : Tendsto R (𝓝 (R (f z))) (𝓝 (f z)) := by
        simpa [R] using R.continuous.tendsto (R (f z))
      filter_upwards [hc.eventually hflat] with v hv
      rw [← planeProfile_flip]
      simpa [R] using hv
    have hup := preservesAt_upper_comp hRf (R.hasFDerivAt.comp z hD) hRflat (!s) (by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hR]
      cases s <;> simp at hs ⊢ <;> linarith)
    have hd := (eventually_contMDiffAt_lift_comp true hRf hRflat).self_of_nhds.mdifferentiableAt
      (by simp)
    have hcomp := Manifold.Orientation.PreservesAt.comp (preservesAt_halfTurn _) hup
      (Canon.StandardSurface.contMDiff_halfTurn.mdifferentiableAt (by simp)) hd
    have hev : lift g false ∘ f =ᶠ[𝓝 z] halfTurn g ∘ (lift g true ∘ (R ∘ f)) := by
      filter_upwards [hD.continuousAt.eventually hflat] with y hy
      simp [R, lift_false_eq (hy ▸ Canon.HandlebodyProfile.edge_pos.le)]
    cases s <;> exact hcomp.congr_of_eventuallyEq hev.symm

/-- **A map into the flat part with invertible derivative, read on a sheet, is a local
diffeomorphism.** -/
theorem isLocalDiffeomorphAt_lift_comp (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hD : HasFDerivAt f D z) (hflat : ∀ᶠ v in 𝓝 (f z), planeProfile g v = edge) (s : Bool)
    (hs : 0 < (bif s then 1 else -1) * LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) (c : Bool) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (lift g c ∘ f) z := by
  obtain ⟨A, hA, -⟩ := preservesAt_lift_comp hf hD hflat s hs c
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_contMDiffAt_lift_comp c hf hflat) ?_
  rw [← funext hA]
  exact A.bijective

end FieldTheoryResults.Orbifold

end
