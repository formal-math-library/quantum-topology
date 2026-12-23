import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.Framed.CellUnion
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.FrameHomotopy

/-!
# Families of curves as framed 2-bordisms

A family of curves in the time and the position, parametrised by the height and with a smooth
family of left inverses, gives a framed surface. Composed with a function of the height it gives
the 2-bordisms between the curves at two values of the parameter: if the family does not move
where the times leave an interval, these are inverse to each other, so the two framed 1-bordisms
are isomorphic.

## Main definitions

* `CobordismLow.Models.RetractedFamily`: families of retracted curves.
* `CobordismLow.Models.RetractedFamily.surface`: the surface they sweep out, framed.

## Main results

* `CobordismLow.Models.RetractedFamily.IsSupported.nonempty_iso`: the two ends are isomorphic.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow.Models

open FramedSurface

/-- A smooth family of curves in the time and the position with a smooth family of left
inverses. -/
structure RetractedFamily where
  /-- The curves, from the parameter of the family and that of the curve. -/
  param : ℝ × ℝ → ℝ × Ambient
  /-- The left inverses. -/
  coord : SurfaceSpace → ℝ
  contDiff_param : ContDiff ℝ ∞ param
  contDiff_coord : ContDiff ℝ ∞ coord
  coord_param : ∀ x, coord (x.1, param x) = x.2

namespace RetractedFamily

variable (F : RetractedFamily)

/-- The parametrisation of the surface swept out by the family. -/
def lift (x : ℝ × ℝ) : SurfaceSpace := (x.1, F.param x)

/-- The parameters of a point. -/
def plane (q : SurfaceSpace) : ℝ × ℝ := (q.1, F.coord q)

/-- The parametrisation is smooth. -/
theorem contDiff_lift : ContDiff ℝ ∞ F.lift :=
  contDiff_fst.prodMk F.contDiff_param

/-- The parameters are smooth. -/
theorem contDiff_plane : ContDiff ℝ ∞ F.plane :=
  contDiff_fst.prodMk F.contDiff_coord

/-- The parameters of a parametrised point. -/
@[simp]
theorem plane_lift (x : ℝ × ℝ) : F.plane (F.lift x) = x :=
  Prod.ext rfl (F.coord_param x)

/-- The parametrisation is differentiable. -/
theorem hasFDerivAt_lift (x : ℝ × ℝ) : HasFDerivAt F.lift (fderiv ℝ F.lift x) x :=
  (F.contDiff_lift.differentiable (by simp) x).hasFDerivAt

/-- The differential of the parametrisation is injective. -/
theorem injective_fderiv_lift (x : ℝ × ℝ) : Function.Injective (fderiv ℝ F.lift x) := by
  intro v w h
  have hc := ((F.contDiff_plane.differentiable (by simp)) (F.lift x)).hasFDerivAt.comp x
    (F.hasFDerivAt_lift x)
  have hid : HasFDerivAt (F.plane ∘ F.lift) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
    rw [show F.plane ∘ F.lift = id from funext F.plane_lift]
    exact hasFDerivAt_id x
  have he := hc.unique hid
  calc v = fderiv ℝ F.plane (F.lift x) (fderiv ℝ F.lift x v) :=
        (DFunLike.congr_fun he v).symm
    _ = w := by rw [h]; exact DFunLike.congr_fun he w

/-- The surface swept out. -/
def product : Set SurfaceSpace := {q | F.lift (F.plane q) = q}

/-- Parametrised points are swept out. -/
theorem lift_mem (x : ℝ × ℝ) : F.lift x ∈ F.product :=
  congrArg F.lift (F.plane_lift x)

/-- The differential of the parametrisation gives tangent frames. -/
theorem isTangentFrame_lift {x : ℝ × ℝ} {v : Fin 2 → ℝ × ℝ} (hv : LinearIndependent ℝ v) :
    IsTangentFrame F.product (F.lift x) fun i ↦ fderiv ℝ F.lift x (v i) :=
  IsTangentFrame.map (S := univ)
    ⟨trivial, hv, fun i ↦ Submodule.subset_span (by simp)⟩
    (F.hasFDerivAt_lift x).hasFDerivWithinAt (fun y _ ↦ F.lift_mem y)
    (F.injective_fderiv_lift x).injOn

/-- Arrays of coordinates in the parameters, transported to the surface, are smooth. -/
theorem contDiff_frame {A : SurfaceSpace → Fin 2 → ℝ × ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ fun q ↦ fun i ↦ fderiv ℝ F.lift (F.plane q) (A q i) :=
  contDiff_pi.2 fun i ↦ ((F.contDiff_lift.fderiv_right (m := ∞) le_rfl).comp F.contDiff_plane
    ).clm_apply (contDiff_pi.1 hA i)

open Classical in
/-- The surface swept out by a family, framed by the images of the vectors `A`. -/
def surface (A : ℝ × ℝ → Fin 2 → ℝ × ℝ) (hA : ContDiff ℝ ∞ A)
    (hLI : ∀ x, LinearIndependent ℝ (A x)) : FramedSurface where
  carrier := F.product
  frame q := if q ∈ F.product then fun i ↦ fderiv ℝ F.lift (F.plane q) (A (F.plane q) i) else 0
  isSubmanifold _ _ := ⟨{
    domain := univ
    source := univ
    param := fun v ↦ F.lift (v 0, v 1)
    coord := fun q ↦ ![q.1, F.coord q]
    isOpen_domain := isOpen_univ
    isOpen_source := isOpen_univ
    contDiffOn_param := (F.contDiff_lift.comp ((contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk
      (contDiff_apply ℝ ℝ (1 : Fin 2)))).contDiffOn
    contDiffOn_coord := (contDiff_pi.2 fun i ↦ by
      fin_cases i
      · exact contDiff_fst
      · exact F.contDiff_coord).contDiffOn
    param_mem := fun v _ ↦ ⟨F.lift_mem _, trivial⟩
    coord_mem := fun _ _ ↦ trivial
    coord_param := fun v _ ↦ by
      ext i
      fin_cases i
      · rfl
      · exact F.coord_param (v 0, v 1)
    param_coord := fun q hq ↦ hq.1 }, trivial⟩
  contDiffOn_frame :=
    (F.contDiff_frame (hA.comp F.contDiff_plane)).contDiffOn.congr fun q hq ↦ if_pos hq
  isTangentFrame q hq := by
    rw [if_pos hq]
    have h := F.isTangentFrame_lift (x := F.plane q) (hLI (F.plane q))
    rwa [show F.lift (F.plane q) = q from hq] at h
  frame_eq_zero q hq := if_neg hq

/-- The frame at a parametrised point. -/
theorem surface_frame_lift {A : ℝ × ℝ → Fin 2 → ℝ × ℝ} {hA : ContDiff ℝ ∞ A}
    {hLI : ∀ x, LinearIndependent ℝ (A x)} (x : ℝ × ℝ) :
    (F.surface A hA hLI).frame (F.lift x) = fun i ↦ fderiv ℝ F.lift x (A x i) :=
  (if_pos (F.lift_mem x)).trans (by rw [F.plane_lift])

/-- The constant family at a curve. -/
def ofCurve (C : RetractedCurve) : RetractedFamily where
  param x := C.param x.2
  coord q := C.coord q.2
  contDiff_param := C.contDiff_param.comp contDiff_snd
  contDiff_coord := C.contDiff_coord.comp contDiff_snd
  coord_param x := C.coord_param x.2

/-- The surface of a constant family is the product with the curve. -/
theorem surface_ofCurve (C : RetractedCurve) (A : ℝ → Fin 2 → ℝ × ℝ) (hA : ContDiff ℝ ∞ A)
    (hLI : ∀ r, LinearIndependent ℝ (A r)) :
    (ofCurve C).surface (fun x ↦ A x.2) (hA.comp contDiff_snd) (fun x ↦ hLI x.2) =
      curveSurface C A hA hLI := by
  have hc : (ofCurve C).product = C.product := Set.ext fun q ↦
    ⟨fun h ↦ congrArg Prod.snd (show (ofCurve C).lift _ = q from h), fun h ↦ Prod.ext rfl h⟩
  refine ext_of_eqOn hc fun q hq ↦ ?_
  rw [curveSurface_frame (hc ▸ hq)]
  refine (if_pos hq).trans (funext fun i ↦ ?_)
  have hd : HasFDerivAt (ofCurve C).lift ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv C.param (C.coord q.2))).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ))) (q.1, C.coord q.2) := by
    refine hasFDerivAt_fst.prodMk ?_
    exact ((C.contDiff_param.differentiable (by simp)) _).hasDerivAt.hasFDerivAt.comp
      (q.1, C.coord q.2) hasFDerivAt_snd
  rw [show (ofCurve C).plane q = (q.1, C.coord q.2) from rfl, hd.fderiv]
  rfl

variable (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)

/-- The family read at a function of the height. -/
def reparam : RetractedFamily where
  param x := F.param (τ x.1, x.2)
  coord q := F.coord (τ q.1, q.2)
  contDiff_param := F.contDiff_param.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  contDiff_coord := F.contDiff_coord.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)
  coord_param x := F.coord_param (τ x.1, x.2)

/-- The framed surface of the family read at a function of the height. -/
def track (A : ℝ × ℝ → Fin 2 → ℝ × ℝ) (hA : ContDiff ℝ ∞ A)
    (hLI : ∀ x, LinearIndependent ℝ (A x)) : FramedSurface :=
  (F.reparam τ hτ).surface (fun x ↦ A (τ x.1, x.2))
    (hA.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd)) fun _ ↦ hLI _

variable {A : ℝ × ℝ → Fin 2 → ℝ × ℝ} {hA : ContDiff ℝ ∞ A}
  {hLI : ∀ x, LinearIndependent ℝ (A x)}

/-- Moving a track up in height moves the function of the height. -/
theorem translate_track {c : ℝ} {υ : ℝ → ℝ} (hυ : ContDiff ℝ ∞ υ) (h : ∀ s, τ (s - c) = υ s) :
    (F.track τ hτ A hA hLI).translate c 0 = F.track υ hυ A hA hLI := by
  obtain rfl : (fun s ↦ τ (s - c)) = υ := funext h
  set G := F.reparam τ hτ
  set H := F.reparam (fun s ↦ τ (s - c)) hυ
  set v : SurfaceSpace := (c, ((0 : ℝ), (0 : Ambient)))
  have hlift : ∀ x : ℝ × ℝ, H.lift x = G.lift (x.1 - c, x.2) + v := fun x ↦ by
    simp [lift, G, H, reparam, v]
  have hcoord : ∀ q : SurfaceSpace, H.plane q = ((G.plane (q - v)).1 + c, (G.plane (q - v)).2) :=
    fun q ↦ by simp [plane, G, H, reparam, v, Prod.mk_zero_zero]
  have hc : {q | q - v ∈ G.product} = H.product := Set.ext fun q ↦ by
    show G.lift (G.plane (q - v)) = q - v ↔ H.lift (H.plane q) = q
    rw [hlift, hcoord]
    simp [eq_sub_iff_add_eq]
  refine ext_of_eqOn hc fun q hq ↦ ?_
  have hq' : q ∈ H.product := hc ▸ hq
  obtain ⟨x, rfl⟩ : ∃ x, H.lift x = q := ⟨_, hq'⟩
  change (F.track τ hτ A hA hLI).frame (H.lift x - v) =
    (F.track (fun s ↦ τ (s - c)) hυ A hA hLI).frame (H.lift x)
  unfold track
  rw [hlift, add_sub_cancel_right, surface_frame_lift, ← hlift, surface_frame_lift]
  funext i
  have hd : HasFDerivAt H.lift ((fderiv ℝ G.lift (x.1 - c, x.2)).comp
      (ContinuousLinearMap.id ℝ (ℝ × ℝ))) x := by
    rw [show H.lift = fun y ↦ G.lift (y.1 - c, y.2) + v from funext hlift]
    exact ((G.hasFDerivAt_lift _).comp x (((hasFDerivAt_id x).sub_const (c, (0 : ℝ))
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [Prod.ext_iff]))).add_const v
  rw [hd.fderiv]
  rfl

variable {lo hi a b : ℝ}

/-- The family does not move, with its framing, outside the parameters `[lo, hi]`, and over these
parameters its times lie in `[a, b]`. -/
structure IsSupported (A : ℝ × ℝ → Fin 2 → ℝ × ℝ) (lo hi a b : ℝ) : Prop where
  param_eq : ∀ σ r, r ∉ Icc lo hi → F.param (σ, r) = F.param (0, r)
  frame_eq : ∀ σ r, r ∉ Icc lo hi → A (σ, r) = A (0, r)
  time_mem : ∀ σ r, r ∈ Icc lo hi → (F.param (σ, r)).1 ∈ Icc a b

variable {F}

/-- Two tracks agree where their functions of the height agree and where the time is outside
`[a, b]`. -/
theorem IsSupported.agreeOn (h : F.IsSupported A lo hi a b) {τ υ : ℝ → ℝ} {hτ : ContDiff ℝ ∞ τ}
    {hυ : ContDiff ℝ ∞ υ} {V : Set ℝ} (hV : IsOpen V) (hV' : EqOn τ υ V) {U : Set SurfaceSpace}
    (hU : ∀ q ∈ U, q.1 ∈ V ∨ q.2.1 ∉ Icc a b) :
    AgreeOn U (F.track τ hτ A hA hLI) (F.track υ hυ A hA hLI) := by
  set G := F.reparam τ hτ
  set H := F.reparam υ hυ
  have near : ∀ x : ℝ × ℝ, x.1 ∈ V ∨ x.2 ∉ Icc lo hi →
      G.lift =ᶠ[𝓝 x] H.lift ∧ A (τ x.1, x.2) = A (υ x.1, x.2) := by
    rintro x (hx | hx)
    · refine ⟨?_, by rw [hV' hx]⟩
      filter_upwards [(hV.preimage continuous_fst).mem_nhds hx] with y hy
      simp [lift, G, H, reparam, hV' hy]
    · refine ⟨?_, (h.frame_eq _ _ hx).trans (h.frame_eq _ _ hx).symm⟩
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hx] with y hy
      show (y.1, F.param (τ y.1, y.2)) = (y.1, F.param (υ y.1, y.2))
      rw [h.param_eq _ _ hy, h.param_eq (υ y.1) _ hy]
  have key : ∀ q ∈ U, ∀ (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ), q ∈ (F.reparam θ hθ).product →
      q.1 ∈ V ∨ F.coord (θ q.1, q.2) ∉ Icc lo hi := fun q hq θ hθ hqθ ↦
    (hU q hq).imp_right fun ht hr ↦ ht (by
      have := h.time_mem (θ q.1) _ hr
      rwa [show F.param (θ q.1, F.coord (θ q.1, q.2)) = q.2 from congrArg Prod.snd hqθ] at this)
  refine agreeOn_of_eqOn (fun q hq ↦ ⟨fun hqG ↦ ?_, fun hqH ↦ ?_⟩) fun q hq hqG ↦ ?_
  · have e := (near (G.plane q) (key q hq τ hτ hqG)).1.eq_of_nhds
    rw [show G.lift (G.plane q) = q from hqG] at e
    exact e ▸ H.lift_mem _
  · have e := (near (H.plane q) (key q hq υ hυ hqH)).1.eq_of_nhds
    rw [show H.lift (H.plane q) = q from hqH] at e
    exact e.symm ▸ G.lift_mem _
  · obtain ⟨e, e'⟩ := near (G.plane q) (key q hq τ hτ hqG)
    have hq' : q = H.lift (G.plane q) := (show G.lift (G.plane q) = q from hqG).symm.trans
      e.eq_of_nhds
    show (G.surface _ _ _).frame q = (H.surface _ _ _).frame q
    conv_lhs => rw [show q = G.lift (G.plane q) from (hqG : G.lift _ = q).symm]
    conv_rhs => rw [hq']
    rw [surface_frame_lift, surface_frame_lift, e.fderiv_eq]
    exact funext fun i ↦ congrArg _ (congrFun e' i)

/-- Tracks of two functions of the height that agree far out are equivalent. -/
theorem IsSupported.isEquivalent (h : F.IsSupported A lo hi a b) {τ υ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hυ : ContDiff ℝ ∞ υ) {R : ℝ} (hR : ∀ s, R < |s| → τ s = υ s) :
    (F.track τ hτ A hA hLI).IsEquivalent (F.track υ hυ A hA hLI) := by
  set G := F.reparam τ hτ
  set H := F.reparam υ hυ
  have hR' : EqOn τ υ {s | R < |s|} := hR
  have out : ∀ q : SurfaceSpace, heightTime q ∉ Icc (-R) R ×ˢ Icc a b →
      R < |q.1| ∨ q.2.1 ∉ Icc a b := fun q hq ↦ by
    by_contra hc
    rw [not_or, not_lt, not_not] at hc
    exact hq ⟨abs_le.1 hc.1, hc.2⟩
  have same : ∀ (θ ζ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hζ : ContDiff ℝ ∞ ζ) (q : SurfaceSpace),
      q ∈ (F.reparam θ hθ).product → (θ q.1 = ζ q.1 ∨ q.2.1 ∉ Icc a b) →
      (F.reparam ζ hζ).lift ((F.reparam θ hθ).plane q) = q := by
    intro θ ζ hθ hζ q hq hout
    have hp : F.param (θ q.1, F.coord (θ q.1, q.2)) = q.2 :=
      congrArg Prod.snd (show (F.reparam θ hθ).lift _ = q from hq)
    rcases hout with he | ht
    · refine Prod.ext rfl ?_
      show F.param (ζ q.1, F.coord (θ q.1, q.2)) = q.2
      rwa [← he]
    have hr : F.coord (θ q.1, q.2) ∉ Icc lo hi := fun hr ↦ ht (hp ▸ h.time_mem _ _ hr)
    exact Prod.ext rfl ((h.param_eq _ _ hr).trans ((h.param_eq _ _ hr).symm.trans hp))
  refine ⟨Icc (-R) R ×ˢ Icc a b, isCompact_Icc.prod isCompact_Icc, H.lift ∘ G.plane,
    G.lift ∘ H.plane, ⟨fun q _ ↦ H.lift_mem _, fun q _ ↦ G.lift_mem _, ⟨fun q hq ↦ ?_,
      fun q hq ↦ ?_⟩⟩, ⟨(H.contDiff_lift.comp G.contDiff_plane).contDiffOn,
      (G.contDiff_lift.comp H.contDiff_plane).contDiffOn⟩, ⟨fun q hq hout ↦ ?_, fun q hq hout ↦ ?_⟩,
    fun θ q i ↦ fderiv ℝ H.lift (H.plane q)
      (A ((1 - θ) * τ q.1 + θ * υ q.1, (H.plane q).2) i),
    ⟨?_, fun θ ↦ ?_, fun θ q hq ↦ ?_, fun θ q hq hout ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · show G.lift (H.plane (H.lift (G.plane q))) = q
    rw [plane_lift]
    exact hq
  · show H.lift (G.plane (G.lift (H.plane q))) = q
    rw [plane_lift]
    exact hq
  · exact (same τ υ hτ hυ q hq ((out q hout).imp_left (fun hs ↦ hR' hs)))
  · exact (same υ τ hυ hτ q hq ((out q hout).imp_left (fun hs ↦ (hR' hs).symm)))
  · have hz : Continuous fun x : ℝ × SurfaceSpace ↦
        (((1 - x.1) * τ x.2.1 + x.1 * υ x.2.1, (H.plane x.2).2) : ℝ × ℝ) := by
      have := hτ.continuous
      exact ((((continuous_const.sub continuous_fst).mul
          (this.comp (continuous_fst.comp continuous_snd))).add
        (continuous_fst.mul (hυ.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
          ((continuous_snd.comp H.contDiff_plane.continuous).comp continuous_snd))
    refine (continuous_pi fun i ↦ ?_).continuousOn
    exact (((H.contDiff_lift.continuous_fderiv (by simp)).comp
      (H.contDiff_plane.continuous.comp continuous_snd)).clm_apply
      ((continuous_pi_iff.1 (hA.continuous.comp hz)) i))
  · exact (H.contDiff_frame (hA.comp (((contDiff_const.mul (hτ.comp contDiff_fst)).add
      (contDiff_const.mul (hυ.comp contDiff_fst))).prodMk H.contDiff_plane.snd))).contDiffOn
  · have e := H.isTangentFrame_lift (x := H.plane q)
      (hLI ((1 - θ) * τ q.1 + θ * υ q.1, (H.plane q).2))
    rwa [show H.lift (H.plane q) = q from hq] at e
  · refine Eq.trans ?_ (if_pos hq).symm
    funext i
    rcases out q hout with hs | ht
    · show fderiv ℝ H.lift (H.plane q) (A (_, (H.plane q).2) i) = _
      rw [hR' hs, show (1 - θ) * υ q.1 + θ * υ q.1 = υ q.1 by ring]
      rfl
    · have hr : (H.plane q).2 ∉ Icc lo hi := fun hr ↦ ht (by
        have := h.time_mem (υ q.1) _ hr
        rwa [show F.param (υ q.1, (H.plane q).2) = q.2 from
          congrArg Prod.snd (show H.lift (H.plane q) = q from hq)] at this)
      show fderiv ℝ H.lift (H.plane q) (A (_, (H.plane q).2) i) = _
      rw [h.frame_eq _ _ hr]
      exact congrArg _ (congrFun (h.frame_eq (υ q.1) _ hr).symm i)
  · funext i
    have hd : DifferentiableAt ℝ (H.lift ∘ G.plane) (G.lift (H.plane q)) :=
      ((H.contDiff_lift.comp G.contDiff_plane).differentiable (by simp)) _
    have hc : HasFDerivAt (H.lift ∘ G.plane ∘ G.lift) (fderiv ℝ H.lift (H.plane q))
        (H.plane q) := by
      rw [show G.plane ∘ G.lift = id from funext G.plane_lift]
      exact H.hasFDerivAt_lift _
    have hc' := hd.hasFDerivAt.comp (H.plane q) (G.hasFDerivAt_lift _)
    show _ = fderivWithin ℝ (H.lift ∘ G.plane) _ (G.lift (H.plane q))
      ((G.surface _ _ _).frame (G.lift (H.plane q)) i)
    rw [surface_frame_lift]
    refine Eq.trans ?_ (fderivWithin_apply_of_mem_span (s := G.product)
      hd.hasFDerivAt.hasFDerivWithinAt ((G.isTangentFrame_lift (hLI _)).2.2 i)).symm
    show fderiv ℝ H.lift (H.plane q) (A ((1 - 0) * τ q.1 + 0 * υ q.1, (H.plane q).2) i) = _
    rw [show fderiv ℝ H.lift (H.plane q) = _ from hc.unique hc']
    simp [plane]
  · refine Eq.trans (funext fun i ↦ ?_) (if_pos hq).symm
    simp [plane]
    rfl

variable {X Y : FramedPoints}

/-- The tracks meet compact sets of heights and times in compact sets. -/
theorem IsSupported.isCompact_track_inter (h : F.IsSupported A lo hi a b) {M : X ⟶ Y}
    (hM : (FramedBordism.toSurface M) = F.track (fun _ ↦ 0) contDiff_const A hA hLI) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    IsCompact ((F.track τ hτ A hA hLI).carrier ∩ heightTime ⁻¹' K) := by
  set G := F.reparam τ hτ
  refine (((hK.image continuous_fst).prod (isCompact_Icc (a := lo) (b := hi))).image
    G.contDiff_lift.continuous |>.union
    (FramedBordism.isCompact_inter M hK)).of_isClosed_subset
    ((isClosed_eq (G.contDiff_lift.continuous.comp G.contDiff_plane.continuous)
      continuous_id).inter (hK.isClosed.preimage continuous_heightTime)) ?_
  rintro q ⟨hq, hqK⟩
  by_cases hr : (G.plane q).2 ∈ Icc lo hi
  · exact .inl ⟨G.plane q, ⟨⟨_, hqK, rfl⟩, hr⟩, hq⟩
  · refine .inr ⟨?_, hqK⟩
    have e : (F.reparam (fun _ ↦ (0 : ℝ)) contDiff_const).lift (G.plane q) = q :=
      Prod.ext rfl ((h.param_eq _ _ hr).symm.trans
        (congrArg Prod.snd (show G.lift (G.plane q) = q from hq)))
    rw [hM]
    exact e ▸ RetractedFamily.lift_mem _ _

/-- The track of a function of the height as a 2-bordism, given its bottom and its top. -/
def IsSupported.twoBordism (h : F.IsSupported A lo hi a b) (ha : 0 < a) {M P Q : X ⟶ Y}
    (hM : (FramedBordism.toSurface M) = F.track (fun _ ↦ 0) contDiff_const A hA hLI)
    (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hP : AgreeOn (belowHeight 0) (F.track τ hτ A hA hLI) (FramedBordism.toSurface P))
    (hQ : AgreeOn (aboveHeight 4) (F.track τ hτ A hA hLI) (FramedBordism.toSurface Q)) :
    FramedTwoBordism P Q where
  toSurface := F.track τ hτ A hA hLI
  isCompact_inter := h.isCompact_track_inter hM hτ
  exists_bottom := ⟨0, hP⟩
  exists_top := ⟨4, hQ⟩
  exists_left := by
    obtain ⟨δ, hδ, hX, -⟩ := FramedBordism.exists_collar M
    refine ⟨min δ a, lt_min hδ ha, (h.agreeOn (υ := fun _ ↦ (0 : ℝ)) (hυ := contDiff_const)
      (V := ∅) isOpen_empty (eqOn_empty _ _) fun q hq ↦ .inr fun ht ↦ ?_).trans
        (hM ▸ hX.mono fun q hq ↦ ?_)⟩
    · exact absurd (lt_of_lt_of_le (show q.2.1 < min δ a from hq) (min_le_right _ _)) ht.1.not_gt
    · exact lt_of_lt_of_le (show q.2.1 < min δ a from hq) (min_le_left _ _)
  exists_right := by
    obtain ⟨δ, hδ, -, hY⟩ := FramedBordism.exists_collar M
    refine ⟨max b (FramedBordism.length M), (h.agreeOn (υ := fun _ ↦ (0 : ℝ))
      (hυ := contDiff_const) (V := ∅) isOpen_empty (eqOn_empty _ _) fun q hq ↦ .inr fun ht ↦
        ?_).trans (hM ▸ hY.mono fun q hq ↦ ?_)⟩
    · exact absurd (lt_of_le_of_lt (le_max_left _ _) hq) ht.2.not_gt
    · exact lt_trans (sub_lt_self _ hδ) (lt_of_le_of_lt (le_max_right _ _) hq)

/-- The 1-bordisms at the values zero and one of a supported family are isomorphic. -/
theorem IsSupported.nonempty_iso (h : F.IsSupported A lo hi a b) (ha : 0 < a) {M N : X ⟶ Y}
    (hM : (FramedBordism.toSurface M) = F.track (fun _ ↦ 0) contDiff_const A hA hLI)
    (hN : (FramedBordism.toSurface N) = F.track (fun _ ↦ 1) contDiff_const A hA hLI) :
    Nonempty (M ≅ N) := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ0 : ∀ s, s ≤ 0 → σ s = 0 := fun s ↦ Real.smoothTransition.zero_of_nonpos
  have hσ1 : ∀ s, 1 ≤ s → σ s = 1 := fun s ↦ Real.smoothTransition.one_of_one_le
  have hbot : ∀ {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (c : ℝ), (∀ s ≤ 0, τ s = c) →
      AgreeOn (belowHeight 0) (F.track τ hτ A hA hLI)
        (F.track (fun _ ↦ c) contDiff_const A hA hLI) := fun hτ c hc ↦
    h.agreeOn isOpen_Iio (fun s (hs : s < 0) ↦ hc s hs.le) fun q hq ↦ .inl hq
  have htop : ∀ {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (c : ℝ), (∀ s, 4 ≤ s → τ s = c) →
      AgreeOn (aboveHeight 4) (F.track τ hτ A hA hLI)
        (F.track (fun _ ↦ c) contDiff_const A hA hLI) := fun hτ c hc ↦
    h.agreeOn isOpen_Ioi (fun s (hs : 4 < s) ↦ hc s hs.le) fun q hq ↦ .inl hq
  let mk {P Q : X ⟶ Y} := h.twoBordism ha hM (P := P) (Q := Q)
  have hρ : ContDiff ℝ ∞ fun s ↦ 1 - σ s := contDiff_const.sub hσ
  have hσ3 : ContDiff ℝ ∞ fun s : ℝ ↦ σ (s - 3) := hσ.comp (contDiff_id.sub contDiff_const)
  have hρ3 : ContDiff ℝ ∞ fun s : ℝ ↦ 1 - σ (s - 3) := contDiff_const.sub hσ3
  let u : ℝ → ℝ := fun s ↦ σ s * (1 - σ (s - 3))
  have hu : ContDiff ℝ ∞ u := hσ.mul hρ3
  have hv : ContDiff ℝ ∞ fun s ↦ 1 - u s := contDiff_const.sub hu
  have hu0 : ∀ s, (s ≤ 0 ∨ 4 ≤ s) → u s = 0 := fun s hs ↦ by
    rcases hs with hs | hs
    · simp [u, hσ0 s hs]
    · simp [u, hσ1 (s - 3) (by linarith)]
  let S : FramedTwoBordism M N := mk σ hσ (hM ▸ hbot hσ 0 hσ0)
    (hN ▸ htop hσ 1 fun s hs ↦ hσ1 s (by linarith))
  let T : FramedTwoBordism N M := mk _ hρ (hN ▸ hbot hρ 1 fun s hs ↦ by simp [hσ0 s hs])
    (hM ▸ htop hρ 0 fun s hs ↦ by simp [hσ1 s (by linarith)])
  let U : FramedTwoBordism M M := mk u hu (hM ▸ hbot hu 0 fun s hs ↦ hu0 s (.inl hs))
    (hM ▸ htop hu 0 fun s hs ↦ hu0 s (.inr hs))
  let V : FramedTwoBordism N N := mk _ hv (hN ▸ hbot hv 1 fun s hs ↦ by simp [hu0 s (.inl hs)])
    (hN ▸ htop hv 1 fun s hs ↦ by simp [hu0 s (.inr hs)])
  have hmid : ∀ s : ℝ, 1 < s → σ s = 1 := fun s hs ↦ hσ1 _ hs.le
  have hmid' : ∀ s : ℝ, s < 3 → σ (s - 3) = 0 := fun s hs ↦ hσ0 _ (by linarith)
  have hS : S.toSurface.translate 3 0 = F.track _ hσ3 A hA hLI :=
    F.translate_track σ hσ hσ3 fun _ ↦ rfl
  have hT : T.toSurface.translate 3 0 = F.track _ hρ3 A hA hLI :=
    F.translate_track _ hρ hρ3 fun _ ↦ rfl
  refine ⟨⟨FramedTwoCell.mk S, FramedTwoCell.mk T,
    (FramedTwoCell.vcomp_mk (U := U) ⟨3, 1, 3, by norm_num, ?_, ?_, ?_, ?_⟩).trans
      (FramedTwoCell.mk_eq_mk_iff.2 ?_),
    (FramedTwoCell.vcomp_mk (U := V) ⟨3, 1, 3, by norm_num, ?_, ?_, ?_, ?_⟩).trans
      (FramedTwoCell.mk_eq_mk_iff.2 ?_)⟩⟩
  · rw [hN]
    exact h.agreeOn isOpen_Ioi hmid fun q hq ↦ .inl hq
  · rw [hT, hN]
    exact h.agreeOn isOpen_Iio (fun s hs ↦ by simp [hmid' s hs]) fun q hq ↦ .inl hq
  · exact h.agreeOn (hA := hA) (hLI := hLI) isOpen_Iio (fun s hs ↦ by simp [u, hmid' s hs])
      fun q hq ↦ .inl hq
  · rw [hT]
    exact h.agreeOn isOpen_Ioi (fun s hs ↦ by simp [u, hmid s hs]) fun q hq ↦ .inl hq
  · show (F.track u hu A hA hLI).IsEquivalent (FramedBordism.toSurface M)
    rw [hM]
    exact h.isEquivalent hu contDiff_const (R := 4) fun s hs ↦
      hu0 s ((lt_abs.1 hs).symm.imp (fun e ↦ by linarith) le_of_lt)
  · rw [hM]
    exact h.agreeOn isOpen_Ioi (fun s hs ↦ by simp [hmid s hs]) fun q hq ↦ .inl hq
  · rw [hS, hM]
    exact h.agreeOn isOpen_Iio hmid' fun q hq ↦ .inl hq
  · exact h.agreeOn (hA := hA) (hLI := hLI) isOpen_Iio (fun s hs ↦ by simp [u, hmid' s hs])
      fun q hq ↦ .inl hq
  · rw [hS]
    exact h.agreeOn isOpen_Ioi (fun s hs ↦ by simp [u, hmid s hs]) fun q hq ↦ .inl hq
  · show (F.track _ hv A hA hLI).IsEquivalent (FramedBordism.toSurface N)
    rw [hN]
    exact h.isEquivalent hv contDiff_const (R := 4) fun s hs ↦ by
      simp [hu0 s ((lt_abs.1 hs).symm.imp (fun e ↦ by linarith) le_of_lt)]

end RetractedFamily

end CobordismLow.Models
