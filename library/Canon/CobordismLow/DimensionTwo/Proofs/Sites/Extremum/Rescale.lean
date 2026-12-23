import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.ExtremumPoint

/-!
# Small scales at a critical point of a function on an open part of the plane

Let a family of functions of the plane be defined and smooth along fibres on an open set, star
shaped about the origin, with a critical point there of definite second derivative.  The rescaled
functions, blended with the second order term outside a disc, tend to that term as the scale goes to
zero.  So the scales below which all of them are definite and exceed a given bound on the circle
are an open interval, and at such a scale the family extends from a disc to definite functions of
the whole plane.

## Main definitions

* `CobordismLow.Sites.blendScale`: the rescaled functions, blended with the second order term.
* `CobordismLow.Sites.IsSmallScale`, `CobordismLow.Sites.AllowsScale`: the scales.
* `CobordismLow.Sites.scaleExtension`: the extension from a disc to the plane.

## Main results

* `CobordismLow.Sites.IsCriticalFamily.isOpen_allowsScale`, `exists_allowsScale`: the allowed
  scales.
* `CobordismLow.Sites.IsCriticalFamily.isSmoothAlongFibres_scaleExtension`, `scaleExtension_eq`,
  `scaleExtension_definite`, `lt_scaleExtension`: the extension.
-/

open Set Filter Function Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo (zoom zoom_zero isSmoothAlongFibres_zoom_of_mem sq_mul_zoom_of_mem)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]
  {f : E × P → ℝ} {D : Set (E × P)}

/-- The second derivative of a rescaling of a family smooth along fibres. -/
theorem fibreDeriv_fibreDeriv_rescale {Q : Type*} [TopologicalSpace Q] {g : E × Q → ℝ}
    (hg : IsSmoothAlongFibres g univ) (c a : ℝ) (y : E) (p : Q) (v w : E) :
    fderiv ℝ (fderiv ℝ fun z ↦ c * g (a • z, p)) y v w =
      c * a ^ 2 * fibreDeriv (fibreDeriv g) (a • y, p) v w := by
  have ha : ∀ z : E, HasFDerivAt (fun z : E ↦ a • z) (a • ContinuousLinearMap.id ℝ E) z :=
    fun z ↦ (hasFDerivAt_id z).const_smul a
  have h₁ : fderiv ℝ (fun z ↦ c * g (a • z, p)) = fun z ↦ (c * a) • fibreDeriv g (a • z, p) :=
    funext fun z ↦ by
      refine ((HasFDerivAt.comp (g := fun e ↦ g (e, p)) z
        (hg.hasFDerivAt (q := (a • z, p)) trivial) (ha z)).const_mul c).fderiv.trans ?_
      ext x
      simp [mul_assoc]
  have h₂ := (HasFDerivAt.comp (g := fun e ↦ fibreDeriv g (e, p)) y
    ((hg.fibreDeriv isOpen_univ).hasFDerivAt (q := (a • y, p)) trivial) (ha y)).const_smul (c * a)
  rw [h₁, show fderiv ℝ (fun z ↦ (c * a) • fibreDeriv g (a • z, p)) y = _ from h₂.fderiv]
  simp
  ring

/-- The second derivative of a rescaled function. -/
theorem fibreDeriv_fibreDeriv_zoom (hf : IsSmoothAlongFibres f univ) {p : P}
    (h₀ : fibreDeriv f (0, p) = 0) (y : E) (s : ℝ) (v : E) :
    fibreDeriv (fibreDeriv (zoom f)) (y, p, s) v v =
      fibreDeriv (fibreDeriv f) (s • y, p) v v := by
  rcases eq_or_ne s 0 with rfl | hs
  · show fderiv ℝ (fun e ↦ fibreDeriv (zoom f) (e, p, (0 : ℝ))) y v v = _
    rw [funext fun e ↦ DimensionTwo.fibreDeriv_zoom_zero hf (p := p) e,
      (fibreDeriv (fibreDeriv f) (0, p)).fderiv, zero_smul]
  · show fderiv ℝ (fun e ↦ fibreDeriv (zoom f) (e, p, s)) y v v = _
    rw [funext fun e ↦ DimensionTwo.fibreDeriv_zoom_of_ne hf h₀ e hs]
    have h := ((HasFDerivAt.comp (g := fun e ↦ fibreDeriv f (e, p)) y
      ((hf.fibreDeriv isOpen_univ).hasFDerivAt (q := (s • y, p)) trivial)
      ((hasFDerivAt_id y).const_smul s)).const_smul s⁻¹).fderiv
    rw [show fderiv ℝ (fun e ↦ s⁻¹ • fibreDeriv f (s • e, p)) y = _ from h]
    simp [hs]

section Plane

variable {ε : ℝ} {f : (Fin 2 → ℝ) × P → ℝ} {D : Set ((Fin 2 → ℝ) × P)} {S : P → ℝ}

/-- A cut-off of the plane, one on the unit disc and supported in the disc of radius two. -/
def planeBump : ContDiffBump (0 : Fin 2 → ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

variable (f) in
/-- The rescaled functions, blended with the second order term outside the unit disc. -/
def blendScale (q : (Fin 2 → ℝ) × (P × ℝ)) : ℝ :=
  zoom f (q.1, q.2.1, 0) + planeBump q.1 * (zoom f q - zoom f (q.1, q.2.1, 0))

variable (ε f D S) in
/-- A scale at which the blended function is definite and above the bound on the unit circle. -/
structure IsSmallScale (p : P) (r : ℝ) : Prop where
  /-- The disc of twice the scale is in the domain. -/
  mem : ∀ w ∈ closedBall (0 : Fin 2 → ℝ) 2, (r • w, p) ∈ D
  /-- The blended function is definite. -/
  definite : ∀ w v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv (blendScale f)) (w, p, r) v v
  /-- It is above the bound on the circle. -/
  lt : ∀ w ∈ sphere (0 : Fin 2 → ℝ) 1, r * S p < ε * blendScale f (w, p, r)

variable (ε f D S) in
/-- The scales all smaller scales of which are small. -/
def AllowsScale (p : P) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ < 1 ∧ ∀ r ∈ Icc (0 : ℝ) ρ, IsSmallScale ε f D S p r

/-- The conditions on the family: smooth on an open star-shaped set about the origin. -/
structure IsCriticalFamily (ε : ℝ) (f : (Fin 2 → ℝ) × P → ℝ) (D : Set ((Fin 2 → ℝ) × P)) :
    Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- It is star-shaped about the origin. -/
  star : ∀ q ∈ D, ∀ u ∈ Icc (0 : ℝ) 1, (u • q.1, q.2) ∈ D
  /-- It contains the origin. -/
  zero_mem : ∀ p, ((0 : Fin 2 → ℝ), p) ∈ D
  /-- The family is smooth along fibres. -/
  smooth : IsSmoothAlongFibres f D
  /-- It vanishes at the origin. -/
  apply_zero : ∀ p, f (0, p) = 0
  /-- The origin is critical. -/
  critical : ∀ p, fibreDeriv f (0, p) = 0
  /-- The second derivative there is definite. -/
  definite : ∀ p v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv f) (0, p) v v

variable (h : IsCriticalFamily ε f D)
include h

/-- The parameters at which the disc of twice a scale is in the domain form an open set. -/
theorem IsCriticalFamily.isOpen_mem :
    IsOpen {z : P × ℝ | ∀ w ∈ closedBall (0 : Fin 2 → ℝ) 2, (z.2 • w, z.1) ∈ D} :=
  isOpen_iff_mem_nhds.2 fun z hz ↦
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w hw ↦ by
      have hc : Continuous fun x : (P × ℝ) × (Fin 2 → ℝ) ↦ (x.1.2 • x.2, x.1.1) := by fun_prop
      exact (hc.continuousAt (x := (z, w))).eventually_mem (h.isOpen.mem_nhds (hz w hw))

/-- The blended functions are smooth along fibres there. -/
theorem IsCriticalFamily.isSmoothAlongFibres_blendScale :
    IsSmoothAlongFibres (blendScale f)
      (univ ×ˢ {z : P × ℝ | ∀ w ∈ closedBall (0 : Fin 2 → ℝ) 2, (z.2 • w, z.1) ∈ D}) := by
  have hU : IsOpen {q : (Fin 2 → ℝ) × P × ℝ | (q.2.2 • q.1, q.2.1) ∈ D} :=
    h.isOpen.preimage (by fun_prop)
  have hZ := isSmoothAlongFibres_zoom_of_mem h.isOpen h.smooth h.star
  have hZ₀ : IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × P × ℝ ↦ zoom f (q.1, q.2.1, 0)) univ :=
    (hZ.pullback (continuous_fst.prodMk continuous_const :
      Continuous fun z : P × ℝ ↦ (z.1, (0 : ℝ)))).mono fun q _ ↦ by
        show ((0 : ℝ) • q.1, q.2.1) ∈ D
        rw [zero_smul]
        exact h.zero_mem _
  refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
  by_cases hw : q.1 ∈ closedBall (0 : Fin 2 → ℝ) 2
  · refine ⟨_, hU, hq.2 q.1 hw, ?_⟩
    exact IsSmoothAlongFibres.comp_contDiff
      (g := fun z : ℝ × ℝ × ℝ ↦ z.1 + z.2.1 * (z.2.2 - z.1))
      (contDiff_fst.add ((contDiff_fst.comp contDiff_snd).mul
        ((contDiff_snd.comp contDiff_snd).sub contDiff_fst)))
      ((hZ₀.mono (subset_univ _)).prodMk
        ((IsSmoothAlongFibres.of_contDiff (g := planeBump) planeBump.contDiff).prodMk hZ)) hU
  · have hO : IsOpen ((closedBall (0 : Fin 2 → ℝ) 2)ᶜ ×ˢ (univ : Set (P × ℝ))) :=
      isClosed_closedBall.isOpen_compl.prod isOpen_univ
    refine ⟨_, hO, ⟨hw, trivial⟩, (hZ₀.mono (subset_univ _)).congr hO fun x hx ↦ ?_⟩
    have hb : planeBump x.1 = 0 := planeBump.zero_of_le_dist
      (not_le.1 fun hle ↦ hx.1 (mem_closedBall.2 hle)).le
    simp [blendScale, hb]

omit h [TopologicalSpace P] in
/-- At the scale zero the blended function is the second order term. -/
theorem blendScale_zero (w : Fin 2 → ℝ) (p : P) :
    blendScale f (w, p, 0) = 2⁻¹ * fibreDeriv (fibreDeriv f) (0, p) w w := by
  simp [blendScale, zoom_zero]

omit h in
/-- The second derivative of the second order term. -/
theorem fderiv_fderiv_half (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (w v : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ fun z ↦ 2⁻¹ * H z z) w v v = H v v := by
  rw [show (fun z ↦ 2⁻¹ * H z z) = fun z ↦ 0 + ((2⁻¹ : ℝ) • H) z z from funext fun z ↦ by simp,
    QuadraticData.fderiv_fderiv_form]
  simp
  ring

/-- Where the cut-off vanishes, and at the scale zero, the blended function has the second
derivative of the family at the origin. -/
theorem IsCriticalFamily.hessian_blendScale {q : (Fin 2 → ℝ) × P × ℝ}
    (hq : q.1 ∉ closedBall (0 : Fin 2 → ℝ) 2 ∨ q.2.2 = 0) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < ε * fibreDeriv (fibreDeriv (blendScale f)) q v v := by
  have he : (fun z ↦ blendScale f (z, q.2)) =ᶠ[𝓝 q.1]
      fun z ↦ 2⁻¹ * fibreDeriv (fibreDeriv f) (0, q.2.1) z z := by
    rcases hq with hq | hq
    · filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with z hz
      have hb : planeBump z = 0 :=
        planeBump.zero_of_le_dist (not_le.1 fun hle ↦ hz (mem_closedBall.2 hle)).le
      simp [blendScale, hb, zoom_zero]
    · refine Eventually.of_forall fun z ↦ ?_
      obtain ⟨w, p, r⟩ := q
      obtain rfl : r = 0 := hq
      exact blendScale_zero z p
  show 0 < ε * fderiv ℝ (fderiv ℝ fun z ↦ blendScale f (z, q.2)) q.1 v v
  rw [he.fderiv.fderiv_eq, fderiv_fderiv_half]
  exact h.definite _ v hv

/-- The small scales form an open set of pairs. -/
theorem IsCriticalFamily.isOpen_isSmallScale (hS : Continuous S) :
    IsOpen {z : P × ℝ | IsSmallScale ε f D S z.1 z.2} := by
  have hsm := h.isSmoothAlongFibres_blendScale
  refine isOpen_iff_mem_nhds.2 fun z (hz : IsSmallScale ε f D S z.1 z.2) ↦ ?_
  have hO := h.isOpen_mem
  have h₁ := eventually_forall_definite (ε := ε) hO hsm (isCompact_closedBall 0 2)
    (fun u hu s _ v hv ↦ h.hessian_blendScale (q := (u, s)) (Or.inl hu) hv) (x := z)
    hz.mem hz.definite
  have h₂ : ∀ᶠ z' in 𝓝 z, ∀ w ∈ sphere (0 : Fin 2 → ℝ) 1,
      z'.2 * S z'.1 < ε * blendScale f (w, z') := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hb : ContinuousAt (fun x : (P × ℝ) × (Fin 2 → ℝ) ↦ blendScale f (x.2, x.1)) (z, w) :=
      ContinuousAt.comp (f := fun x : (P × ℝ) × (Fin 2 → ℝ) ↦ (x.2, x.1)) (x := (z, w))
        (hsm.continuousOn.continuousAt ((isOpen_univ.prod hO).mem_nhds
          (show (w, z) ∈ univ ×ˢ _ from ⟨trivial, hz.mem⟩))) (by fun_prop)
    exact (show ContinuousAt (fun x : (P × ℝ) × (Fin 2 → ℝ) ↦ x.1.2 * S x.1.1) (z, w) from
      (by fun_prop : Continuous _).continuousAt).eventually_lt (continuousAt_const.mul hb)
        (hz.lt w hw)
  filter_upwards [hO.eventually_mem hz.mem, h₁, h₂] with z' m₁ m₂ m₃
  exact ⟨m₁, m₂, m₃⟩

/-- The scale zero is small. -/
theorem IsCriticalFamily.isSmallScale_zero (p : P) : IsSmallScale ε f D S p 0 where
  mem w _ := by
    rw [zero_smul]
    exact h.zero_mem p
  definite w v hv := h.hessian_blendScale (q := (w, p, 0)) (Or.inr rfl) hv
  lt w hw := by
    rw [blendScale_zero, zero_mul]
    have := h.definite p w fun e ↦ by simp [e] at hw
    linarith

/-- The allowed scales form an open set of pairs. -/
theorem IsCriticalFamily.isOpen_allowsScale (hS : Continuous S) :
    IsOpen {z : P × ℝ | AllowsScale ε f D S z.1 z.2} := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hev : ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1, IsSmallScale ε f D S z'.1 (t * z'.2) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ by
      have hc : Continuous fun x : (P × ℝ) × ℝ ↦ (x.1.1, x.2 * x.1.2) := by fun_prop
      exact (hc.continuousAt (x := (z, t))).eventually_mem
        ((h.isOpen_isSmallScale hS).mem_nhds (hz.2.2 (t * z.2)
          ⟨mul_nonneg ht.1 hz.1.le, mul_le_of_le_one_left hz.1.le ht.2⟩))
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hz.1),
    continuousAt_snd.eventually (gt_mem_nhds hz.2.1), hev] with z' m₁ m₂ m₃
  refine ⟨m₁, m₂, fun r hr ↦ ?_⟩
  have := m₃ (r / z'.2) ⟨div_nonneg hr.1 m₁.le, (div_le_one m₁).2 hr.2⟩
  rwa [div_mul_cancel₀ _ m₁.ne'] at this

omit h [TopologicalSpace P] in
/-- The allowed scales at a parameter form an interval. -/
theorem ordConnected_allowsScale (p : P) : OrdConnected {ρ | AllowsScale ε f D S p ρ} :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2.1,
    fun r hr ↦ hy.2.2 r ⟨hr.1, hr.2.trans hz.2⟩⟩⟩

/-- Each parameter has an allowed scale. -/
theorem IsCriticalFamily.exists_allowsScale (hS : Continuous S) (p : P) :
    ∃ ρ, AllowsScale ε f D S p ρ := by
  obtain ⟨η, hη, hηS⟩ := Metric.mem_nhds_iff.1 ((Continuous.prodMk_right p).continuousAt
    |>.preimage_mem_nhds ((h.isOpen_isSmallScale hS).mem_nhds (h.isSmallScale_zero (S := S) p)))
  refine ⟨min (η / 2) (1 / 2), lt_min (half_pos hη) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one, fun r hr ↦ hηS ?_⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg hr.1]
  linarith [hr.2, min_le_left (η / 2) (1 / 2)]

omit h

variable (f) in
/-- The extension to the plane from the disc of the scale. -/
def scaleExtension (ρ : P → ℝ) (q : (Fin 2 → ℝ) × P) : ℝ :=
  ρ q.2 ^ 2 * blendScale f ((ρ q.2)⁻¹ • q.1, q.2, ρ q.2)

variable {ρ : P → ℝ} (hρ : ∀ p, AllowsScale ε f D S p (ρ p))
include h hρ

/-- The extension is smooth along fibres. -/
theorem IsCriticalFamily.isSmoothAlongFibres_scaleExtension (hc : Continuous ρ) :
    IsSmoothAlongFibres (scaleExtension f ρ) univ := by
  have hsc : IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × P ↦ (ρ q.2)⁻¹ • q.1) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin 2 → ℝ) × ℝ ↦ z.2 • z.1)
      (contDiff_snd.smul contDiff_fst) (hc.inv₀ fun p ↦ (hρ p).1.ne') univ
  have hO : IsOpen ((univ : Set (Fin 2 → ℝ)) ×ˢ
      {z : P × ℝ | ∀ w ∈ closedBall (0 : Fin 2 → ℝ) 2, (z.2 • w, z.1) ∈ D}) :=
    isOpen_univ.prod h.isOpen_mem
  have hb := (h.isSmoothAlongFibres_blendScale.pullback
    (continuous_id.prodMk hc : Continuous fun p ↦ (p, ρ p)))
  have hcomp : IsSmoothAlongFibres
      (fun q : (Fin 2 → ℝ) × P ↦ blendScale f ((ρ q.2)⁻¹ • q.1, q.2, ρ q.2)) univ :=
    (hb.mono fun q _ ↦ ⟨trivial, fun w hw ↦
      ((hρ q.2).2.2 _ ⟨(hρ q.2).1.le, le_rfl⟩).mem w hw⟩).comp hsc isOpen_univ isOpen_univ
        (mapsTo_univ _ _)
  exact IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 ^ 2 * z.2)
    ((contDiff_fst.pow 2).mul contDiff_snd)
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin 2 → ℝ) × ℝ ↦ z.2) contDiff_snd hc
      univ).prodMk hcomp) isOpen_univ

/-- The extension is definite. -/
theorem IsCriticalFamily.scaleExtension_definite (q : (Fin 2 → ℝ) × P) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) : 0 < ε * fibreDeriv (fibreDeriv (scaleExtension f ρ)) q v v := by
  obtain ⟨y, p⟩ := q
  have hpos := (hρ p).1
  have hsmall := (hρ p).2.2 _ ⟨hpos.le, le_rfl⟩
  have hb : IsSmoothAlongFibres (fun z : (Fin 2 → ℝ) × Unit ↦ blendScale f (z.1, p, ρ p)) univ :=
    (h.isSmoothAlongFibres_blendScale.pullback
      (continuous_const : Continuous fun _ : Unit ↦ (p, ρ p))).mono
        fun _ _ ↦ ⟨trivial, hsmall.mem⟩
  show 0 < ε * fderiv ℝ (fderiv ℝ fun z ↦ ρ p ^ 2 * blendScale f ((ρ p)⁻¹ • z, p, ρ p)) y v v
  rw [fibreDeriv_fibreDeriv_rescale hb (ρ p ^ 2) (ρ p)⁻¹ y () v v, ← mul_pow,
    mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
  exact hsmall.definite _ v hv

/-- On the disc of the scale the extension is the family. -/
theorem IsCriticalFamily.scaleExtension_eq {y : Fin 2 → ℝ} {p : P} (hy : ‖y‖ ≤ ρ p) :
    scaleExtension f ρ (y, p) = f (y, p) := by
  have hpos := (hρ p).1
  have hw : (ρ p)⁻¹ • y ∈ closedBall (0 : Fin 2 → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_one₀ hpos]
    exact hy
  have hmem : (y, p) ∈ D := by
    have := ((hρ p).2.2 _ ⟨hpos.le, le_rfl⟩).mem _
      (closedBall_subset_closedBall one_le_two hw)
    rwa [smul_inv_smul₀ hpos.ne'] at this
  simp only [scaleExtension, blendScale, planeBump.one_of_mem_closedBall hw, one_mul,
    add_sub_cancel]
  rw [sq_mul_zoom_of_mem h.isOpen h.smooth (h.critical p) fun u hu ↦ ?_, smul_inv_smul₀ hpos.ne',
    h.apply_zero, sub_zero]
  rw [mul_comm, mul_smul, smul_inv_smul₀ hpos.ne']
  exact h.star _ hmem u hu

omit [TopologicalSpace P] h in
/-- On the circle of the scale the extension is above the bound times the cube of the scale. -/
theorem lt_scaleExtension {y : Fin 2 → ℝ} {p : P} (hy : ‖y‖ = ρ p) :
    ρ p ^ 3 * S p < ε * scaleExtension f ρ (y, p) := by
  have hpos := (hρ p).1
  have := ((hρ p).2.2 _ ⟨hpos.le, le_rfl⟩).lt ((ρ p)⁻¹ • y) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, hy,
      inv_mul_cancel₀ hpos.ne'])
  have := mul_lt_mul_of_pos_left this (pow_pos hpos 2)
  show _ < ε * (ρ p ^ 2 * blendScale f ((ρ p)⁻¹ • y, p, ρ p))
  linarith

/-- At the origin the extension has the value, differential and second derivative of the
family. -/
theorem IsCriticalFamily.scaleExtension_zero (p : P) :
    scaleExtension f ρ (0, p) = 0 ∧ fibreDeriv (scaleExtension f ρ) (0, p) = 0 ∧
      fibreDeriv (fibreDeriv (scaleExtension f ρ)) (0, p) =
        fibreDeriv (fibreDeriv f) (0, p) := by
  have he : (fun y ↦ scaleExtension f ρ (y, p)) =ᶠ[𝓝 0] fun y ↦ f (y, p) := by
    filter_upwards [ball_mem_nhds (0 : Fin 2 → ℝ) (hρ p).1] with y hy
    exact h.scaleExtension_eq hρ (mem_ball_zero_iff.1 hy).le
  exact ⟨he.eq_of_nhds.trans (h.apply_zero p), he.fderiv_eq.trans (h.critical p),
    he.fderiv.fderiv_eq⟩

end Plane

end CobordismLow.Sites
