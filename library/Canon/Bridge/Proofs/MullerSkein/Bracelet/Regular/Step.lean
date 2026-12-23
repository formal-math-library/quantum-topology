/-
Simple families after a shear.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Regular.Shear

/-!
# A family of curves after a shear

Run through smoothly in the time, the isotopy of a shear at a marked point gives a smooth family
of simple families with fixed ends; at the time `1` the ends at the point are transverse to the
boundary and have distinct directions, and the other ends are as before.

## Main definitions and results

* `Canon.MarkedSurface.shearCurve`: a curve at a time of the isotopy.
* `Canon.MarkedSurface.IsRegularAt`: transverse ends with distinct directions at a point.
* `Canon.MarkedSurface.IsShearAt.contMDiffOn_shearCurve`,
  `Canon.MarkedSurface.IsShearAt.isSimpleFamily`, `Canon.MarkedSurface.IsShearAt.isRegularAt`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Real

namespace Canon.MarkedSurface

open _root_.MarkedSurface (polarPoint upperAngle halfPlane shearCutoff)

variable {S : MarkedSurface} {k : ℕ}

/-- The time in `[0, 1]`, run through smoothly. -/
def unitTime (u : ℝ) : unitInterval :=
  ⟨Real.smoothTransition u, Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

lemma unitTime_zero : unitTime 0 = 0 := Subtype.ext Real.smoothTransition.zero

lemma unitTime_one : unitTime 1 = 1 := Subtype.ext Real.smoothTransition.one

/-- A curve at the time `u` of an isotopy. -/
def shearCurve (H : unitInterval → S.carrier ≃ₜ S.carrier) (γ : ℝ → S.carrier) (u t : ℝ) :
    S.carrier :=
  H (unitTime u) (γ t)

variable (S) in
/-- At the point `p` the ends of a family have distinct directions and, if the point is on the
boundary, are transverse to it. -/
def IsRegularAt (a : Fin k → Bool) (γ : Fin k → ℝ → S.carrier) (p : S.carrier) : Prop :=
  (∀ x, IsEndAt a γ p x → (𝓡∂ 2).IsBoundaryPoint p → endVelocity S (γ x.1) x.2 0 ≠ 0) ∧
  ∀ x y, IsEndAt a γ p x → IsEndAt a γ p y → x ≠ y → ∀ r : ℝ, 0 < r →
    endVelocity S (γ x.1) x.2 ≠ r • endVelocity S (γ y.1) y.2

/-- A family which agrees near its ends at a point with a family that is regular there is regular
there. -/
theorem IsRegularAt.congr {a : Fin k → Bool} {γ γ' : Fin k → ℝ → S.carrier} {q : S.carrier}
    (hr : IsRegularAt S a γ q)
    (h : ∀ x, IsEndAt a γ' q x → γ' x.1 =ᶠ[𝓝[Icc 0 1] endParam x.2] γ x.1) :
    IsRegularAt S a γ' q := by
  have hend : ∀ x, IsEndAt a γ' q x → IsEndAt a γ q x ∧
      endVelocity S (γ' x.1) x.2 = endVelocity S (γ x.1) x.2 := fun x hx => by
    have hev : γ' x.1 =ᶠ[𝓝[paramDomain true] endParam x.2] γ x.1 := h x hx
    have he := hev.self_of_nhdsWithin (endParam_mem_paramDomain x.2)
    refine ⟨⟨hx.1, he ▸ hx.2⟩, ?_⟩
    rw [endVelocity, endVelocity, curveVelocityWithin, curveVelocityWithin,
      hev.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) he]
    rfl
  refine ⟨fun x hx hb => (hend x hx).2 ▸ hr.1 x (hend x hx).1 hb, fun x y hx hy hne r hr' => ?_⟩
  rw [(hend x hx).2, (hend y hy).2]
  exact hr.2 x y (hend x hx).1 (hend y hy).1 hne r hr'

lemma endInto_endInto (b : Bool) (t : ℝ) : endInto b (endInto b t) = t := by
  cases b <;> simp [endInto]

lemma hasDerivAt_endInto (b : Bool) (t : ℝ) :
    HasDerivAt (endInto b) (bif b then (-1 : ℝ) else 1) t := by
  cases b
  · exact hasDerivAt_id t
  · exact (hasDerivAt_id t).const_sub 1

/-- An end of a curve is no parameter of the window of another end. -/
lemma endInto_endParam_notMem {b b' : Bool} (hne : b' ≠ b) {w : ℝ} (hw : w ≤ 1 / 4) :
    endInto b' (endParam b) ∉ Ico 0 w := fun h => by
  cases b <;> cases b' <;> simp [endInto, endParam] at * <;> linarith

namespace IsShearAt

variable {a : Fin k → Bool} {γ : Fin k → ℝ → S.carrier} {p : S.carrier}
  {H : unitInterval → S.carrier ≃ₜ S.carrier} {d : EndData k}

/-- A curve without an end in a window at the parameter is not moved there. -/
theorem apply_eq (hd : IsShearAt S a γ p H d) {i : Fin k} {t : ℝ} (ht : t ∈ paramDomain (a i))
    (hwin : ∀ b, IsEndAt a γ p (i, b) → endInto b t ∉ Ico 0 (d.window (i, b))) (u : unitInterval) :
    H u (γ i t) = γ i t :=
  (hd.stable i t ht hwin).self_of_nhdsWithin ht u

/-- A loop is not moved. -/
theorem apply_loop (hd : IsShearAt S a γ p H d) {i : Fin k} (hi : a i = false) (u : unitInterval)
    (t : ℝ) : H u (γ i t) = γ i t := by
  refine hd.apply_eq (by rw [hi]; trivial) (fun b hb => ?_) u
  exact absurd (hi.symm.trans hb.1) Bool.false_ne_true

/-- The centred plane chart at the point. -/
abbrev plane (p : S.carrier) : PlaneCoords S :=
  PlaneCoords.chart p (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))

lemma mem_plane_source {y : S.carrier} (hy : y ∈ (chartAt (EuclideanHalfSpace 2) p).source) :
    y ∈ (plane p).source := by
  simpa [plane, PlaneCoords.chart] using hy

/-- An end in the plane coordinates at a time of the shear. -/
def endPlane (d : EndData k) (x : Fin k × Bool) (u : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeToComplex.symm (polarPoint (d.radius x (endInto x.2 t))
    (shearAngle d.delta (unitTime u) (d.radius x (endInto x.2 t)) (d.angle x (endInto x.2 t))
      (d.dir x)))

theorem shearCurve_eq_invFun (hd : IsShearAt S a γ p H d) {x : Fin k × Bool}
    (hx : IsEndAt a γ p x) (u : ℝ) {t : ℝ} (ht : endInto x.2 t ∈ Icc 0 (d.window x)) :
    shearCurve H (γ x.1) u t ∈ (plane p).source ∧
      plane p (shearCurve H (γ x.1) u t) = endPlane d x u t ∧
      (plane p).invFun (endPlane d x u t) = shearCurve H (γ x.1) u t := by
  obtain ⟨hs, he⟩ := hd.polar x hx (unitTime u) _ ht
  rw [endInto_endInto] at hs he
  have h2 : plane p (shearCurve H (γ x.1) u t) = endPlane d x u t := by
    rw [endPlane, ← he]
    exact (planeToComplex.symm_apply_apply _).symm
  refine ⟨mem_plane_source hs, h2, ?_⟩
  rw [← h2]
  exact (plane p).left_inv (mem_plane_source hs)

theorem contDiffOn_shearAngle (hd : IsShearAt S a γ p H d) {x : Fin k × Bool}
    (hx : IsEndAt a γ p x) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => shearAngle d.delta (unitTime q.1) (d.radius x q.2)
      (d.angle x q.2) (d.dir x)) (univ ×ˢ Icc 0 (d.window x)) := by
  have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => d.radius x q.2) (univ ×ˢ Icc 0 (d.window x)) :=
    (hd.smooth_radius x hx).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hθ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => d.angle x q.2) (univ ×ˢ Icc 0 (d.window x)) :=
    (hd.smooth_angle x hx).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ =>
      (unitTime q.1 : ℝ) * shearCutoff d.delta (d.radius x q.2))
      (univ ×ˢ Icc 0 (d.window x)) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
      ((_root_.MarkedSurface.contDiff_shearCutoff _).comp_contDiffOn hρ)
  exact ((contDiffOn_const.sub hs).mul hθ).add (hs.mul contDiffOn_const)

/-- Near a parameter in a window the curve is in the window. -/
lemma window_mem_nhdsWithin {b : Bool} {w t : ℝ}
    (hw : endInto b t ∈ Ico 0 w) :
    Icc (0 : ℝ) 1 ∩ endInto b ⁻¹' Icc 0 w ∈ 𝓝[Icc 0 1] t := by
  refine inter_mem self_mem_nhdsWithin ?_
  have : ∀ᶠ s in 𝓝[Icc 0 1] t, endInto b s < w :=
    ((contDiff_endInto b).continuous.continuousAt.eventually (eventually_lt_nhds hw.2))
      |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [this, self_mem_nhdsWithin] with s hs hs'
  exact ⟨(endInto_mem_Icc b hs').1, hs.le⟩

/-- At a parameter there is a window, or the curve is not moved. -/
theorem window_or_stable (hd : IsShearAt S a γ p H d) {i : Fin k} {t : ℝ}
    (ht : t ∈ paramDomain (a i)) :
    (∃ b, IsEndAt a γ p (i, b) ∧ endInto b t ∈ Ico 0 (d.window (i, b))) ∨
      ∀ᶠ s in 𝓝[paramDomain (a i)] t, ∀ u, H u (γ i s) = γ i s := by
  by_cases h : ∃ b, IsEndAt a γ p (i, b) ∧ endInto b t ∈ Ico 0 (d.window (i, b))
  · exact Or.inl h
  · exact Or.inr (hd.stable i t ht fun b hb hm => h ⟨b, hb, hm⟩)

/-- **A shear moves an arc smoothly.** -/
theorem contMDiffOn_shearCurve (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ) (i : Fin k) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ => shearCurve H (γ i) q.1 q.2) (univ ×ˢ paramDomain (a i)) := by
  rintro ⟨u, t⟩ ⟨-, ht⟩
  rcases hd.window_or_stable ht with ⟨b, hx, hwin⟩ | hst
  · set x := (i, b)
    have hi : a i = true := hx.1
    rw [hi] at ht ⊢
    set s := (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ∩ endInto b ⁻¹' Icc 0 (d.window x))
    have hs : s ∈ 𝓝[univ ×ˢ paramDomain true] (u, t) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact prod_mem_prod univ_mem (window_mem_nhdsWithin hwin)
    have hP : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => endPlane d x q.1 q.2) s := by
      have hin : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1, endInto b q.2)) s :=
        (contDiff_fst.prodMk ((contDiff_endInto b).comp contDiff_snd)).contDiffOn
      have hmaps : MapsTo (fun q : ℝ × ℝ => (q.1, endInto b q.2)) s
          (univ ×ˢ Icc 0 (d.window x)) := fun q hq => ⟨trivial, hq.2.2⟩
      exact planeToComplex.symm.contDiff.comp_contDiffOn
        (_root_.MarkedSurface.contDiff_polarPoint.comp_contDiffOn
          (((hd.smooth_radius x hx).comp ((contDiff_endInto b).comp contDiff_snd).contDiffOn
            fun q hq => hq.2.2).prodMk ((hd.contDiffOn_shearAngle hx).comp hin hmaps)))
    have h2 := (plane p).contMDiffOn_symm_comp₂ hP fun q hq => by
      obtain ⟨h1, h2, -⟩ := hd.shearCurve_eq_invFun hx q.1 (t := q.2) hq.2.2
      rw [← h2]
      exact (plane p).map_source h1
    have hmem : ((u, t) : ℝ × ℝ) ∈ univ ×ˢ paramDomain true := mk_mem_prod (mem_univ u) ht
    exact ((h2.congr fun q hq => (hd.shearCurve_eq_invFun hx q.1 hq.2.2).2.2.symm) (u, t)
      (mem_of_mem_nhdsWithin hmem hs)).mono_of_mem_nhdsWithin hs
  · have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun q : ℝ × ℝ => γ i q.2) (univ ×ˢ paramDomain (a i)) (u, t) :=
      ((h.curve i).contMDiffOn.comp contMDiff_snd.contMDiffOn fun q hq => hq.2) (u, t)
        ⟨trivial, ht⟩
    refine h1.congr_of_eventuallyEq ?_ (hst.self_of_nhdsWithin ht _)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    filter_upwards [prod_mem_prod univ_mem hst] with q hq
    exact hq.2 _

/-- The curve at one time is smooth. -/
theorem contMDiffOn_shearCurve_left (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ)
    (i : Fin k) (u : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (shearCurve H (γ i) u) (paramDomain (a i)) :=
  (hd.contMDiffOn_shearCurve h i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun _ ht => ⟨trivial, ht⟩

/-- The velocity of a moved end in the plane coordinates. -/
theorem exists_hasDerivWithinAt_window (hd : IsShearAt S a γ p H d) {x : Fin k × Bool}
    (hx : IsEndAt a γ p x) (u : ℝ) {t : ℝ}
    (hwin : endInto x.2 t ∈ Ico 0 (d.window x)) :
    ∃ q : ℝ, HasDerivWithinAt (plane p ∘ shearCurve H (γ x.1) u)
      ((bif x.2 then (-1 : ℝ) else 1) • planeToComplex.symm
        ((((derivWithin (d.radius x) (Icc 0 (d.window x)) (endInto x.2 t) : ℝ) : ℂ) +
          d.radius x (endInto x.2 t) * q * Complex.I) *
        Complex.exp ((shearAngle d.delta (unitTime u) (d.radius x (endInto x.2 t))
          (d.angle x (endInto x.2 t)) (d.dir x) : ℝ) * Complex.I)))
      (Icc 0 1) t := by
  set τ := endInto x.2 t
  set W := Icc (0 : ℝ) (d.window x)
  have hτ : τ ∈ W := Ico_subset_Icc_self hwin
  set φ : ℝ → ℝ := fun s => shearAngle d.delta (unitTime u) (d.radius x s) (d.angle x s) (d.dir x)
  have hφ : ContDiffOn ℝ ∞ φ W :=
    (hd.contDiffOn_shearAngle hx).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun s hs => ⟨trivial, hs⟩
  refine ⟨derivWithin φ W τ, ?_⟩
  have h1 := _root_.MarkedSurface.hasDerivWithinAt_polarPoint
    ((hd.smooth_radius x hx).differentiableOn (by simp) τ hτ).hasDerivWithinAt
    (hφ.differentiableOn (by simp) τ hτ).hasDerivWithinAt
  have hmem := window_mem_nhdsWithin hwin
  have h2 := h1.scomp t (hasDerivAt_endInto x.2 t).hasDerivWithinAt
    (s := Icc (0 : ℝ) 1 ∩ endInto x.2 ⁻¹' W) fun s hs => hs.2
  have h3 := planeToComplex.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t h2
  simp only [map_smul, ContinuousLinearEquiv.coe_coe] at h3
  refine (h3.congr (fun s hs => (hd.shearCurve_eq_invFun hx u hs.2).2.1)
    (hd.shearCurve_eq_invFun hx u hτ).2.1).mono_of_mem_nhdsWithin hmem

/-- **The moved curves form a simple family.** -/
theorem isSimpleFamily (hd : IsShearAt S a γ p H d) (hp : ¬ (𝓡∂ 2).IsInteriorPoint p)
    (h : IsSimpleFamily S a γ) (u : ℝ) :
    IsSimpleFamily S a fun i => shearCurve H (γ i) u := by
  refine ⟨fun i => ⟨fun hi t => ?_, hd.contMDiffOn_shearCurve_left h i u, fun t ht => ?_,
    fun hi b => ?_, fun t ht => ?_, fun s hs t ht e => ?_⟩, fun i j s hs t ht e => ?_⟩
  · simp only [shearCurve, hd.apply_loop hi]
    exact (h.curve i).periodic hi t
  · rcases hd.window_or_stable ht with ⟨b, hx, hwin⟩ | hst
    · have hi : a i = true := hx.1
      rw [hi] at ht ⊢
      obtain ⟨q, hq⟩ := hd.exists_hasDerivWithinAt_window hx u hwin
      refine PlaneCoords.velocity_ne_zero (κ := plane p) (a := true)
        (by have := hd.contMDiffOn_shearCurve_left h i u; rwa [hi] at this) ht
        (hd.shearCurve_eq_invFun hx u (Ico_subset_Icc_self hwin)).1 hq ?_
      refine smul_ne_zero (by cases b <;> simp) ?_
      rw [Ne, map_eq_zero_iff _ planeToComplex.symm.injective]
      exact _root_.MarkedSurface.polarVelocity_ne_zero
        (hd.radius_deriv _ hx _ (Ico_subset_Icc_self hwin)).ne'
    · have he : shearCurve H (γ i) u =ᶠ[𝓝[paramDomain (a i)] t] γ i :=
        hst.mono fun s hs => hs _
      intro hzero
      refine (h.curve i).velocity_ne t ht ?_
      rw [curveVelocityWithin] at hzero ⊢
      have := he.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) (hst.self_of_nhdsWithin ht _)
      rw [this] at hzero
      exact hzero
  · show H (unitTime u) (γ i (endParam b)) ∈ S.marked
    rw [hd.fixed _ _ ((h.curve i).end_mem hi b)]
    exact (h.curve i).end_mem hi b
  · have htd : t ∈ paramDomain (a i) := innerDomain_subset _ ht
    rcases hd.window_or_stable htd with ⟨b, hx, hwin⟩ | hst
    · have hi : a i = true := hx.1
      rw [hi] at ht
      have hτ : endInto b t ∈ Ioc 0 (d.window (i, b)) := by
        refine ⟨?_, hwin.2.le⟩
        cases b
        · exact ht.1
        · show (0 : ℝ) < 1 - t
          linarith [ht.2]
      obtain ⟨hs, he⟩ := hd.polar (i, b) hx (unitTime u) _ (Ioc_subset_Icc_self hτ)
      rw [endInto_endInto] at hs he
      refine (isInteriorPoint_iff_chartCoords (x := p)
        (by simpa [chartCoords, shearCurve] using hs)).2 ?_
      have him : 0 < (complexCoords p (shearCurve H (γ i) u t)).im := by
        show 0 < (complexCoords p (H (unitTime u) (γ i t))).im
        rw [he, _root_.MarkedSurface.polarPoint_im]
        have hr : 0 < d.radius (i, b) (endInto b t) := by
          have hm : StrictMonoOn (d.radius (i, b)) (Icc 0 (d.window (i, b))) :=
            strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
              (hd.smooth_radius _ hx).continuousOn
              (fun τ hτ => (((hd.smooth_radius _ hx).differentiableOn (by simp)) τ
                (interior_subset hτ)).hasDerivWithinAt.mono interior_subset)
              fun τ hτ => hd.radius_deriv _ hx τ (interior_subset hτ)
          rw [← hd.radius_zero _ hx]
          exact hm (left_mem_Icc.2 (hd.window_mem _ hx).1.le) (Ioc_subset_Icc_self hτ) hτ.1
        set c := (unitTime u : ℝ) * shearCutoff d.delta (d.radius (i, b) (endInto b t))
        have hc0 : 0 ≤ c := mul_nonneg (unitTime u).2.1 (Real.smoothTransition.nonneg _)
        have hc1 : c ≤ 1 :=
          mul_le_one₀ (unitTime u).2.2 (Real.smoothTransition.nonneg _)
            (Real.smoothTransition.le_one _)
        have hφ := convex_Ioo (0 : ℝ) π (hd.angle_mem _ hx _ hτ) (hd.dir_mem _ hx)
          (sub_nonneg.2 hc1) hc0 (sub_add_cancel _ _)
        simp only [smul_eq_mul] at hφ
        exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2)
      rw [im_complexCoords, extChartAt_self_zero_eq hp, sub_zero] at him
      exact him
    · show (𝓡∂ 2).IsInteriorPoint (H (unitTime u) (γ i t))
      rw [hst.self_of_nhdsWithin htd]
      exact (h.curve i).interior t ht
  · exact (h.curve i).simple s hs t ht ((H (unitTime u)).injective e)
  · exact h.disjoint i j s hs t ht ((H (unitTime u)).injective e)

/-- The velocity of an end at the point at the time `1`. -/
theorem endVelocity_shearCurve (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ)
    {x : Fin k × Bool} (hx : IsEndAt a γ p x) :
    planeToComplex (endVelocity S (shearCurve H (γ x.1) 1) x.2) =
      polarPoint (derivWithin (d.radius x) (Icc 0 (d.window x)) 0) (d.dir x) := by
  have ht := endParam_mem_paramDomain x.2
  have hinto : endInto x.2 (endParam x.2) = 0 := by cases x.2 <;> simp [endInto, endParam]
  have hwin : endInto x.2 (endParam x.2) ∈ Ico 0 (d.window x) := by
    rw [hinto]; exact ⟨le_rfl, (hd.window_mem x hx).1⟩
  obtain ⟨q, hq⟩ := hd.exists_hasDerivWithinAt_window hx 1 hwin
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (shearCurve H (γ x.1) 1) (paramDomain true) := by
    have := hd.contMDiffOn_shearCurve_left h x.1 1
    rwa [hx.1] at this
  have hpt : shearCurve H (γ x.1) 1 (endParam x.2) = p := by
    show H _ (γ x.1 (endParam x.2)) = p
    rw [hd.fixed _ _ ((h.curve x.1).end_mem hx.1 x.2), hx.2]
  have hv := PlaneCoords.differential_velocity_eq (κ := plane p) hc ht
    (hd.shearCurve_eq_invFun hx 1 (Ico_subset_Icc_self hwin)).1 hq
  rw [hpt] at hv
  rw [PlaneCoords.differential_chart, ContinuousLinearEquiv.refl_apply] at hv
  rw [endVelocity, hv, smul_smul, hinto, hd.radius_zero x hx, unitTime_one]
  have hsign : (bif x.2 then (-1 : ℝ) else 1) * (bif x.2 then (-1 : ℝ) else 1) = 1 := by
    cases x.2 <;> simp
  rw [hsign, one_smul, ContinuousLinearEquiv.apply_symm_apply, shearAngle,
    _root_.MarkedSurface.shearCutoff_eq_one hd.delta_pos (by linarith [hd.delta_pos])]
  simp [polarPoint]

/-- **The ends at the point are regular at the time `1`.** -/
theorem isRegularAt (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ) :
    IsRegularAt S a (fun i => shearCurve H (γ i) 1) p := by
  have hend : ∀ x, IsEndAt a (fun i => shearCurve H (γ i) 1) p x → IsEndAt a γ p x := fun x hx => by
    refine ⟨hx.1, ?_⟩
    have h2 : H (unitTime 1) (γ x.1 (endParam x.2)) = p := hx.2
    rwa [hd.fixed _ _ ((h.curve x.1).end_mem hx.1 x.2)] at h2
  refine ⟨fun x hx _ h0 => ?_, fun x y hx hy hne r hr e => ?_⟩
  · replace hx := hend x hx
    have hv := congrArg Complex.im (hd.endVelocity_shearCurve h hx)
    rw [planeToComplex_im, h0, _root_.MarkedSurface.polarPoint_im] at hv
    exact (mul_pos (hd.radius_deriv x hx 0 (left_mem_Icc.2 (hd.window_mem x hx).1.le))
      (Real.sin_pos_of_pos_of_lt_pi (hd.dir_mem x hx).1 (hd.dir_mem x hx).2)).ne hv
  · replace hx := hend x hx
    replace hy := hend y hy
    have hv := congrArg planeToComplex e
    rw [map_smul, hd.endVelocity_shearCurve h hx, hd.endVelocity_shearCurve h hy,
      show r • polarPoint (derivWithin (d.radius y) (Icc 0 (d.window y)) 0) (d.dir y) =
        polarPoint (r * derivWithin (d.radius y) (Icc 0 (d.window y)) 0) (d.dir y) by
      simp [polarPoint, mul_assoc]] at hv
    have hang := congrArg upperAngle hv
    rw [_root_.MarkedSurface.upperAngle_polarPoint
        (hd.radius_deriv x hx 0 (left_mem_Icc.2 (hd.window_mem x hx).1.le))
        (Ioo_subset_Icc_self (hd.dir_mem x hx)),
      _root_.MarkedSurface.upperAngle_polarPoint
        (mul_pos hr (hd.radius_deriv y hy 0 (left_mem_Icc.2 (hd.window_mem y hy).1.le)))
        (Ioo_subset_Icc_self (hd.dir_mem y hy))] at hang
    exact hne (hd.dir_injOn hx hy hang)

/-- An end at another point is not moved. -/
theorem eventually_eq_of_ne (hd : IsShearAt S a γ p H d) {x : Fin k × Bool} (hi : a x.1 = true)
    (hne : γ x.1 (endParam x.2) ≠ p) :
    ∀ᶠ s in 𝓝[Icc 0 1] endParam x.2, ∀ u, H u (γ x.1 s) = γ x.1 s := by
  have := hd.stable x.1 (endParam x.2) (by rw [hi]; exact endParam_mem_paramDomain _) fun b hb => by
    by_cases hbb : b = x.2
    · subst hbb
      exact absurd hb.2 hne
    · exact endInto_endParam_notMem hbb (hd.window_mem _ hb).2
  rwa [hi] at this

/-- An end at another point stays regular. -/
theorem isRegularAt_of_ne (hd : IsShearAt S a γ p H d) (h : IsSimpleFamily S a γ) {q : S.carrier}
    (hq : q ≠ p) (hr : IsRegularAt S a γ q) :
    IsRegularAt S a (fun i => shearCurve H (γ i) 1) q :=
  hr.congr fun x hx => by
    have h2 : γ x.1 (endParam x.2) = q :=
      hd.fixed (unitTime 1) _ ((h.curve x.1).end_mem hx.1 x.2) ▸ hx.2
    exact (hd.eventually_eq_of_ne hx.1 (h2.symm ▸ hq)).mono fun s hs => hs _

end IsShearAt

end Canon.MarkedSurface

end
