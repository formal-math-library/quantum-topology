/-
A window without critical points has a splice next to its last slice.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Corner
import Canon.FoamCategories.Ball.Proofs.Spliced.Flows
import Canon.FoamCategories.Ball.Proofs.Spliced.Splice

/-!
# Splices of regular windows

Pulled back along the flow of the surface and pushed along the one over the plane, space at the
last time of a window moves inside the disc from a link that is the carried first slice there to
the last slice.

## Main results

* `Canon.LinkCobordism.IsWindow.nonempty_splice`: a window without critical points has a
  splice.
-/

noncomputable section

open Set Filter Function FoamCat
open FloerLinks.MorseFlat (discFun mem_roundDisc_iff_discFun continuous_discFun)
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {G : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- The projection of space to the plane, linear. -/
private def planeCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)

private theorem mem_openRoundDisc_iff' {P : ℝ × ℝ} :
    P ∈ openRoundDisc c r ↔ discFun c r P < 0 :=
  (sub_neg (a := (P.1 - c.1) ^ 2 + (P.2 - c.2) ^ 2) (b := r ^ 2)).symm

namespace SpliceFlows

variable (F : G.SpliceFlows c r a b)

/-- A point at the last time pulled back along the surface to the time `σ` and pushed forward
over the plane. -/
def back (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (F.space (b - σ) (F.surface.flow (σ - b) (x, b))).1

/-- Its inverse. -/
def backInv (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (F.surface.flow (b - σ) (F.space (σ - b) (x, b))).1

theorem space_back (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ((F.back σ x, b) : SpaceTime) = F.space (b - σ) (F.surface.flow (σ - b) (x, b)) :=
  Prod.ext rfl (by simp [F.space_time, F.surface.flow_time])

theorem backInv_back (σ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    F.backInv σ (F.back σ x) = x := by
  show (F.surface.flow (b - σ) (F.space (σ - b) (F.back σ x, b))).1 = x
  rw [F.space_back, ← F.space_add, show σ - b + (b - σ) = 0 by ring, F.space_zero,
    ← F.surface.flow_add, show b - σ + (σ - b) = 0 by ring, F.surface.flow_zero]

theorem contDiff_back : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => F.back z.1 z.2 :=
  contDiff_fst.comp (F.contDiff_space.comp ((contDiff_const.sub contDiff_fst).prodMk
    (F.surface.contDiff_flow.comp ((contDiff_fst.sub contDiff_const).prodMk
      (contDiff_snd.prodMk contDiff_const)))))

theorem contDiff_backInv (σ : ℝ) : ContDiff ℝ ∞ (F.backInv σ) :=
  contDiff_fst.comp (F.surface.contDiff_flow.comp (contDiff_const.prodMk
    (F.contDiff_space.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))))

/-- Near the rim nothing moves. -/
theorem back_of_band (σ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |discFun c r (x 0, x 1)| ≤ F.width) : F.back σ x = x := by
  show (F.space (b - σ) (F.surface.flow (σ - b) (x, b))).1 = x
  rw [F.flow_eq (σ - b) (x, b) (by rwa [F.toRimFlow.gap_at_end]),
    ← F.space_add, show b - σ + (σ - b) = 0 by ring, F.space_zero]

theorem back_mem_open (σ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : (x 0, x 1) ∈ openRoundDisc c r) :
    (F.back σ x 0, F.back σ x 1) ∈ openRoundDisc c r := by
  have h := congrArg Prod.fst (F.shadowTime_space (b - σ) (F.surface.flow (σ - b) (x, b)))
  show shadowPoint (F.space (b - σ) _) ∈ _
  rw [show shadowPoint (F.space (b - σ) _) = _ from h]
  exact (F.plane_mem_open_iff _ _).2 (F.flow_mem_open _ (x, b) hx)

open Classical in
/-- The slide of space at the last time. -/
def slide (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if (x 0, x 1) ∈ openRoundDisc c r then F.back (a + (b - a) * Real.smoothTransition τ) x else x

theorem slide_eq_back (τ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : discFun c r (x 0, x 1) < F.width) :
    F.slide τ x = F.back (a + (b - a) * Real.smoothTransition τ) x := by
  unfold slide
  split_ifs with h
  · rfl
  · exact (F.back_of_band _ (abs_le.2 ⟨by
      linarith [F.width_pos, not_lt.1 (mt mem_openRoundDisc_iff'.2 h)], hx.le⟩)).symm

theorem slide_eq_self (τ : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : -F.width ≤ discFun c r (x 0, x 1)) : F.slide τ x = x := by
  unfold slide
  split_ifs with h
  · exact F.back_of_band _ (abs_le.2 ⟨hx, by
      linarith [F.width_pos, mem_openRoundDisc_iff'.1 h]⟩)
  · rfl

theorem contDiff_slide : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => F.slide z.1 z.2 := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have hc : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin 3) => discFun c r (z.2 0, z.2 1) :=
    continuous_discFun.comp (by fun_prop)
  rcases lt_or_ge (discFun c r (z.2 0, z.2 1)) F.width with h | h
  · refine (F.contDiff_back.comp (f := fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (a + (b - a) * Real.smoothTransition z.1, z.2))
      ((contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        contDiff_fst))).prodMk contDiff_snd)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds h)] with y hy
    exact F.slide_eq_back _ hy
  · refine contDiff_snd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually
      (eventually_gt_nhds (show -F.width < discFun c r (z.2 0, z.2 1) by
        linarith [F.width_pos]))] with y hy
    exact F.slide_eq_self _ hy.le

theorem slide_mem_open_iff (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (F.slide τ x 0, F.slide τ x 1) ∈ openRoundDisc c r ↔ (x 0, x 1) ∈ openRoundDisc c r := by
  unfold slide
  split_ifs with h
  · exact iff_of_true (F.back_mem_open _ h) h
  · exact Iff.rfl

theorem injective_slide (τ : ℝ) : Injective (F.slide τ) := fun x y h => by
  by_cases hx : (x 0, x 1) ∈ openRoundDisc c r
  · have hy : (y 0, y 1) ∈ openRoundDisc c r :=
      (F.slide_mem_open_iff τ y).1 (h ▸ (F.slide_mem_open_iff τ x).2 hx)
    simp only [slide, hx, hy, if_true] at h
    rw [← F.backInv_back (a + (b - a) * Real.smoothTransition τ) x, h, F.backInv_back]
  · have hy : (y 0, y 1) ∉ openRoundDisc c r := fun hy =>
      hx ((F.slide_mem_open_iff τ x).1 (h.symm ▸ (F.slide_mem_open_iff τ y).2 hy))
    simpa only [slide, hx, hy, if_false] using h

theorem injective_fderiv_slide (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ (F.slide τ) x) := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => discFun c r (y 0, y 1) :=
    continuous_discFun.comp (by fun_prop)
  rcases lt_or_ge (discFun c r (x 0, x 1)) F.width with h | h
  · set σ := a + (b - a) * Real.smoothTransition τ
    rw [(show F.slide τ =ᶠ[𝓝 x] F.back σ from
      (hc.continuousAt.eventually (eventually_lt_nhds h)).mono fun y hy =>
        F.slide_eq_back τ hy).fderiv_eq]
    have hid := fderiv_comp x ((F.contDiff_backInv σ).differentiable (by simp) (F.back σ x))
      ((F.contDiff_back.comp (contDiff_prodMk_right σ)).differentiable (by simp) x)
    rw [show F.backInv σ ∘ F.back σ = id from funext (F.backInv_back σ), fderiv_id] at hid
    exact LeftInverse.injective (g := fderiv ℝ (F.backInv σ) (F.back σ x)) fun v =>
      (congr($hid v)).symm
  · rw [(show F.slide τ =ᶠ[𝓝 x] id from
      (hc.continuousAt.eventually (eventually_gt_nhds (show -F.width < discFun c r (x 0, x 1) by
        linarith [F.width_pos]))).mono fun y hy => F.slide_eq_self τ hy.le).fderiv_eq, fderiv_id]
    exact fun v w h => h

theorem slide_one (x : EuclideanSpace ℝ (Fin 3)) : F.slide 1 x = x := by
  unfold slide
  split_ifs
  · simp [back, Real.smoothTransition.one, F.space_zero, F.surface.flow_zero]
  · rfl

/-- Over the disc the link at the start is the carried slice. -/
theorem eq_flow_of_slide_eq_carry {x y : EuclideanSpace ℝ (Fin 3)}
    (hy : discFun c r (y 0, y 1) ≤ 0) (h : F.slide 0 y = F.toRimFlow.carry x) :
    ((x, a) : SpaceTime) = F.surface.flow (a - b) (y, b) := by
  rw [F.slide_eq_back 0 (hy.trans_lt F.width_pos)] at h
  simp only [Real.smoothTransition.zero, mul_zero, add_zero] at h
  have h' : F.space (b - a) (F.surface.flow (a - b) (y, b)) = F.space (b - a) (x, a) :=
    (F.space_back a y).symm.trans (Prod.ext h (by simp [F.space_time]))
  simpa [← F.space_add, F.space_zero] using (congrArg (F.space (a - b)) h').symm

theorem slide_flow {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∈ roundDisc c r) :
    F.slide 0 (F.surface.flow (b - a) (x, a)).1 = F.toRimFlow.carry x := by
  set q := F.surface.flow (b - a) (x, a) with hqdef
  have hqt : ((q.1, b) : SpaceTime) = q := Prod.ext rfl (by simp [hqdef, F.surface.flow_time])
  have hq : discFun c r (q.1 0, q.1 1) ≤ 0 :=
    mem_roundDisc_iff_discFun.1 (F.flow_mem (b - a) (x, a) hx)
  rw [F.slide_eq_back 0 (hq.trans_lt F.width_pos)]
  simp only [Real.smoothTransition.zero, mul_zero, add_zero]
  show (F.space (b - a) (F.surface.flow (a - b) (q.1, b))).1 = _
  rw [hqt, hqdef, ← F.surface.flow_add, sub_add_sub_cancel, sub_self, F.surface.flow_zero]
  rfl

theorem slide_mem_roundDisc_iff (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (F.slide τ x 0, F.slide τ x 1) ∈ roundDisc c r ↔ (x 0, x 1) ∈ roundDisc c r := by
  by_cases h : (x 0, x 1) ∈ openRoundDisc c r
  · exact iff_of_true (le_of_lt (α := ℝ) ((F.slide_mem_open_iff τ x).2 h)) (le_of_lt (α := ℝ) h)
  · rw [show F.slide τ x = x by simp [slide, h]]

theorem mem_iff (hwin : G.IsWindow c r a b) (hL : G.IsSliceAt a L) (hL' : G.IsSliceAt b L')
    {x : EuclideanSpace ℝ (Fin 3)} (hx : (x 0, x 1) ∈ roundDisc c r) :
    F.toRimFlow.carry x ∈ F.slide 0 '' L'.image ↔ x ∈ L.image := by
  have hsub := hwin.subset
  rw [← hL.1, ← hL'.1]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyD : (y 0, y 1) ∈ roundDisc c r := by
      rw [← F.slide_mem_roundDisc_iff 0, hyx]
      show planeProj (F.toRimFlow.carry x) ∈ roundDisc c r
      rw [F.toRimFlow.planeProj_carry]
      exact (F.toRimFlow.planeCarry_mem_iff _).2 hx
    show ((x, a) : SpaceTime) ∈ G.carrier
    rw [F.eq_flow_of_slide_eq_carry (mem_roundDisc_iff_discFun.1 hyD) hyx]
    exact (F.surface.mem_of_cylinder hwin.lt hsub (D := {q | shadowPoint q ∈ roundDisc c r})
      F.cylinder F.flow_mem (p := (y, b)) hy
      (right_mem_Icc.2 hwin.lt.le) hyD a (left_mem_Icc.2 hwin.lt.le)).1
  · intro h
    refine ⟨_, ?_, F.slide_flow hx⟩
    have h' := (F.surface.mem_of_cylinder hwin.lt hsub (D := {q | shadowPoint q ∈ roundDisc c r})
      F.cylinder F.flow_mem (p := (x, a)) h
      (left_mem_Icc.2 hwin.lt.le) hx b (right_mem_Icc.2 hwin.lt.le)).1
    show ((_, b) : SpaceTime) ∈ G.carrier
    rwa [show ((F.surface.flow (b - a) (x, a)).1, b) = F.surface.flow (b - a) (x, a) from
      Prod.ext rfl (by simp [F.surface.flow_time])]

theorem forward (hwin : G.IsWindow c r a b) (hL : G.IsSliceAt a L)
    (hL' : G.IsSliceAt b L') {i : Fin L.numComponents} {s : ℝ}
    (hs : L.shadow i s ∈ roundDisc c r) {j : Fin L'.numComponents} {t : ℝ}
    (hjt : F.slide 0 (L'.curve j t) = F.toRimFlow.carry (L.curve i s)) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun v => F.toRimFlow.carry (L.curve i v))
      (k • deriv (fun v => F.slide 0 (L'.curve j v)) t) s := by
  have hsub := hwin.subset
  have hy : L'.curve j t = (F.surface.flow (b - a) (L.curve i s, a)).1 :=
    F.injective_slide 0 (hjt.trans (F.slide_flow hs).symm)
  obtain ⟨k, hk, hd⟩ := F.surface.exists_forward hwin.lt hsub hL hL' (i := i) (s := s)
    (fun σ hσ => (F.surface.mem_of_cylinder hwin.lt hsub (D := {q | shadowPoint q ∈ roundDisc c r})
      F.cylinder F.flow_mem
      (p := (L.curve i s, a)) (hL.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩))
      (left_mem_Icc.2 hwin.lt.le) hs σ hσ).2) hy
  refine ⟨k, hk, ?_⟩
  set y := L'.curve j t
  have hyD : discFun c r (y 0, y 1) ≤ 0 := by
    rw [hy]
    exact mem_roundDisc_iff_discFun.1 (F.flow_mem (b - a) (L.curve i s, a) hs)
  have hnear : F.slide 0 =ᶠ[𝓝 y] F.back a := by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin 3) => discFun c r (y 0, y 1) :=
      continuous_discFun.comp (by fun_prop)
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds (hyD.trans_lt F.width_pos))]
      with z hz
    rw [F.slide_eq_back 0 hz, Real.smoothTransition.zero, mul_zero, add_zero]
  have hback : HasFDerivAt (F.back a) (fderiv ℝ (F.slide 0) y) y := by
    rw [hnear.fderiv_eq]
    exact ((F.contDiff_back.comp (contDiff_prodMk_right a)).differentiable (by simp) y).hasFDerivAt
  have hcurve := ((L'.smooth j).differentiable (by simp) t).hasDerivAt
  have hder : deriv (fun v => F.slide 0 (L'.curve j v)) t =
      fderiv ℝ (F.slide 0) y (deriv (L'.curve j) t) :=
    ((hback.congr_of_eventuallyEq hnear).comp_hasDerivAt t hcurve).deriv
  have heq : (fun v => F.toRimFlow.carry (L.curve i v)) =
      fun v => F.back a (F.surface.flow (b - a) (L.curve i v, a)).1 := funext fun v => by
    set q := F.surface.flow (b - a) (L.curve i v, a) with hqdef
    show _ = (F.space (b - a) (F.surface.flow (a - b) (q.1, b))).1
    rw [show ((q.1, b) : SpaceTime) = q from Prod.ext rfl (by simp [hqdef, F.surface.flow_time]),
      hqdef, ← F.surface.flow_add, sub_add_sub_cancel, sub_self, F.surface.flow_zero]
    rfl
  rw [heq, hder, ← map_smul]
  exact hback.comp_hasDerivAt_of_eq s hd hy

theorem isGeneric (hwin : G.IsWindow c r a b) (hL : G.IsSliceAt a L)
    (hL' : G.IsSliceAt b L') (hgen : L.IsGeneric) (hgen' : L'.IsGeneric)
    (hs : ContDiff ℝ ∞ (F.slide 0)) :
    (L'.embedded hs (F.injective_slide 0) (F.injective_fderiv_slide 0)).IsGeneric := by
  set H := L'.embedded hs (F.injective_slide 0) (F.injective_fderiv_slide 0) with hH
  have hout : ∀ (i : Fin L'.numComponents) s, H.shadow i s ∉ roundDisc c r →
      H.shadow i s = L'.shadow i s ∧ deriv (H.shadow i) s = deriv (L'.shadow i) s := by
    intro i s h
    have h0 : 0 < discFun c r (L'.shadow i s) := not_le.1 fun h' =>
      h ((F.slide_mem_roundDisc_iff 0 _).2 (mem_roundDisc_iff_discFun.2 h'))
    have he : H.shadow i =ᶠ[𝓝 s] L'.shadow i := by
      filter_upwards [(continuous_discFun.comp (L'.contDiff_shadow i).continuous).continuousAt
        (x := s) |>.eventually (eventually_gt_nhds h0)] with v hv
      have e : F.slide 0 (L'.curve i v) = L'.curve i v := F.slide_eq_self 0 (by
        have : (0 : ℝ) < discFun c r (L'.curve i v 0, L'.curve i v 1) := hv
        linarith [F.width_pos])
      show ((F.slide 0 (L'.curve i v)) 0, (F.slide 0 (L'.curve i v)) 1) = _
      rw [e]
      rfl
    exact ⟨he.self_of_nhds, he.deriv_eq⟩
  have hin : ∀ p : Fin H.numComponents × ℝ, H.shadow p.1 p.2 ∈ roundDisc c r →
      ∃ q : Fin L.numComponents × ℝ, F.toRimFlow.carry (L.curve q.1 q.2) = H.curve p.1 p.2 ∧
        F.toRimFlow.planeCarry (L.shadow q.1 q.2) = H.shadow p.1 p.2 ∧
        ∃ k : ℝ, 0 < k ∧ k • deriv (H.shadow p.1) p.2 =
          fderiv ℝ F.toRimFlow.planeCarry (L.shadow q.1 q.2) (deriv (L.shadow q.1) q.2) := by
    rintro ⟨i, s⟩ h
    obtain ⟨x, hx⟩ := F.toRimFlow.carry.surjective (H.curve i s)
    have hxD : (x 0, x 1) ∈ roundDisc c r := by
      have := F.toRimFlow.planeProj_carry x
      rw [hx] at this
      exact (F.toRimFlow.planeCarry_mem_iff (planeProj x)).1 (this ▸ h)
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 ((F.mem_iff hwin hL hL' hxD).1
      ⟨L'.curve i s, mem_iUnion.2 ⟨i, s, rfl⟩, hx.symm⟩)
    have hsh : F.toRimFlow.planeCarry (L.shadow j u) = H.shadow i s :=
      (F.toRimFlow.planeProj_carry (L.curve j u)).symm.trans (congrArg planeProj hx)
    obtain ⟨k, hk, hd⟩ := F.forward hwin hL hL' (i := j) (s := u) hxD (j := i) (t := s) hx.symm
    refine ⟨(j, u), hx, hsh, k, hk, ?_⟩
    have h1 := planeCLM.hasFDerivAt.comp_hasDerivAt u hd
    rw [map_smul, show (planeCLM ∘ fun v => F.toRimFlow.carry (L.curve j v)) =
      F.toRimFlow.planeCarry ∘ L.shadow j from
        funext fun v => F.toRimFlow.planeProj_carry (L.curve j v)] at h1
    have hH1 : deriv (H.shadow i) s = planeCLM (deriv (H.curve i) s) :=
      (planeCLM.hasFDerivAt.comp_hasDerivAt s
        ((H.smooth i).differentiable (by simp) s).hasDerivAt).deriv
    rw [hH1]
    exact h1.unique
      ((F.toRimFlow.contDiff_planeCarry.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (((L.contDiff_shadow j).differentiable (by simp) u).hasDerivAt))
  -- two parameters that lift to one are one
  have hone : ∀ p q : Fin H.numComponents × ℝ, ∀ p' q' : Fin L.numComponents × ℝ,
      F.toRimFlow.carry (L.curve p'.1 p'.2) = H.curve p.1 p.2 →
      F.toRimFlow.carry (L.curve q'.1 q'.2) = H.curve q.1 q.2 →
      p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 → SameParam p' q' → p = q := by
    intro p q p' q' hp hq hpI hqI h
    rw [L.curve_eq_of_sameParam h, hp] at hq
    exact H.eq_of_sameParam_of_mem hpI hqI (H.eq_imp _ _ _ _ hq)
  refine ⟨fun i s => ?_, fun p q r' hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · by_cases h : H.shadow i s ∈ roundDisc c r
    · obtain ⟨q, -, -, k, -, hd⟩ := hin (i, s) h
      intro h0
      rw [h0, smul_zero] at hd
      exact hgen.immersed q.1 q.2
        ((F.toRimFlow.injective_fderiv_planeCarry _) (hd.symm.trans (map_zero _).symm))
    · rw [(hout i s h).2]
      exact hgen'.immersed i s
  · by_cases h : H.shadow p.1 p.2 ∈ roundDisc c r
    · obtain ⟨p', hp', hps, -⟩ := hin p h
      obtain ⟨q', hq', hqs, -⟩ := hin q (hpq ▸ h)
      obtain ⟨t', ht', hts, -⟩ := hin r' (hpr ▸ h)
      rcases hgen.sameParam_or
        (F.toRimFlow.planeCarry.injective (hps.trans (hpq.trans hqs.symm)))
        (F.toRimFlow.planeCarry.injective (hps.trans (hpr.trans hts.symm))) with e | e | e
      exacts [.inl (hone p q p' q' hp' hq' hp hq e), .inr (.inl (hone p r' p' t' hp' ht' hp hr e)),
        .inr (.inr (hone q r' q' t' hq' ht' hq hr e))]
    · exact hgen'.double p q r' hp hq hr
        ((hout p.1 p.2 h).1.symm.trans (hpq.trans (hout q.1 q.2 (hpq ▸ h)).1))
        ((hout p.1 p.2 h).1.symm.trans (hpr.trans (hout r'.1 r'.2 (hpr ▸ h)).1))
  · by_cases h : H.shadow p.1 p.2 ∈ roundDisc c r
    · obtain ⟨p', hp', hps, k, hk, hkp⟩ := hin p h
      obtain ⟨q', hq', hqs, l, hl, hlq⟩ := hin q (hpq ▸ h)
      have hsh : L.shadow p'.1 p'.2 = L.shadow q'.1 q'.2 :=
        F.toRimFlow.planeCarry.injective (hps.trans (hpq.trans hqs.symm))
      have hx := hgen.planeCross_ne_zero
        (fun e => hne (hone p q p' q' hp' hq' hp hq e)) hsh
      rw [← hsh] at hlq
      set D := fderiv ℝ F.toRimFlow.planeCarry (L.shadow p'.1 p'.2)
      set v := deriv (L.shadow p'.1) p'.2
      set w := deriv (L.shadow q'.1) q'.2
      intro h0
      have h00 : Link.planeCross (D v) (D w) = 0 := by
        rw [← hkp, ← hlq]
        simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0 ⊢
        linear_combination (k * l) * h0
      have hv : D v ≠ 0 := fun e => hgen.immersed p'.1 p'.2
        ((F.toRimFlow.injective_fderiv_planeCarry _) (e.trans (map_zero _).symm))
      have hsq : 0 < (D v).1 ^ 2 + (D v).2 ^ 2 := by
        by_contra hle
        refine hv (Prod.ext ?_ ?_) <;>
          simp <;> nlinarith [sq_nonneg (D v).1, sq_nonneg (D v).2]
      have hw : D w = (((D v).1 * (D w).1 + (D v).2 * (D w).2) /
          ((D v).1 ^ 2 + (D v).2 ^ 2)) • D v := by
        simp only [Link.planeCross] at h00
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
        · linear_combination -(D v).2 * h00
        · linear_combination (D v).1 * h00
      rw [← map_smul] at hw
      rw [(F.toRimFlow.injective_fderiv_planeCarry _) hw] at hx
      refine hx ?_
      simp only [Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · obtain ⟨e1, e2⟩ := hout p.1 p.2 h
      obtain ⟨e1', e2'⟩ := hout q.1 q.2 (hpq ▸ h)
      rw [e2, e2']
      exact hgen'.transverse p q hp hq hne (e1.symm.trans (hpq.trans e1'))

end SpliceFlows

/-- **A window without critical points has a splice next to its last slice.** -/
theorem IsWindow.nonempty_splice (hwin : G.IsWindow c r a b)
    (hreg : ∀ p ∈ G.columnPiece c r a b, ¬ G.IsCriticalPoint p)
    (hL : G.IsSliceAt a L) (hL' : G.IsSliceAt b L') (hgen : L.IsGeneric) (hgen' : L'.IsGeneric) :
    Nonempty (G.Splice c r a b L L') := by
  obtain ⟨F⟩ := hwin.exists_spliceFlows hreg
  have hr := hwin.radius_pos
  have hsq : 0 < r ^ 2 - F.width := sub_pos.2 F.width_lt
  exact ⟨{
    core := √(r ^ 2 - F.width)
    core_pos := Real.sqrt_pos.2 hsq
    core_lt := (Real.sqrt_lt' hr).2 (by linarith [F.width_pos])
    slide := F.slide
    contDiff_slide := F.contDiff_slide
    injective_slide := F.injective_slide
    injective_fderiv_slide := F.injective_fderiv_slide
    slide_of_notMem := fun τ x hx => F.slide_eq_self τ (by
      have h : r ^ 2 - F.width ≤ (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 :=
        (Real.sq_sqrt hsq.le).symm.trans_le (not_lt.1 hx)
      simp only [discFun]
      linarith)
    slide_one := F.slide_one
    carry := F.toRimFlow.carry
    planeCarry := F.toRimFlow.planeCarry
    exists_isotopy := F.toRimFlow.exists_isotopy
    planeProj_carry := F.toRimFlow.planeProj_carry
    image_roundDisc := F.toRimFlow.image_roundDisc
    carry_lt := fun x y => F.toRimFlow.carry_lt hwin.lt
    mem_iff := fun x => F.mem_iff hwin hL hL'
    forward := fun i s hs j t => F.forward hwin hL hL' hs
    carry_rim := fun ξ hξ hmem => F.toRimFlow.carry_rim hwin hL' hξ hmem
    isGeneric := F.isGeneric hwin hL hL' hgen hgen' _ }⟩

end Canon.LinkCobordism

end
