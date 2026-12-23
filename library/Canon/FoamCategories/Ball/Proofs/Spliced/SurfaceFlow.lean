/-
Flows that keep a surface where their velocity is tangent to it.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Motion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Orientation

/-!
# Flows along a surface

A flow of space-time at unit speed in time whose velocity is tangent to a cobordism over an open
set keeps the orbits in that set on the surface, and carries the slices forwards.

## Main definitions

* `Canon.LinkCobordism.SurfaceFlow`: such a flow.

## Main results

* `Canon.LinkCobordism.SurfaceFlow.mem_of_orbit`: orbits in the open set stay on the surface.
* `Canon.LinkCobordism.SurfaceFlow.mem_of_cylinder`: so do orbits in a kept set in it.
* `Canon.LinkCobordism.SurfaceFlow.exists_forward`: slices are carried forwards.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A flow at unit speed in time, tangent to the surface over an open set. -/
structure SurfaceFlow (T : LinkCobordism L₀ L₁) (O : Set SpaceTime) where
  /-- The flow. -/
  flow : ℝ → SpaceTime → SpaceTime
  /-- The velocity in space. -/
  velocity : SpaceTime → EuclideanSpace ℝ (Fin 3)
  contDiff_velocity : ContDiff ℝ ∞ velocity
  contDiff_flow : ContDiff ℝ ∞ fun z : ℝ × SpaceTime => flow z.1 z.2
  flow_zero : ∀ p, flow 0 p = p
  flow_add : ∀ s t p, flow (s + t) p = flow s (flow t p)
  hasDerivAt_flow : ∀ p t, HasDerivAt (fun v => flow v p) (velocity (flow t p), 1) t
  flow_time : ∀ t p, (flow t p).2 = p.2 + t
  isOpen : IsOpen O
  tangent : ∀ p ∈ T.carrier, p ∈ O → ((velocity p, 1) : SpaceTime) ∈ tangentSpan T.carrier p

namespace SurfaceFlow

variable {T : LinkCobordism L₀ L₁} {O : Set SpaceTime} (F : T.SurfaceFlow O) {a b : ℝ}

theorem continuous_orbit (p : SpaceTime) : Continuous fun σ => F.flow (σ - p.2) p :=
  F.contDiff_flow.continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)

theorem flow_orbit (p : SpaceTime) (σ τ : ℝ) :
    F.flow (τ - (F.flow (σ - p.2) p).2) (F.flow (σ - p.2) p) = F.flow (τ - p.2) p := by
  rw [F.flow_time, ← F.flow_add]
  congr 1
  ring

/-- Near the points of an orbit that are on the surface and in the open set it stays on it. -/
theorem eventually_mem {p : SpaceTime} (ht : p.2 ∈ Ioo (0 : ℝ) 1) (hp : p ∈ T.carrier)
    (hO : p ∈ O) : ∀ᶠ v in 𝓝 0, F.flow v p ∈ T.carrier := by
  refine T.eventually_mem_of_tangent (γ := fun v => F.flow v p)
    (U := fun z => ((F.velocity z.2, 1) : SpaceTime))
    (((F.contDiff_velocity.prodMk contDiff_const).of_le (by simp)).comp contDiff_snd).contDiffAt
    (by simpa [F.flow_zero] using ht) (by simpa [F.flow_zero] using hp)
    (Eventually.of_forall (F.hasDerivAt_flow p)) ?_
  filter_upwards [continuousAt_snd.eventually
    (F.isOpen.mem_nhds (show F.flow 0 p ∈ O by rwa [F.flow_zero]))] with z hz hzT
  exact F.tangent _ hzT hz

/-- An orbit in the open set from an inner time stays on the surface. -/
theorem mem_of_orbit_inner (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) {p : SpaceTime}
    (hp : p ∈ T.carrier) (ht : p.2 ∈ Ioo a b)
    (hO : ∀ σ ∈ Icc a b, F.flow (σ - p.2) p ∈ O) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    F.flow (σ - p.2) p ∈ T.carrier := by
  set γ : ℝ → SpaceTime := fun σ => F.flow (σ - p.2) p
  have hc : Continuous γ := F.continuous_orbit p
  have key : ∀ σ ∈ Ioo a b, γ σ ∈ T.carrier := fun σ hσ => by
    refine (isPreconnected_Ioo.induction₂ (fun s t => γ s ∈ T.carrier ↔ γ t ∈ T.carrier)
      (fun s hs => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ht hσ).1
      (by simpa [γ, F.flow_zero] using hp)
    by_cases hsT : γ s ∈ T.carrier
    · have htime : (γ s).2 ∈ Ioo (0 : ℝ) 1 := by
        simp only [γ, F.flow_time, add_sub_cancel]
        exact ⟨(hsub (left_mem_Icc.2 hab.le)).1.trans_lt hs.1,
          hs.2.trans_le (hsub (right_mem_Icc.2 hab.le)).2⟩
      have hev := (show Tendsto (fun v => v - s) (𝓝 s) (𝓝 0) by
        simpa using (continuous_id.sub continuous_const).tendsto (f := fun v => v - s) s).eventually
        (F.eventually_mem htime hsT (hO s (Ioo_subset_Icc_self hs)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with t ht'
      refine iff_of_true hsT ?_
      show F.flow (t - p.2) p ∈ T.carrier
      rwa [show t - p.2 = t - s + (s - p.2) by ring, F.flow_add]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
        (T.isCompact.isClosed.isOpen_compl.mem_nhds hsT))] with t ht'
      exact iff_of_false hsT ht'
  rw [← closure_Ioo hab.ne] at hσ
  exact T.isCompact.isClosed.closure_subset_iff.2 (image_subset_iff.2 key)
    (image_closure_subset_closure_image hc ⟨σ, hσ, rfl⟩)

/-- Near an orbit in the open set the orbits lie in it. -/
theorem eventually_orbit_mem {p : SpaceTime} (hO : ∀ σ ∈ Icc a b, F.flow (σ - p.2) p ∈ O) :
    ∀ᶠ q in 𝓝 p, ∀ σ ∈ Icc a b, F.flow (σ - q.2) q ∈ O :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ =>
    ((F.contDiff_flow.continuous.comp ((continuous_snd.sub continuous_fst.snd).prodMk
      continuous_fst)).continuousAt (x := (p, σ))).eventually (F.isOpen.mem_nhds (hO σ hσ))

/-- An orbit in the open set stays on the surface. -/
theorem mem_of_orbit (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) {p : SpaceTime}
    (hp : p ∈ T.carrier) (ht : p.2 ∈ Icc a b)
    (hO : ∀ σ ∈ Icc a b, F.flow (σ - p.2) p ∈ O) {σ : ℝ} (hσ : σ ∈ Icc a b) :
    F.flow (σ - p.2) p ∈ T.carrier := by
  have hnear : ∃ᶠ q in 𝓝 p, q ∈ T.carrier ∧ q.2 ∈ Ioo a b := by
    have h0 := hsub (left_mem_Icc.2 hab.le)
    have h1 := hsub (right_mem_Icc.2 hab.le)
    by_cases hend : p.2 ∈ Ioo (0 : ℝ) 1
    · have hfr : ∃ᶠ v in 𝓝 (0 : ℝ), p.2 + v ∈ Ioo a b := by
        have hcl : p.2 ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
        have hs : Tendsto (fun s => s - p.2) (𝓝 p.2) (𝓝 0) := by
          simpa using (continuous_id.sub continuous_const).tendsto (f := fun s => s - p.2) p.2
        exact hs.frequently ((mem_closure_iff_frequently.1 hcl).mono fun s hs => by
          rwa [add_sub_cancel])
      have hev := F.eventually_mem hend hp (by simpa [F.flow_zero] using hO p.2 ht)
      have hlim : Tendsto (fun v => F.flow v p) (𝓝 0) (𝓝 p) := by
        simpa [ContinuousAt, F.flow_zero] using (F.hasDerivAt_flow p 0).continuousAt
      exact hlim.frequently ((hfr.and_eventually hev).mono fun v hv =>
        ⟨hv.2, by simpa [F.flow_time] using hv.1⟩)
    · have hp01 := T.mem_slab p hp
      refine ((T.frequently_time_mem_Ioo hp).and_eventually
        (continuousAt_snd.eventually (Ioo_mem_nhds (a := p.2 - (b - a)) (b := p.2 + (b - a))
          (by linarith) (by linarith)))).mono fun q hq => ⟨hq.1.1, ?_⟩
      rcases not_and_or.1 hend with he | he
      · have : p.2 = 0 := le_antisymm (not_lt.1 he) hp01.1
        constructor <;> linarith [hq.1.2.1, hq.2.2, ht.1, h0.1]
      · have : p.2 = 1 := le_antisymm hp01.2 (not_lt.1 he)
        constructor <;> linarith [hq.1.2.2, hq.2.1, ht.2, h1.2]
  exact T.isCompact.isClosed.mem_of_frequently_of_tendsto
    ((hnear.and_eventually (F.eventually_orbit_mem hO)).mono fun q hq =>
      F.mem_of_orbit_inner hab hsub hq.1.1 hq.1.2 hq.2 hσ)
    ((F.contDiff_flow.continuous.comp
      ((continuous_const.sub continuous_snd).prodMk continuous_id)).tendsto p)

/-- Orbits in a kept set in which the surface lies in the open set stay on it. -/
theorem mem_of_cylinder (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) {D : Set SpaceTime}
    (hD : ∀ q ∈ T.carrier, q.2 ∈ Icc a b → q ∈ D → q ∈ O)
    (hkeep : ∀ t, ∀ q ∈ D, F.flow t q ∈ D)
    {p : SpaceTime} (hp : p ∈ T.carrier) (ht : p.2 ∈ Icc a b) (hpD : p ∈ D) :
    ∀ σ ∈ Icc a b, F.flow (σ - p.2) p ∈ T.carrier ∧ F.flow (σ - p.2) p ∈ O := by
  set γ : ℝ → SpaceTime := fun σ => F.flow (σ - p.2) p
  have hc : Continuous γ := F.continuous_orbit p
  have htime : ∀ σ, (γ σ).2 = σ := fun σ => by simp [γ, F.flow_time]
  have hmemO : ∀ σ ∈ Icc a b, γ σ ∈ T.carrier → γ σ ∈ O := fun σ hσ h =>
    hD _ h ((htime σ).symm ▸ hσ) (hkeep _ _ hpD)
  suffices key : ∀ σ ∈ Icc a b, γ σ ∈ T.carrier from fun σ hσ => ⟨key σ hσ, hmemO σ hσ (key σ hσ)⟩
  intro σ hσ
  refine (isPreconnected_Icc.induction₂ (fun s t => γ s ∈ T.carrier ↔ γ t ∈ T.carrier)
    (fun s hs => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ht hσ).1
    (by simpa [γ, F.flow_zero] using hp)
  by_cases hsT : γ s ∈ T.carrier
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (F.isOpen.mem_nhds (hmemO s hs hsT)))
    have hlt : max a (s - δ / 2) < min b (s + δ / 2) :=
      max_lt (lt_min hab (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (a := s - δ / 2) (b := s + δ / 2)
      (by linarith) (by linarith)), self_mem_nhdsWithin] with t ht' htI
    refine iff_of_true hsT ?_
    have h := F.mem_of_orbit hlt
      ((Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)).trans hsub) hsT
      (σ := t) (by rw [htime]; exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩)
      (fun τ hτ => by
        show F.flow (τ - (F.flow (s - p.2) p).2) _ ∈ O
        rw [F.flow_orbit]
        refine hball ?_
        have h1 := (le_max_right a (s - δ / 2)).trans hτ.1
        have h2 := hτ.2.trans (min_le_right b (s + δ / 2))
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith)
      ⟨max_le htI.1 ht'.1.le, le_min htI.2 ht'.2.le⟩
    simpa only [γ, F.flow_orbit] using h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      (T.isCompact.isClosed.isOpen_compl.mem_nhds hsT))] with t ht'
    exact iff_of_false hsT ht'

variable {L L' : Link}

/-- The velocity of a point of a moved curve. -/
def pushVelocity (v : ℝ) (p w : SpaceTime) : SpaceTime :=
  fderiv ℝ (fun z : ℝ × SpaceTime => F.flow z.1 z.2) (v, p) (0, w)

theorem hasDerivAt_flow_curve (i : Fin L.numComponents) (s v : ℝ) :
    HasDerivAt (fun x => F.flow v (L.curve i x, a))
      (F.pushVelocity v (L.curve i s, a) (deriv (L.curve i) s, 0)) s :=
  ((F.contDiff_flow.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_const s v).prodMk
      (((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a)))

theorem pushVelocity_time (i : Fin L.numComponents) (s v : ℝ) :
    (F.pushVelocity v (L.curve i s, a) (deriv (L.curve i) s, 0)).2 = 0 := by
  have h : HasDerivAt (fun x => (F.flow v (L.curve i x, a)).2)
      (F.pushVelocity v (L.curve i s, a) (deriv (L.curve i) s, 0)).2 s :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt s
      (F.hasDerivAt_flow_curve i s v)
  simp only [F.flow_time] at h
  exact h.unique (hasDerivAt_const s _)

theorem pushVelocity_zero (i : Fin L.numComponents) (s : ℝ) :
    F.pushVelocity 0 (L.curve i s, a) (deriv (L.curve i) s, 0) = (deriv (L.curve i) s, 0) := by
  have h := F.hasDerivAt_flow_curve (L := L) (a := a) i s 0
  simp only [F.flow_zero] at h
  exact h.unique
    (((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a))

theorem pushVelocity_ne_zero (i : Fin L.numComponents) (s v : ℝ) :
    F.pushVelocity v (L.curve i s, a) (deriv (L.curve i) s, 0) ≠ 0 := fun h0 => by
  have hflow : Differentiable ℝ fun p : SpaceTime => F.flow (-v) p :=
    (F.contDiff_flow.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have h := (hflow (F.flow v (L.curve i s, a))).hasFDerivAt.comp_hasDerivAt s
    (F.hasDerivAt_flow_curve i s v)
  rw [h0, map_zero] at h
  have heq : (fun p => F.flow (-v) p) ∘ (fun x => F.flow v (L.curve i x, a)) =
      fun x => (L.curve i x, a) := funext fun x => by
    simp only [comp_apply, ← F.flow_add, neg_add_cancel, F.flow_zero]
  rw [heq] at h
  exact L.deriv_ne_zero i s (congrArg Prod.fst
    ((((L.smooth i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s a)).unique h))

/-- A point of the first slice whose orbit lies in the open set is carried forwards along the
last. -/
theorem exists_forward (hab : a < b) (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') {i : Fin L.numComponents} {s : ℝ}
    (hs : ∀ σ ∈ Icc a b, F.flow (σ - a) (L.curve i s, a) ∈ O)
    {j : Fin L'.numComponents} {t : ℝ}
    (hjt : L'.curve j t = (F.flow (b - a) (L.curve i s, a)).1) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun v => (F.flow (b - a) (L.curve i v, a)).1)
      (k • deriv (L'.curve j) t) s := by
  have hT : ∀ x, ((L.curve i x, a) : SpaceTime) ∈ T.carrier := fun x =>
    hL.1.symm.subset (mem_iUnion.2 ⟨i, x, rfl⟩)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  set q : ℝ → SpaceTime := fun σ => F.flow (σ - a) (L.curve i s, a) with hq
  set v : ℝ → SpaceTime := fun σ =>
    F.pushVelocity (σ - a) (L.curve i s, a) (deriv (L.curve i) s, 0) with hv
  set f : ℝ → SpaceTime := fun σ => (F.velocity (q σ), 1) with hf
  have hmem : ∀ σ ∈ Icc a b, q σ ∈ T.carrier ∧ f σ ∈ tangentSpan T.carrier (q σ) ∧
      v σ ∈ tangentSpan T.carrier (q σ) ∧ LinearIndependent ℝ ![f σ, v σ] := fun σ hσ => by
    have h1 : q σ ∈ T.carrier := F.mem_of_orbit hab hsub (hT s) ha hs hσ
    have hev : ∀ᶠ x in 𝓝 s, F.flow (σ - a) (L.curve i x, a) ∈ T.carrier := by
      have hc : ContinuousAt (fun x => ((L.curve i x, a) : SpaceTime)) s :=
        ((L.smooth i).continuous.prodMk continuous_const).continuousAt
      filter_upwards [hc.eventually (F.eventually_orbit_mem (p := (L.curve i s, a)) hs)] with x hx
      exact F.mem_of_orbit hab hsub (hT x) ha hx hσ
    refine ⟨h1, F.tangent _ h1 (hs σ hσ),
      mem_tangentSpan_of_eventually (γ := fun x => F.flow (σ - a) (L.curve i x, a)) (a := s)
        (F.hasDerivAt_flow_curve i s (σ - a)) hev, LinearIndependent.pair_iff.2 fun x y h => ?_⟩
    have h2 := congrArg Prod.snd h
    simp only [hf, hv, Prod.snd_add, Prod.smul_snd, F.pushVelocity_time, smul_eq_mul, mul_one,
      mul_zero, add_zero, Prod.snd_zero] at h2
    simp only [h2, zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨h2, h.resolve_right (F.pushVelocity_ne_zero i s (σ - a))⟩
  have hqc : Continuous q := F.contDiff_flow.continuous.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)
  have hfc : Continuous f := (F.contDiff_velocity.continuous.comp hqc).prodMk continuous_const
  have hvc : Continuous v := ((F.contDiff_flow.continuous_fderiv (by simp)).comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)).clm_apply continuous_const
  obtain ⟨w, hw2, hw⟩ := hL.2 i s
  have hqa : q a = (L.curve i s, a) := by simp [hq, F.flow_zero]
  have hva : v a = (deriv (L.curve i) s, 0) := by
    simp only [hv, sub_self, F.pushVelocity_zero]
  have hstart : T.IsPositiveFrame (q a) (f a) (v a) := by
    obtain ⟨-, hfa, hvaT, -⟩ := hmem a ha
    have hwT := (T.mem_tangentSpan_of_isPositiveFrame hw).1
    have hspan := T.span_pair_eq_tangentSpan hw
    rw [hqa, hva] at *
    obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1 (hspan.symm ▸ hfa)
    have hα : α * w.2 = 1 := by simpa [hf] using congrArg Prod.snd he
    have hαne : α ≠ 0 := fun h => by simp [h] at hα
    have hwe : α⁻¹ • f a + (-(α⁻¹ * β)) • ((deriv (L.curve i) s, 0) : SpaceTime) = w := by
      rw [← he, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hαne, one_smul, neg_smul,
        add_neg_cancel_right]
    refine (T.isPositiveFrame_of_combination hfa hvaT (a := α⁻¹) (b := -(α⁻¹ * β)) (c := 1)
      (by rwa [one_smul, hwe])).1 ?_
    rw [mul_one, inv_pos]
    exact pos_of_mul_pos_left (hα.symm ▸ one_pos) hw2.le
  have hend : T.IsPositiveFrame (q b) (f b) (v b) :=
    (T.isPositiveFrame_iff_of_path hab.le hqc.continuousOn hfc.continuousOn hvc.continuousOn
      fun σ hσ => ⟨(hmem σ hσ).1, (hmem σ hσ).2.1, (hmem σ hσ).2.2.1, (hmem σ hσ).2.2.2⟩).1 hstart
  obtain ⟨w', hw'2, hw'⟩ := hL'.2 j t
  have hqb : ((L'.curve j t, b) : SpaceTime) = q b :=
    Prod.ext hjt (by simp [hq, F.flow_time])
  rw [hqb] at hw'
  obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1
    ((T.span_pair_eq_tangentSpan hw').symm ▸ (hmem b (right_mem_Icc.2 hab.le)).2.2.1)
  have hvb : (v b).2 = 0 := F.pushVelocity_time i s (b - a)
  have hα : α = 0 := by
    have h := congrArg Prod.snd he
    simp [hvb] at h
    exact h.resolve_right hw'2.ne'
  rw [hα, zero_smul, zero_add] at he
  have hd : HasDerivAt (fun x => (F.flow (b - a) (L.curve i x, a)).1) (v b).1 s :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt s
      (F.hasDerivAt_flow_curve i s (b - a))
  have hβ : β ≠ 0 := fun h => F.pushVelocity_ne_zero (L := L) (a := a) i s (b - a)
    (show v b = 0 by rw [← he, h, zero_smul])
  refine ⟨β, hβ.lt_or_gt.resolve_left fun hneg => ?_, by rwa [← he, Prod.smul_fst] at hd⟩
  -- a negative factor would turn the frame round
  obtain ⟨α', β', he'⟩ := Submodule.mem_span_pair.1
    ((T.span_pair_eq_tangentSpan hend).symm ▸ (T.mem_tangentSpan_of_isPositiveFrame hw').1)
  have hα' : α' = w'.2 := by simpa [hf, hvb] using congrArg Prod.snd he'
  exact T.not_isPositiveFrame_swap hend ((T.isPositiveFrame_of_combination
    (hmem b (right_mem_Icc.2 hab.le)).2.1 (hmem b (right_mem_Icc.2 hab.le)).2.2.1
    (a := α') (b := β') (c := β⁻¹)
    (by rwa [he', ← he, smul_smul, inv_mul_cancel₀ hβ, one_smul])).2
    (mul_neg_of_pos_of_neg (hα' ▸ hw'2) (inv_lt_zero.2 hneg)))

end SurfaceFlow

end Canon.LinkCobordism

end
