import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chart
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Knot.Cobordism.CriticalPoint

/-!
# Cobordisms sheared in time

For a function `B` on space-time and a small number `δ` the shear `(x, t) ↦ (x, t + δ B (x, t))`
carries a cobordism to an isotopic one. Its critical points are the images of the points at which
`t + δ B` is stationary on the first surface; so a point that is regular stays
regular for small `δ`.

## Main definitions

* `Canon.timeShear B δ`: the displacement `p ↦ (0, δ B p)`;
* `Canon.LinkCobordism.IsShearCritical B δ p`: `t + δ B` is stationary on the surface at `p`.

## Main results

* `Canon.LinkCobordism.IsShifted.isCriticalPoint_timeShear_iff`;
* `Canon.LinkCobordism.eventually_not_isShearCritical`;
* `Canon.LinkCobordism.eventually_forall_isShearCritical_mem`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

/-- The displacement that moves the time by `δ` times `B`. -/
def timeShear (B : SpaceTime → ℝ) (δ : ℝ) : SpaceTime → SpaceTime := fun p => (0, δ * B p)

variable {B : SpaceTime → ℝ}

@[simp] theorem timeShear_fst (B : SpaceTime → ℝ) (δ : ℝ) (p : SpaceTime) :
    (timeShear B δ p).1 = 0 := rfl

@[simp] theorem timeShear_snd (B : SpaceTime → ℝ) (δ : ℝ) (p : SpaceTime) :
    (timeShear B δ p).2 = δ * B p := rfl

/-- The derivative of a shear of the time. -/
theorem fderiv_timeShear_apply (hB : Differentiable ℝ B) (δ : ℝ) (p v : SpaceTime) :
    fderiv ℝ (timeShear B δ) p v = (0, δ * fderiv ℝ B p v) := by
  have h : HasFDerivAt (timeShear B δ)
      ((0 : SpaceTime →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod (δ • fderiv ℝ B p)) p :=
    (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) p).prodMk ((hB p).hasFDerivAt.const_mul δ)
  rw [h.fderiv]
  simp

/-- Small shears of the time are small shifts. -/
theorem eventually_isSmallShift_timeShear (hB : ContDiff ℝ ∞ B) (hc : HasCompactSupport B)
    (hends : ∀ p : SpaceTime, p.2 = 0 ∨ p.2 = 1 → B p = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsSmallShift ε (timeShear B δ) := by
  refine eventually_isSmallShift (contDiff_const.prodMk
    (contDiff_fst.mul (hB.comp contDiff_snd))) ?_ hc ?_ ?_ hε
  · funext p
    simp [timeShear]
  · intro δ q hq
    simp [timeShear, image_eq_zero_of_notMem_tsupport hq]
  · intro δ x
    simp [timeShear, hends (x, 0) (.inl rfl), hends (x, 1) (.inr rfl)]

namespace LinkCobordism

variable {L₀ L₁ : Link} {S G : LinkCobordism L₀ L₁} {p : SpaceTime}

/-- The function `t + δ B` is stationary on the surface at the point. -/
def IsShearCritical (S : LinkCobordism L₀ L₁) (B : SpaceTime → ℝ) (δ : ℝ) (p : SpaceTime) :
    Prop :=
  ∀ v ∈ tangentSpan S.carrier p, v.2 + δ * fderiv ℝ B p v = 0

/-- Without shear these are the critical points. -/
theorem isShearCritical_zero_iff (hp : p ∈ S.carrier) :
    S.IsShearCritical B 0 p ↔ S.IsCriticalPoint p := by
  simp [IsShearCritical, IsCriticalPoint, hp]

/-- The critical points of a sheared surface are the images of the stationary points of
`t + δ B`. -/
theorem IsShifted.isCriticalPoint_timeShear_iff {δ ε : ℝ} (hG : S.IsShifted (timeShear B δ) G)
    (hv : IsSmallShift ε (timeShear B δ)) (hε : ε ≤ 1 / 2) (hB : Differentiable ℝ B)
    (hp : p ∈ S.carrier) :
    G.IsCriticalPoint (p + timeShear B δ p) ↔ S.IsShearCritical B δ p := by
  refine ⟨fun h v hvm => ?_, fun h => ⟨hG.carrier_eq ▸ mem_image_of_mem _ hp, fun v hvm => ?_⟩⟩
  · have := h.2 (v + fderiv ℝ (timeShear B δ) p v) (by
      rw [hG.carrier_eq]
      exact (hv.mem_tangentSpan_image_iff hε).2 ⟨v, hvm, rfl⟩)
    simpa [fderiv_timeShear_apply hB] using this
  · rw [hG.carrier_eq] at hvm
    obtain ⟨u, hu, rfl⟩ := (hv.mem_tangentSpan_image_iff hε).1 hvm
    simpa [fderiv_timeShear_apply hB] using h u hu

/-- Near a point with a continuous tangent vector that rises in time no small shear has a
stationary point. -/
theorem eventually_not_isShearCritical_of_field (hB : ContDiff ℝ ∞ B) {v : SpaceTime → SpaceTime}
    (hv : ContinuousWithinAt v S.carrier p) (hne : (v p).2 ≠ 0)
    (hmem : ∀ᶠ q in 𝓝[S.carrier] p, v q ∈ tangentSpan S.carrier q) :
    ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p, ¬ S.IsShearCritical B x.1 x.2 := by
  have hsnd : Tendsto (Prod.snd : ℝ × SpaceTime → SpaceTime) (𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p)
      (𝓝 p) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hd : Tendsto (fun x : ℝ × SpaceTime => fderiv ℝ B x.2 (v x.2))
      (𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p) (𝓝 (fderiv ℝ B p (v p))) := by
    have hf : Tendsto (fun x : ℝ × SpaceTime => fderiv ℝ B x.2)
        (𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p) (𝓝 (fderiv ℝ B p)) :=
      ((hB.continuous_fderiv (by simp)).tendsto p).comp hsnd
    exact isBoundedBilinearMap_apply.continuous.tendsto _ |>.comp
      (hf.prodMk_nhds (hv.tendsto.comp tendsto_snd))
  have ht : Tendsto (fun x : ℝ × SpaceTime => (v x.2).2 + x.1 * fderiv ℝ B x.2 (v x.2))
      (𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p) (𝓝 (v p).2) := by
    simpa using ((continuous_snd.tendsto _).comp (hv.tendsto.comp tendsto_snd)).add
      (tendsto_fst.mul hd)
  filter_upwards [ht.eventually_ne hne, tendsto_snd.eventually hmem] with x hx hm h
  exact hx (h _ hm)

/-- A regular point inside the slab stays regular for small shears, and so do its neighbours. -/
theorem eventually_not_isShearCritical (hB : ContDiff ℝ ∞ B) (hp : p ∈ S.carrier)
    (hint : p.2 ∈ Ioo (0 : ℝ) 1) (hreg : ¬ S.IsCriticalPoint p) :
    ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p, ¬ S.IsShearCritical B x.1 x.2 := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp hint
  obtain ⟨hdom, hpθ⟩ := (θ i).right_inv p hi hp
  obtain ⟨u, hu⟩ : ∃ u, (fderiv ℝ (θ i).toFun ((θ i).inv p) u).2 ≠ 0 := by
    by_contra hne
    push Not at hne
    refine hreg ⟨hp, fun v hv => ?_⟩
    rw [← hpθ, (θ i).tangentSpan_eq hdom] at hv
    obtain ⟨w, rfl⟩ := hv
    exact hne w
  have hmem : ∀ᶠ q in 𝓝[S.carrier] p, q ∈ (θ i).source ∧ q ∈ S.carrier :=
    (eventually_nhdsWithin_of_eventually_nhds ((θ i).isOpen_source.mem_nhds hi)).and
      self_mem_nhdsWithin
  refine eventually_not_isShearCritical_of_field hB
    (v := fun q => fderiv ℝ (θ i).toFun ((θ i).inv q) u) ?_ hu ?_
  · have hc : ContinuousAt (fun y => fderiv ℝ (θ i).toFun y u) ((θ i).inv p) :=
      (((θ i).contDiffAt_toFun hdom).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact (hc.comp ((θ i).contDiffAt_inv hi).continuousAt).continuousWithinAt
  · filter_upwards [hmem] with q ⟨hq, hqS⟩
    obtain ⟨hd, hqθ⟩ := (θ i).right_inv q hq hqS
    have hspan := (θ i).tangentSpan_eq hd
    rw [hqθ] at hspan
    rw [hspan]
    exact ⟨u, rfl⟩

/-- Where the upward vector is tangent to the surface no small shear has a stationary point. -/
theorem eventually_not_isShearCritical_of_upward (hB : ContDiff ℝ ∞ B)
    (hup : ∀ᶠ q in 𝓝[S.carrier] p, ((0, 1) : SpaceTime) ∈ tangentSpan S.carrier q) :
    ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[S.carrier] p, ¬ S.IsShearCritical B x.1 x.2 :=
  eventually_not_isShearCritical_of_field hB (v := fun _ => ((0, 1) : SpaceTime))
    continuousWithinAt_const one_ne_zero hup

/-- Where `t + δ B` has a local extremum on the surface inside the slab it is stationary. -/
theorem isShearCritical_of_isLocalExtrOn (hB : Differentiable ℝ B) {δ : ℝ} (hp : p ∈ S.carrier)
    (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (hext : IsLocalExtrOn (fun q : SpaceTime => q.2 + δ * B q) S.carrier p) :
    S.IsShearCritical B δ p := by
  obtain ⟨n, θ, hθ⟩ := S.exists_surfaceCharts
  obtain ⟨i, hi⟩ := hθ p hp hint
  obtain ⟨hdom, hpθ⟩ := (θ i).right_inv p hi hp
  intro v hv
  rw [← hpθ, (θ i).tangentSpan_eq hdom] at hv
  obtain ⟨u, rfl⟩ := hv
  set φ := (θ i).toFun
  set y := (θ i).inv p
  have ht : Tendsto φ (𝓝 y) (𝓝[S.carrier] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpθ ▸ ((θ i).contDiffAt_toFun hdom).continuousAt, ?_⟩
    filter_upwards [(θ i).isOpen_dom.mem_nhds hdom] with w hw using ((θ i).mapsTo w hw).2.1
  have hloc : IsLocalExtr (fun w => (φ w).2 + δ * B (φ w)) y := by
    have hext' : IsExtrFilter (fun q : SpaceTime => q.2 + δ * B q) (𝓝[S.carrier] p) (φ y) :=
      hpθ.symm ▸ hext
    exact hext'.comp_tendsto ht
  have hφ := (((θ i).contDiffAt_toFun hdom).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun w => (φ w).2 + δ * B (φ w))
      ((ContinuousLinearMap.snd ℝ _ ℝ + δ • fderiv ℝ B p).comp (fderiv ℝ φ y)) y := by
    have h0 : HasFDerivAt (fun q : SpaceTime => q.2 + δ * B q)
        (ContinuousLinearMap.snd ℝ _ ℝ + δ • fderiv ℝ B p) (φ y) := by
      rw [hpθ]
      exact hasFDerivAt_snd.add ((hB p).hasFDerivAt.const_mul δ)
    exact h0.comp y hφ
  have h0 := hloc.hasFDerivAt_eq_zero hd
  simpa using DFunLike.congr_fun h0 u

/-- Over a compact part of the surface the stationary points of all small positive shears are
among given points when this is so near each of its points. -/
theorem eventually_forall_isShearCritical_mem {P : Set SpaceTime} (hP : IsCompact P)
    {A : Set SpaceTime}
    (hloc : ∀ p ∈ P, p ∈ S.carrier →
      ∀ᶠ x in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[S.carrier] p, S.IsShearCritical B x.1 x.2 → x.2 ∈ A) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ P, q ∈ S.carrier → S.IsShearCritical B δ q → q ∈ A := by
  refine (hP.inter_right S.isCompact.isClosed).induction_on
    (p := fun s => ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ s, S.IsShearCritical B δ q → q ∈ A)
    (Eventually.of_forall fun δ q hq => absurd hq (notMem_empty q))
    (fun s t hst h => h.mono fun δ hδ q hq => hδ q (hst hq))
    (fun s t hs ht => (hs.and ht).mono fun δ hδ q hq => hq.elim (hδ.1 q) (hδ.2 q))
    (fun p hp => ?_) |>.mono fun δ hδ q hq hqS => hδ q ⟨hq, hqS⟩
  obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 (hloc p hp.1 hp.2)
  refine ⟨{q | pb q} ∩ (P ∩ S.carrier), ?_,
    hpa.mono fun δ hδ q hq => h hδ hq.1⟩
  exact inter_mem (nhdsWithin_mono p inter_subset_right hpb) self_mem_nhdsWithin

end LinkCobordism

end Canon
