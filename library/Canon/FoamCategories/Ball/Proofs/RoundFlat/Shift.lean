/-
Shifts of time of cobordisms flat over a set.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.CriticalPlaces
import Canon.Lemmas.Lasagna.Pole.Image
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Shifts of time

A small function of the plane and time, zero outside a compact part of the open cylinder over the
interior of a set, moves a cobordism flat over the set in time only.  The moved cobordism is
isotopic, again flat, and has a homeomorphic shadow.  Its critical points are the moved points at
which the shifted time is stationary on the first surface.

## Main definitions

* `FloerLinks.EventValues.planeTime`: space-time seen in the plane and time.
* `FloerLinks.EventValues.timeForm`: the differential of the shifted time.
* `FloerLinks.EventValues.IsStationary`: where it vanishes on the surface.

## Main results

* `FloerLinks.EventValues.IsFlatOver.exists_shifted`: the moved cobordism.
* `FloerLinks.EventValues.eventually_stationary_mem`: small shifts make new
  critical points only near the old ones.
-/

noncomputable section

open FoamCat Set Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {h : Trace.Space → ℝ}

/-- Space-time seen in the plane and time. -/
def planeTime : SpaceTime →L[ℝ] Trace.Space :=
  ((((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))).prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

@[simp] theorem planeTime_apply (p : SpaceTime) : planeTime p = (planeProj p.1, p.2) := rfl

/-- The differential of the time shifted by `h`. -/
def timeForm (h : Trace.Space → ℝ) (p : SpaceTime) : SpaceTime →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ + (fderiv ℝ h (planeTime p)).comp planeTime

/-- The shifted time is stationary on the surface at the point. -/
def IsStationary (S : Knot.LinkCobordism X.link Y.link) (h : Trace.Space → ℝ) (p : SpaceTime) :
    Prop :=
  ∀ v ∈ Canon.tangentSpan S.toSlab.carrier p, timeForm h p v = 0

/-- The differential of the shifted time in a parametrisation. -/
theorem fderiv_shiftedTime (hh : ContDiff ℝ ∞ h) (θ : SurfaceChart S.toSlab.carrier)
    {y : ℝ × ℝ} (hy : y ∈ θ.dom) :
    fderiv ℝ (fun v => (θ.toFun v).2 + h (planeTime (θ.toFun v))) y =
      (timeForm h (θ.toFun y)).comp (fderiv ℝ θ.toFun y) := by
  have hd := ((θ.contDiffAt_toFun hy).differentiableAt (by simp)).hasFDerivAt
  have h₁ := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.add
    ((hh.differentiable (by simp) _).hasFDerivAt.comp (θ.toFun y) planeTime.hasFDerivAt)).comp y hd
  exact h₁.fderiv

/-- Stationary points in a parametrisation. -/
theorem isStationary_toFun_iff (hh : ContDiff ℝ ∞ h) (θ : SurfaceChart S.toSlab.carrier)
    {y : ℝ × ℝ} (hy : y ∈ θ.dom) : IsStationary S h (θ.toFun y) ↔
      fderiv ℝ (fun v => (θ.toFun v).2 + h (planeTime (θ.toFun v))) y = 0 := by
  rw [IsStationary, θ.tangentSpan_eq hy, fderiv_shiftedTime hh θ hy]
  exact ⟨fun hs => ContinuousLinearMap.ext fun v => hs _ ⟨v, rfl⟩,
    fun hs => by rintro _ ⟨v, rfl⟩; exact DFunLike.congr_fun hs v⟩

/-- Where the shift is flat, stationary points are critical. -/
theorem isStationary_iff_of_fderiv_eq_zero {p : SpaceTime} (hp : p ∈ S.toSlab.carrier)
    (h0 : fderiv ℝ h (planeTime p) = 0) : IsStationary S h p ↔ S.toSlab.IsCriticalPoint p := by
  rw [IsStationary, timeForm, h0, ContinuousLinearMap.zero_comp, add_zero]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

/-- A small shift of time is the end of an isotopy that fixes where it vanishes. -/
theorem exists_timeShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsmall : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) :
    ∃ ψ : ℝ → (E × ℝ) ≃ₘ⟮𝓘(ℝ, E × ℝ), 𝓘(ℝ, E × ℝ)⟯ (E × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E × ℝ) => ψ p.1 p.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ x, ψ 1 x = (x.1, x.2 + g x)) ∧ ∀ u x, g x = 0 → ψ u x = x := by
  obtain ⟨T, U, hT, hU, hUT, hTU, hT0, hT1, hfix⟩ :=
    Canon.exists_isotopy_of_small (X := fun x => ((0 : E), g x)) (contDiff_const.prodMk hg)
      fun x => by
        refine NNReal.coe_le_coe.1 ?_
        rw [((hasFDerivAt_const (0 : E) x).prodMk
          (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
        refine le_trans ?_ ((hsmall x).trans_eq (by simp))
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
          simpa [Prod.norm_def] using (fderiv ℝ g x).le_opNorm v
  refine ⟨fun u => ⟨⟨T u, U u, hUT u, hTU u⟩,
    contMDiff_iff_contDiff.2 (hT.comp (contDiff_const.prodMk contDiff_id)),
    contMDiff_iff_contDiff.2 (hU.comp (contDiff_const.prodMk contDiff_id))⟩, hT, hT0,
    fun x => ?_, fun u x hx => hfix u x (by simp [hx])⟩
  show T 1 x = _
  rw [hT1]
  exact Prod.ext (add_zero _) rfl

/-- A diffeomorphism fixing outside a set takes no outside point from inside. -/
theorem apply_mem_iff_of_fixed {α : Type*} {e : α → α} (he : Function.Injective e) {A : Set α}
    (hfix : ∀ x ∉ A, e x = x) (x : α) : e x ∈ A ↔ x ∈ A := by
  refine ⟨fun hA => by_contra fun hx => hx (hfix x hx ▸ hA), fun hx => by_contra fun hA => hA ?_⟩
  rw [he (hfix _ hA)]
  exact hx

namespace IsFlatOver

/-- **A shift of time of a flat cobordism.** -/
theorem exists_shifted (hS : IsFlatOver S V z₀) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsub : tsupport h ⊆ interior V ×ˢ Ioo (0 : ℝ) 1) (hsmall : ∀ x, ‖fderiv ℝ h x‖ ≤ 1 / 2) :
    ∃ R : Knot.LinkCobordism X.link Y.link, S.IsotopicB R ∧ IsFlatOver R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      (∀ p, R.toSlab.IsCriticalPoint p → ∃ q ∈ S.toSlab.carrier, q.2 ∈ Ioo (0 : ℝ) 1 ∧
        p = (q.1, q.2 + h (planeTime q)) ∧ IsStationary S h q) ∧
      ∀ (θ : SurfaceChart S.toSlab.carrier), ∀ y ∈ θ.dom,
        fderiv ℝ (fun v => (θ.toFun v).2 + h (planeTime (θ.toFun v))) y = 0 →
        Function.Injective
          (fderiv ℝ (fderiv ℝ fun v => (θ.toFun v).2 + h (planeTime (θ.toFun v))) y) →
        R.toSlab.IsNondegenerateCriticalPoint
          ((θ.toFun y).1, (θ.toFun y).2 + h (planeTime (θ.toFun y))) := by
  classical
  have hvan : ∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, h x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hsub h')
  -- the shift in space-time
  have hg : ContDiff ℝ ∞ (h ∘ planeTime) := hh.comp planeTime.contDiff
  have hgsmall : ∀ p, ‖fderiv ℝ (h ∘ planeTime) p‖ ≤ 1 / 2 := fun p => by
    rw [fderiv_comp p (hh.differentiable (by simp) _) planeTime.differentiableAt,
      planeTime.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hsmall _))
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, planeTime_apply]
    simp only [planeProj, Prod.norm_def, max_le_iff]
    exact ⟨⟨(PiLp.norm_apply_le v.1 0).trans (le_max_left _ _),
      (PiLp.norm_apply_le v.1 1).trans (le_max_left _ _)⟩, le_max_right _ _⟩
  obtain ⟨ψ, hψ, hψ0, hψ1, hψfix⟩ := exists_timeShift hg hgsmall
  -- it rests near the ends
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ > 0, ∀ x ∈ tsupport h, x.2 ∈ Icc δ (1 - δ) := by
    obtain hne | hne := (tsupport h).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun x hx => absurd hx (hne ▸ notMem_empty x)⟩
    obtain ⟨a, ha, hamin⟩ := hc.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨b, hb, hbmax⟩ := hc.exists_isMaxOn hne continuous_snd.continuousOn
    exact ⟨min a.2 (1 - b.2), lt_min (hsub ha).2.1 (sub_pos.2 (hsub hb).2.2), fun x hx =>
      ⟨(min_le_left _ _).trans (hamin hx), by
        linarith [show x.2 ≤ b.2 from hbmax hx, min_le_right a.2 (1 - b.2)]⟩⟩
  have hends : ∀ u (p : SpaceTime), p.2 < δ ∨ 1 - δ < p.2 → ψ u p = p := fun u p hp => by
    refine hψfix u p (image_eq_zero_of_notMem_tsupport (f := h) fun hx => ?_)
    have := hδ0 _ hx
    rcases hp with hp | hp
    exacts [absurd this.1 (not_le.2 hp), absurd this.2 (not_le.2 hp)]
  obtain ⟨R, hR, -, hiso⟩ := S.exists_isotopic_image ψ hψ hψ0 hδ hends
  set e : SpaceTime ≃ SpaceTime := (ψ 1).toEquiv
  have he : ∀ q, e q = (q.1, q.2 + h (planeTime q)) := hψ1
  have hefix : ∀ q, planeTime q ∉ interior V ×ˢ Ioo (0 : ℝ) 1 → e q = q := fun q hq =>
    (he q).trans (by rw [hvan _ hq, add_zero])
  have hin : ∀ q, planeTime (e q) ∈ interior V ×ˢ Ioo (0 : ℝ) 1 ↔
      planeTime q ∈ interior V ×ˢ Ioo (0 : ℝ) 1 :=
    apply_mem_iff_of_fixed (A := planeTime ⁻¹' (interior V ×ˢ Ioo (0 : ℝ) 1)) e.injective hefix
  have hslab : ∀ q, ((e q).2 ∈ Icc (0 : ℝ) 1 ↔ q.2 ∈ Icc (0 : ℝ) 1) ∧
      ((e q).2 ∈ Ioo (0 : ℝ) 1 ↔ q.2 ∈ Ioo (0 : ℝ) 1) := fun q => by
    by_cases hq : planeTime q ∈ interior V ×ˢ Ioo (0 : ℝ) 1
    · exact ⟨iff_of_true (Ioo_subset_Icc_self ((hin q).2 hq).2) (Ioo_subset_Icc_self hq.2),
        iff_of_true ((hin q).2 hq).2 hq.2⟩
    · rw [hefix q hq]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hsurf : R.toSlab.carrier = e '' S.toSlab.carrier := by
    simp only [Knot.LinkCobordism.carrier_toSlab, Knot.LinkCobordism.surface, hR]
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, ⟨hq, (hslab q).1.1 hx⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqs⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, (hslab q).1.2 hqs⟩
  refine ⟨R, hiso, ⟨fun t ht x hx => ?_, fun t ht x hx hxR => ?_⟩, ?_, fun p hp => ?_,
    fun θ y hy hcr hhess => ?_⟩
  · have hfix : e (x, t) = (x, t) := hefix _ fun hm => hx (interior_subset hm.1)
    rw [hR, ← hS.rest t ht x hx]
    exact ⟨fun ⟨q, hq, hqe⟩ => e.injective (hqe.trans hfix.symm) ▸ hq,
      fun hq => ⟨_, hq, hfix⟩⟩
  · rw [hR] at hxR
    obtain ⟨q, hq, hqe⟩ := hxR
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((he q).symm.trans hqe)
    exact hS.height q.2 ((hslab q).1.1 (by rw [he]; exact ht)) q.1 hx hq
  · obtain ⟨Φ, -, -, hΦ1, hΦfix⟩ := exists_timeShift hh hsmall
    have hout : ∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Φ 1 x = x := fun x hx => hΦfix 1 x (hvan x hx)
    refine ⟨(Φ 1).toHomeomorph, hout, ?_⟩
    have hcom : ∀ q, Φ 1 (planeTime q) = planeTime (e q) := fun q => by rw [hΦ1, he]; rfl
    ext x
    constructor
    · rintro ⟨⟨w, t⟩, ⟨ht, hw, p, hp, hpS⟩, rfl⟩
      simp only at ht hw hp hpS
      subst hp
      rw [show (Φ 1).toHomeomorph (planeProj p, t) = planeTime (e (p, t)) from hcom (p, t)]
      refine ⟨(hslab (p, t)).1.2 ht, ?_, (e (p, t)).1, rfl, hR ▸ ⟨(p, t), hpS, rfl⟩⟩
      rw [he]
      exact hw
    · rintro ⟨ht, hw, p, hp, hpR⟩
      rw [hR] at hpR
      obtain ⟨q, hq, hqe⟩ := hpR
      refine ⟨planeTime q, ⟨(hslab q).1.1 ?_, ?_, q.1, rfl, hq⟩,
        (hcom q).trans (Prod.ext ?_ ?_)⟩
      · show (e q).2 ∈ Icc (0 : ℝ) 1
        rw [show e q = (p, x.2) from hqe]
        exact ht
      · have : (e q).1 = q.1 := by rw [he]
        simpa [← this, show e q = (p, x.2) from hqe, hp] using hw
      · simp [show e q = (p, x.2) from hqe, hp]
      · simp [show e q = (p, x.2) from hqe]
  · obtain ⟨q, hq, rfl⟩ := hsurf ▸ hp.1
    have hqt : q.2 ∈ Ioo (0 : ℝ) 1 := (hslab q).2.1 (snd_mem_Ioo_of_isCriticalPoint hp)
    refine ⟨q, hq, hqt, he q, fun v hv => ?_⟩
    have h₁ : HasFDerivWithinAt (e : SpaceTime → SpaceTime)
        (fderiv ℝ (ψ 1) q) S.toSlab.carrier q :=
      ((ψ 1).contMDiff.contDiff.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
    have hv' := tangentSpan_le_comap h₁ (hsurf ▸ mapsTo_image e _) hv
    have hd : HasFDerivAt (fun q : SpaceTime => (e q).2) (timeForm h q) q := by
      simp only [he]
      exact (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.add
        ((hh.differentiable (by simp) _).hasFDerivAt.comp q planeTime.hasFDerivAt)
    have h₂ := ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q
      ((ψ 1).contMDiff.contDiff.differentiable (by simp) q).hasFDerivAt).unique hd
    rw [← h₂]
    exact hp.2 _ hv'
  · set c := θ.map e (ψ 1).contMDiff.contDiff (ψ 1).symm.contMDiff.contDiff fun q => (hslab q).2
    let c' : SurfaceChart R.toSlab.carrier :=
      { dom := c.dom
        source := c.source
        toFun := c.toFun
        inv := c.inv
        isOpen_dom := c.isOpen_dom
        isOpen_source := c.isOpen_source
        contDiffOn_toFun := c.contDiffOn_toFun
        contDiffOn_inv := c.contDiffOn_inv
        mapsTo := fun v hv => by rw [hsurf]; exact c.mapsTo v hv
        left_inv := c.left_inv
        right_inv := fun p hp hpA => c.right_inv p hp (hsurf ▸ hpA) }
    have hf : (fun v => (c'.toFun v).2) = fun v =>
        (θ.toFun v).2 + h (planeTime (θ.toFun v)) :=
      funext fun v => congrArg Prod.snd (he (θ.toFun v))
    rw [← he]
    have hcrit : R.toSlab.IsCriticalPoint (c'.toFun y) :=
      (Canon.LinkCobordism.isCriticalPoint_toFun_iff c' hy).2 (hf ▸ hcr)
    exact (Canon.LinkCobordism.isNondegenerateCriticalPoint_iff c' hy hcrit).2 (hf ▸ hhess)

end IsFlatOver

/-- Small multiples of two functions make new stationary points only in a given neighbourhood of
the critical points. -/
theorem eventually_stationary_mem {ψ₁ ψ₂ : Trace.Space → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂)
    (hs₁ : tsupport ψ₁ ⊆ interior V ×ˢ Ioo (0 : ℝ) 1)
    (hs₂ : tsupport ψ₂ ⊆ interior V ×ˢ Ioo (0 : ℝ) 1) {W : Set SpaceTime} (hW : IsOpen W)
    (hcrit : ∀ p, S.toSlab.IsCriticalPoint p → p ∈ W) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ p ∈ S.toSlab.carrier, p.2 ∈ Ioo (0 : ℝ) 1 →
      IsStationary S (fun x => a.1 * ψ₁ x + a.2 * ψ₂ x) p → p ∈ W := by
  obtain ⟨n, θ, hθ⟩ := S.toSlab.exists_surfaceCharts
  let C := (S.toSlab.carrier \ W) ∩ planeTime ⁻¹' (tsupport ψ₁ ∪ tsupport ψ₂)
  have hC : IsCompact C := (S.toSlab.isCompact.diff hW).inter_right
    (((isClosed_tsupport _).union (isClosed_tsupport _)).preimage planeTime.continuous)
  have hdh : ∀ (a : ℝ × ℝ) (x : Trace.Space), fderiv ℝ (fun x => a.1 * ψ₁ x + a.2 * ψ₂ x) x =
      a.1 • fderiv ℝ ψ₁ x + a.2 • fderiv ℝ ψ₂ x := fun a x =>
    (((h₁.differentiable (by simp) x).hasFDerivAt.const_mul a.1).add
      ((h₂.differentiable (by simp) x).hasFDerivAt.const_mul a.2)).fderiv
  have hev : ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ p ∈ C,
      p ∈ S.toSlab.carrier → ¬ IsStationary S (fun x => a.1 * ψ₁ x + a.2 * ψ₂ x) p := by
    refine hC.eventually_forall_of_forall_eventually fun p hp => ?_
    have ht : p.2 ∈ Ioo (0 : ℝ) 1 :=
      (union_subset hs₁ hs₂ hp.2).2
    obtain ⟨i, hi⟩ := hθ p hp.1.1 ht
    let G : (ℝ × ℝ) × SpaceTime → (ℝ × ℝ →L[ℝ] ℝ) := fun z =>
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ +
        (z.1.1 • fderiv ℝ ψ₁ (planeTime z.2) + z.1.2 • fderiv ℝ ψ₂ (planeTime z.2)).comp
          planeTime).comp (fderiv ℝ (θ i).toFun ((θ i).inv z.2))
    have hG : ContinuousAt G (0, p) := by
      have hD : ContinuousAt (fun q => fderiv ℝ (θ i).toFun ((θ i).inv q)) p :=
        ((((θ i).contDiffOn_toFun.continuousOn_fderiv_of_isOpen (θ i).isOpen_dom
          (by simp)).continuousAt ((θ i).isOpen_dom.mem_nhds
            ((θ i).right_inv p hi hp.1.1).1))).comp ((θ i).contDiffAt_inv hi).continuousAt
      have hc₁ := h₁.continuous_fderiv (n := ∞) (by simp)
      have hc₂ := h₂.continuous_fderiv (n := ∞) (by simp)
      exact (continuousAt_const.add (((continuous_fst.fst.smul
        (hc₁.comp (planeTime.continuous.comp continuous_snd))).add
        (continuous_fst.snd.smul
          (hc₂.comp (planeTime.continuous.comp continuous_snd)))).clm_comp_const
            planeTime).continuousAt).clm_comp (hD.comp_of_eq continuousAt_snd rfl)
    have hne : G (0, p) ≠ 0 := fun h0 => by
      obtain ⟨hu, he⟩ := (θ i).right_inv p hi hp.1.1
      refine hp.1.2 (hcrit p (he ▸ (Canon.LinkCobordism.isCriticalPoint_toFun_iff (θ i) hu).2 ?_))
      refine Eq.trans ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp _
        (((θ i).contDiffAt_toFun hu).differentiableAt (by simp)).hasFDerivAt).fderiv ?_
      simpa [G] using h0
    filter_upwards [hG.eventually_ne hne, continuousAt_snd.eventually
      (((θ i).isOpen_source.mem_nhds hi) : ∀ᶠ q in 𝓝 p, q ∈ (θ i).source)] with z hz hzs hzS hst
    obtain ⟨hu, he⟩ := (θ i).right_inv z.2 hzs hzS
    refine hz (ContinuousLinearMap.ext fun v => ?_)
    have hmem : fderiv ℝ (θ i).toFun ((θ i).inv z.2) v ∈
        Canon.tangentSpan S.toSlab.carrier z.2 := by
      have h := ((θ i).tangentSpan_eq hu).ge ⟨v, rfl⟩
      rw [he] at h
      exact h
    simpa [G, timeForm, hdh] using hst _ hmem
  filter_upwards [hev] with a ha p hp _ hst
  by_contra hpW
  by_cases hsupp : planeTime p ∈ tsupport ψ₁ ∪ tsupport ψ₂
  · exact ha p ⟨⟨hp, hpW⟩, hsupp⟩ hp hst
  · simp only [mem_union, not_or] at hsupp
    refine hpW (hcrit p ((isStationary_iff_of_fderiv_eq_zero hp ?_).1 hst))
    rw [hdh, fderiv_of_notMem_tsupport ℝ hsupp.1, fderiv_of_notMem_tsupport ℝ hsupp.2]
    simp

end FloerLinks.EventValues

end
