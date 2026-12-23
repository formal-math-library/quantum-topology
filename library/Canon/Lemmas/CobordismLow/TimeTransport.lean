import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Profiles
import Canon.Lemmas.CobordismLow.TimeImage

/-!
# Framed diffeomorphisms moved in time and extended

A framed diffeomorphism relative to the outside of a part of the plane is carried along a change
of time, also when the frames are moved by a linear map other than the differential, and it
extends to larger surfaces that are the given ones near its support. In particular an equivalence
of 2-bordisms can be supported in positive times.

## Main results

* `CobordismLow.FramedSurface.IsFramedDiffeo.timeImage`: transport along a change of time.
* `CobordismLow.FramedSurface.IsFramedDiffeo.of_agreeOn`: extension by the identity.
* `CobordismLow.FramedTwoBordism.IsEquivalent.exists_isFramedDiffeo_afterTime`: support in
  positive times.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A linear map of the shape of a differential in time that keeps the tangent vectors at a point
carries frames there to frames. -/
theorem IsTangentFrame.timeLinear {C : Set SurfaceSpace} {p : SurfaceSpace}
    {v : Fin 2 → SurfaceSpace} (hv : IsTangentFrame C p v) {g m : ℝ} (hm : m ≠ 0)
    (hmem : ∀ i, timeLinear g m (v i) ∈ Submodule.span ℝ (tangentConeAt ℝ C p)) :
    IsTangentFrame C p fun i ↦ timeLinear g m (v i) :=
  hv.linearMap_comp (CobordismLow.timeLinear g m).toLinearMap (injective_timeLinear g hm) hmem

/-- Maps of the shape of a differential in time, applied to vectors, depend continuously on their
coefficients and on the vector. -/
theorem continuousOn_timeLinear {E : Type*} [TopologicalSpace E] {s : Set E} {g m : E → ℝ}
    {v : E → SurfaceSpace} (hg : ContinuousOn g s) (hm : ContinuousOn m s)
    (hv : ContinuousOn v s) : ContinuousOn (fun z ↦ timeLinear (g z) (m z) (v z)) s :=
  (continuous_fst.comp_continuousOn hv).prodMk
    (((hg.mul (continuous_fst.comp_continuousOn hv)).add
      (hm.mul ((continuous_fst.comp continuous_snd).comp_continuousOn hv))).prodMk
      ((continuous_snd.comp continuous_snd).comp_continuousOn hv))

/-- Undoing by interpolation a change of a frame by a map of the shape of a differential in time
that keeps the tangent vectors gives frames again. -/
theorem IsTangentFrame.timeLinear_interp {C : Set SurfaceSpace} {p : SurfaceSpace}
    {v : Fin 2 → SurfaceSpace} (hv : IsTangentFrame C p v) {g m c : ℝ} (hm : m ≠ 0)
    (hc : 1 - c + c * m ≠ 0)
    (hC : ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ C p),
      CobordismLow.timeLinear g m w ∈ Submodule.span ℝ (tangentConeAt ℝ C p)) :
    IsTangentFrame C p fun i ↦ CobordismLow.timeLinear (-(c * g) / (1 - c + c * m))
      (1 - c + c * m)⁻¹ (CobordismLow.timeLinear g m (v i)) :=
  (hv.timeLinear hm fun i ↦ hC _ (hv.2.2 i)).timeLinear (inv_ne_zero hc) fun i ↦
    timeLinear_inv_mem hc (hC _ (hv.2.2 i))
      (timeLinear_interp_mem (hC _ (hv.2.2 i)) (hC _ (hC _ (hv.2.2 i))) c)

namespace FramedSurface

variable {φ ψ γ μ a m : ℝ × ℝ → ℝ} {S S' T T' : FramedSurface} {K : Set (ℝ × ℝ)}
  {f g : SurfaceSpace → SurfaceSpace}

/-- A change of frame of the shape of a differential in time keeps the tangent vectors. -/
theorem timeLinear_mem_span (hS : S'.carrier = S.carrier)
    (hSf : ∀ p i, S'.frame p i = timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i))
    {p : SurfaceSpace} (hp : p ∈ S.carrier) {v : SurfaceSpace}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    timeLinear (a (heightTime p)) (m (heightTime p)) v ∈
      Submodule.span ℝ (tangentConeAt ℝ S.carrier p) := by
  obtain ⟨c, rfl⟩ := (S.isTangentFrame p hp).exists_sum_smul_eq S.isSubmanifold hv
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul, ← hSf p i]
  have := (S'.isTangentFrame p (hS.symm ▸ hp)).2.2 i
  rw [hS] at this
  exact Submodule.smul_mem _ _ this

/-- The stages between a pushed frame and the pushed frame changed by a smooth field of linear
maps in time depend smoothly on the stage and the point. -/
theorem contDiffOn_reframe_stages (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hm0 : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x, 0 < 1 - c + c * m x)
    (hf : ContDiffOn ℝ ∞ f S.carrier) (hg : ContDiffOn ℝ ∞ g T.carrier)
    (hgm : MapsTo g T.carrier S.carrier)
    (hw : ∀ c ∈ Icc (0 : ℝ) 1, ∀ p ∈ S.carrier, IsTangentFrame S.carrier p fun i ↦
      timeLinear (-(c * a (heightTime p)) / (1 - c + c * m (heightTime p)))
        (1 - c + c * m (heightTime p))⁻¹
        (timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ fun i ↦
      timeLinear (z.1 * a (heightTime z.2)) (1 - z.1 + z.1 * m (heightTime z.2))
        (fderivWithin ℝ f S.carrier (g z.2)
          (timeLinear (-(z.1 * a (heightTime (g z.2))) / (1 - z.1 + z.1 * m (heightTime (g z.2))))
            (1 - z.1 + z.1 * m (heightTime (g z.2)))⁻¹
            (timeLinear (a (heightTime (g z.2))) (m (heightTime (g z.2))) (S.frame (g z.2) i)))))
      (Icc (0 : ℝ) 1 ×ˢ T.carrier) := by
  set mc : ℝ → ℝ × ℝ → ℝ := fun c x ↦ 1 - c + c * m x
  have hmc := hm0
  set w : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace := fun c p i ↦
    timeLinear (-(c * a (heightTime p)) / mc c (heightTime p)) (mc c (heightTime p))⁻¹
      (timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i))
  set D := Icc (0 : ℝ) 1 ×ˢ T.carrier
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ z.1) D := contDiffOn_fst
  have hy : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ heightTime z.2) D :=
    contDiff_heightTime.comp_contDiffOn contDiffOn_snd
  have hgz : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ g z.2) D :=
    hg.comp contDiffOn_snd fun z hz ↦ hz.2
  have hx : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ heightTime (g z.2)) D :=
    contDiff_heightTime.comp_contDiffOn hgz
  have hmy : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ mc z.1 (heightTime z.2)) D :=
    (contDiffOn_const.sub hc).add (hc.mul (hm.comp_contDiffOn hy))
  have hmx : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ mc z.1 (heightTime (g z.2))) D :=
    (contDiffOn_const.sub hc).add (hc.mul (hm.comp_contDiffOn hx))
  have hne : ∀ z ∈ D, mc z.1 (heightTime (g z.2)) ≠ 0 := fun z hz ↦ (hmc _ hz.1 _).ne'
  have hax : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ a (heightTime (g z.2))) D :=
    ha.comp_contDiffOn hx
  have hay : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ a (heightTime z.2)) D :=
    ha.comp_contDiffOn hy
  have hFx : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ S.frame (g z.2) i) D := fun i ↦
    (contDiffOn_pi.1 S.contDiffOn_frame i).comp hgz fun z hz ↦ hgm hz.2
  have hneg : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦
      -(z.1 * a (heightTime (g z.2))) / mc z.1 (heightTime (g z.2))) D :=
    (hc.mul hax).neg.div hmx hne
  have hwz : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ w z.1 (g z.2) i) D := fun i ↦
    contDiffOn_timeLinear hneg (hmx.inv hne)
      (contDiffOn_timeLinear hax (hm.comp_contDiffOn hx) (hFx i))
  refine contDiffOn_pi.2 fun i ↦ ?_
  have hd : ContDiffOn ℝ ∞
      (fun z : ℝ × SurfaceSpace ↦ fderivWithin ℝ f S.carrier (g z.2) (w z.1 (g z.2) i)) D :=
    (S.isSubmanifold.contDiffOn_fderivWithin_apply hf).comp (hgz.prodMk (hwz i))
      fun z hz ↦ ⟨hgm hz.2, (hw z.1 hz.1 (g z.2) (hgm hz.2)).2.2 i⟩
  exact contDiffOn_timeLinear (hc.mul hay) hmy hd

/-- A framed diffeomorphism stays one when both framings are changed by the same smooth field of
linear maps of the plane of heights and times that keep the tangent planes. -/
theorem IsFramedDiffeo.reframe (h : S.IsFramedDiffeo K T f g) (hK : IsClosed K)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hm0 : ∀ x, 0 < m x)
    (hS : S'.carrier = S.carrier) (hT : T'.carrier = T.carrier)
    (hSf : ∀ p i, S'.frame p i = timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i))
    (hTf : ∀ p i, T'.frame p i = timeLinear (a (heightTime p)) (m (heightTime p)) (T.frame p i)) :
    S'.IsFramedDiffeo K T' f g := by
  have hagree := h.agreeOn hK
  obtain ⟨⟨hfm, hgm, hinv⟩, ⟨hf, hg⟩, ⟨hff, hgf⟩, H, hH, h0, h1⟩ := h
  refine ⟨⟨hS.symm ▸ hT.symm ▸ hfm, hS.symm ▸ hT.symm ▸ hgm, hS.symm ▸ hT.symm ▸ hinv⟩,
    ⟨hS.symm ▸ hf, hT.symm ▸ hg⟩, ⟨hS.symm ▸ hff, hT.symm ▸ hgf⟩, ?_⟩
  -- the changes of frame preserve tangent vectors
  have hCS : ∀ p ∈ S.carrier, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p),
      timeLinear (a (heightTime p)) (m (heightTime p)) v ∈
        Submodule.span ℝ (tangentConeAt ℝ S.carrier p) := fun p hp v ↦ timeLinear_mem_span hS hSf hp
  have hCT : ∀ p ∈ T.carrier, ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ T.carrier p),
      timeLinear (a (heightTime p)) (m (heightTime p)) v ∈
        Submodule.span ℝ (tangentConeAt ℝ T.carrier p) := fun p hp v ↦ timeLinear_mem_span hT hTf hp
  -- the parameters of the interpolated change and of its inverse
  set mc : ℝ → ℝ × ℝ → ℝ := fun c x ↦ 1 - c + c * m x
  have hmc : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x, 0 < mc c x := fun c hc x ↦ by
    rcases hc.1.eq_or_lt with h | h
    · simp [mc, ← h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hc.2) (mul_pos h (hm0 x))
  set w : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace := fun c p i ↦
    timeLinear (-(c * a (heightTime p)) / mc c (heightTime p)) (mc c (heightTime p))⁻¹
      (timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i))
  have hw : ∀ c ∈ Icc (0 : ℝ) 1, ∀ p ∈ S.carrier, IsTangentFrame S.carrier p (w c p) :=
    fun c hc p hp ↦
      (S.isTangentFrame p hp).timeLinear_interp (hm0 _).ne' (hmc c hc _).ne' (hCS p hp)
  obtain ⟨G, hG⟩ : ∃ G : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace, G = fun c y i ↦
      timeLinear (c * a (heightTime y)) (mc c (heightTime y))
        (fderivWithin ℝ f S.carrier (g y) (w c (g y) i)) := ⟨_, rfl⟩
  set cl : ℝ → ℝ := fun τ ↦ max 0 (min 1 τ)
  have hcl : ∀ τ, cl τ ∈ Icc (0 : ℝ) 1 := fun τ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hGs : ContDiffOn ℝ ∞ (fun z : ℝ × SurfaceSpace ↦ G z.1 z.2)
      (Icc (0 : ℝ) 1 ×ˢ T.carrier) := by
    subst hG
    exact contDiffOn_reframe_stages ha hm hmc hf hg hgm hw
  have hstage : T'.FramingsIsotopic K (S'.pushFrame f g) fun y i ↦
      timeLinear (a (heightTime y)) (m (heightTime y)) (S.pushFrame f g y i) := by
    refine ⟨fun τ ↦ G (cl τ), ⟨?_, fun τ ↦ ?_, fun τ y hy ↦ ?_, fun τ y hy hyK ↦ ?_⟩,
      fun y hy ↦ ?_, fun y _ ↦ ?_⟩
    · exact hGs.continuousOn.comp
        ((hclc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun z hz ↦ ⟨hcl _, hT ▸ hz.2⟩
    · exact hGs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun y hy ↦ ⟨hcl τ, hT ▸ hy⟩
    · subst hG
      rw [hT] at hy ⊢
      have hx := hgm hy
      have hne := (hmc _ (hcl τ) (heightTime y)).ne'
      have := (hw _ (hcl τ) _ hx).map_of_leftInvOn
        ((hf _ hx).differentiableWithinAt (by simp))
        (((hg _ (hfm hx)).differentiableWithinAt (by simp))) hfm hinv.1
      rw [hinv.2 hy] at this
      exact this.timeLinear hne fun i ↦
        timeLinear_interp_mem (this.2.2 i) (hCT y hy _ (this.2.2 i)) _
    · rw [hT] at hy
      have hyS : y ∈ S.carrier := (hagree y hyK).1.2 hy
      have hid : f =ᶠ[𝓝[S.carrier] y] id := by
        filter_upwards [nhdsWithin_le_nhds
          ((hK.isOpen_compl.preimage continuous_heightTime).mem_nhds hyK), self_mem_nhdsWithin]
          with r hr hrS using hff r hrS hr
      funext i
      simp only [hG, hgf y hy hyK]
      rw [fderivWithin_apply_of_eventuallyEq_id hid (hff y hyS hyK)
        ((hw _ (hcl τ) y hyS).2.2 i), hTf, ← congrFun (hagree y hyK).2 i]
      simp only [w]
      have hne := (hmc _ (hcl τ) (heightTime y)).ne'
      rw [timeLinear_timeLinear, mul_inv_cancel₀ hne,
        show cl τ * a (heightTime y) + mc (cl τ) (heightTime y) *
          (-(cl τ * a (heightTime y)) / mc (cl τ) (heightTime y)) = 0 by field_simp; ring,
        timeLinear_zero_one]
    · funext i
      change G (cl 0) y i = fderivWithin ℝ f S'.carrier (g y) (S'.frame (g y) i)
      simp [hG, w, cl, mc, hS, hSf, timeLinear_zero_one]
    · funext i
      have hne := (hm0 (heightTime (g y))).ne'
      simp only [hG, cl, mc, w, min_self, max_eq_right (zero_le_one (α := ℝ)), one_mul, sub_self,
        zero_add]
      rw [timeLinear_timeLinear, inv_mul_cancel₀ hne,
        show -a (heightTime (g y)) / m (heightTime (g y)) +
          (m (heightTime (g y)))⁻¹ * a (heightTime (g y)) = 0 by ring, timeLinear_zero_one]
      rfl
  refine hstage.trans ⟨fun τ y i ↦ timeLinear (a (heightTime y)) (m (heightTime y)) (H τ y i),
    ⟨?_, fun τ ↦ ?_, fun τ y hy ↦ ?_, fun τ y hy hyK ↦ ?_⟩, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hT]
    have hy : ContinuousOn (fun z : ℝ × SurfaceSpace ↦ heightTime z.2) (univ ×ˢ T.carrier) :=
      (continuous_heightTime.comp continuous_snd).continuousOn
    have hv := fun i ↦ (continuous_apply i).comp_continuousOn hH.1
    exact continuousOn_pi.2 fun i ↦ continuousOn_timeLinear
      (ha.continuous.comp_continuousOn hy) (hm.continuous.comp_continuousOn hy) (hv i)
  · rw [hT]
    exact contDiffOn_pi.2 fun i ↦
      contDiffOn_timeLinear (ha.comp contDiff_heightTime).contDiffOn
        (hm.comp contDiff_heightTime).contDiffOn
        (contDiffOn_pi.1 (hH.2.1 τ) i)
  · rw [hT] at hy ⊢
    exact (hH.2.2.1 τ y hy).timeLinear (hm0 _).ne'
      fun i ↦ hCT y hy _ ((hH.2.2.1 τ y hy).2.2 i)
  · funext i
    rw [hT] at hy
    simp only [hH.2.2.2 τ y hy hyK, hTf]
  · funext i
    simp only [h0 y (hT ▸ hy)]
  · funext i
    simp only [h1 y (hT ▸ hy), hTf]

/-- Framed diffeomorphisms are conjugated by a change of time when both framings are moved by its
differential. -/
theorem IsFramedDiffeo.conj_timeMap (h : S.IsFramedDiffeo K T f g) (hc : IsTimeChange φ ψ)
    (hS : IsTimeImage φ (fun x ↦ fderiv ℝ φ x (1, 0)) (fun x ↦ fderiv ℝ φ x (0, 1)) S S')
    (hT : IsTimeImage φ (fun x ↦ fderiv ℝ φ x (1, 0)) (fun x ↦ fderiv ℝ φ x (0, 1)) T T') :
    S'.IsFramedDiffeo ((fun x ↦ (x.1, φ x)) '' K) T'
      (timeMap φ ∘ f ∘ timeMap ψ) (timeMap φ ∘ g ∘ timeMap ψ) := by
  obtain ⟨⟨hfm, hgm, hinv⟩, ⟨hf, hg⟩, ⟨hff, hgf⟩, H, hH, h0, h1⟩ := h
  have hφ := contDiff_timeMap hc.contDiff
  have hψ := contDiff_timeMap hc.contDiff_inv
  have hpre : ∀ q : SurfaceSpace, heightTime q ∉ (fun x ↦ (x.1, φ x)) '' K →
      heightTime (timeMap ψ q) ∉ K := fun q hq hK ↦
    hq ⟨_, hK, by rw [← congrArg heightTime (hc.timeMap_apply_inv q)]; rfl⟩
  have hS' : MapsTo (timeMap ψ) S'.carrier S.carrier := fun q hq ↦ (hS.mem_iff hc q).1 hq
  have hT' : MapsTo (timeMap ψ) T'.carrier T.carrier := fun q hq ↦ (hT.mem_iff hc q).1 hq
  refine ⟨⟨fun q hq ↦ (hT _).1.2 (hfm (hS' hq)), fun q hq ↦ (hS _).1.2 (hgm (hT' hq)),
    ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩⟩,
    ⟨hφ.comp_contDiffOn (hf.comp hψ.contDiffOn hS'),
        hφ.comp_contDiffOn (hg.comp hψ.contDiffOn hT')⟩,
    ⟨fun q hq hqK ↦ ?_, fun q hq hqK ↦ ?_⟩, ?_⟩
  · simp [hc.timeMap_inv_apply, hinv.1 (hS' hq), hc.timeMap_apply_inv]
  · simp [hc.timeMap_inv_apply, hinv.2 (hT' hq), hc.timeMap_apply_inv]
  · simp [hff _ (hS' hq) (hpre q hqK), hc.timeMap_apply_inv]
  · simp [hgf _ (hT' hq) (hpre q hqK), hc.timeMap_apply_inv]
  have hD := hc.contDiff.fderiv_right (m := ∞) (by simp)
  set dg : SurfaceSpace → ℝ := fun q ↦ fderiv ℝ φ (heightTime (timeMap ψ q)) (1, 0)
  set dm : SurfaceSpace → ℝ := fun q ↦ fderiv ℝ φ (heightTime (timeMap ψ q)) (0, 1)
  have hdg : ContDiff ℝ ∞ dg :=
    (hD.comp (contDiff_heightTime.comp hψ)).clm_apply contDiff_const
  have hdm : ContDiff ℝ ∞ dm :=
    (hD.comp (contDiff_heightTime.comp hψ)).clm_apply contDiff_const
  refine ⟨fun τ q i ↦ timeLinear (dg q) (dm q) (H τ (timeMap ψ q) i),
    ⟨?_, fun τ ↦ ?_, fun τ q hq ↦ ?_, fun τ q hq hqK ↦ ?_⟩, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · refine continuousOn_pi.2 fun i ↦ ?_
    have hv := (continuous_apply i).comp_continuousOn (hH.1.comp
      (continuous_fst.prodMk (hψ.continuous.comp continuous_snd)).continuousOn
      fun z (hz : z ∈ univ ×ˢ T'.carrier) ↦ ⟨trivial, hT' hz.2⟩)
    exact continuousOn_timeLinear (hdg.continuous.comp continuous_snd).continuousOn
      (hdm.continuous.comp continuous_snd).continuousOn hv
  · exact contDiffOn_pi.2 fun i ↦ contDiffOn_timeLinear hdg.contDiffOn hdm.contDiffOn
      ((contDiffOn_pi.1 (hH.2.1 τ) i).comp hψ.contDiffOn hT')
  · have hv := hH.2.2.1 τ _ (hT' hq)
    refine ⟨hq, hv.2.1.map' (timeLinear _ _).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_timeLinear _ (hc.pos _).ne')), fun i ↦ ?_⟩
    have := hT.fderiv_mem hc (hv.2.2 i)
    rwa [hc.timeMap_apply_inv] at this
  · funext i
    simp only [hH.2.2.2 τ _ (hT' hq) (hpre q hqK), hT.frame_eq hc q i, dg, dm]
  · funext i
    set y := timeMap ψ q
    set x := g y
    have hy : y ∈ T.carrier := hT' hq
    have hxS : x ∈ S.carrier := hgm hy
    change timeLinear (dg q) (dm q) (H 0 y i) =
      fderivWithin ℝ (timeMap φ ∘ f ∘ timeMap ψ) S'.carrier (timeMap φ x)
        (S'.frame (timeMap φ x) i)
    rw [h0 y hy]
    change timeLinear (dg q) (dm q) (fderivWithin ℝ f S.carrier x (S.frame x i)) = _
    have d1 := (hasFDerivAt_timeMap hc.contDiff_inv (timeMap φ x)).hasFDerivWithinAt
      (s := S'.carrier)
    have d2 : HasFDerivWithinAt f (fderivWithin ℝ f S.carrier x) S.carrier
        (timeMap ψ (timeMap φ x)) := by
      rw [hc.timeMap_inv_apply]
      exact ((hf x hxS).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have d3 := (hasFDerivAt_timeMap hc.contDiff
        ((f ∘ timeMap ψ) (timeMap φ x))).comp_hasFDerivWithinAt
      (timeMap φ x) (d2.comp _ d1 hS')
    rw [fderivWithin_apply_of_mem_span d3 ((S'.isTangentFrame _ ((hS x).1.2 hxS)).2.2 i),
      (hS x).2 i]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, hc.timeMap_inv_apply,
      hinv.2 hy, x, heightTime_timeMap]
    rw [show (g y).1 = (heightTime (g y)).1 from rfl,
      hc.timeLinear_fderiv_inv (heightTime (g y))]
  · funext i
    simp only [h1 _ (hT' hq), hT.frame_eq hc q i, dg, dm]

/-- Framed diffeomorphisms are carried along time images with the same data, with the moved
support. -/
theorem IsFramedDiffeo.timeImage (h : S.IsFramedDiffeo K T f g) (hK : IsClosed K)
    (hc : IsTimeChange φ ψ) (hγ : ContDiff ℝ ∞ γ) (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ x, 0 < μ x)
    (hS : IsTimeImage φ γ μ S S') (hT : IsTimeImage φ γ μ T T') :
    S'.IsFramedDiffeo ((fun x ↦ (x.1, φ x)) '' K) T'
      (timeMap φ ∘ f ∘ timeMap ψ) (timeMap φ ∘ g ∘ timeMap ψ) := by
  -- the composite of the linear map with the inverse differential
  set a : ℝ × ℝ → ℝ := fun x ↦
    fderiv ℝ ψ (x.1, φ x) (1, 0) + fderiv ℝ ψ (x.1, φ x) (0, 1) * γ x
  set m : ℝ × ℝ → ℝ := fun x ↦ fderiv ℝ ψ (x.1, φ x) (0, 1) * μ x
  have hm0 : ∀ x, 0 < m x := fun x ↦ mul_pos (hc.pos_inv _) (hμ0 x)
  have hD := (hc.contDiff_inv.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_fst.prodMk hc.contDiff)
  have ha : ContDiff ℝ ∞ a :=
    (hD.clm_apply contDiff_const).add ((hD.clm_apply contDiff_const).mul hγ)
  have hm : ContDiff ℝ ∞ m := (hD.clm_apply contDiff_const).mul hμ
  have key : ∀ (S S' : FramedSurface), IsTimeImage φ γ μ S S' →
      ∃ S₀ : FramedSurface, S₀.carrier = S.carrier ∧
        (∀ p i, S₀.frame p i =
          timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i)) ∧
        IsTimeImage φ (fun x ↦ fderiv ℝ φ x (1, 0)) (fun x ↦ fderiv ℝ φ x (0, 1)) S₀ S' := by
    intro S S' hS
    set F : SurfaceSpace → Fin 2 → SurfaceSpace := fun p i ↦
      timeLinear (a (heightTime p)) (m (heightTime p)) (S.frame p i)
    have hF : ContDiffOn ℝ ∞ F S.carrier := contDiffOn_pi.2 fun i ↦
      contDiffOn_timeLinear (ha.comp contDiff_heightTime).contDiffOn
        (hm.comp contDiff_heightTime).contDiffOn
        (contDiffOn_pi.1 S.contDiffOn_frame i)
    have hF' : ∀ p ∈ S.carrier, IsTangentFrame S.carrier p (F p) := fun p hp ↦
      (S.isTangentFrame p hp).timeLinear (hm0 _).ne' fun i ↦ by
        have := mapsTo_span_tangentConeAt
          (hasFDerivAt_timeMap hc.contDiff_inv (timeMap φ p)).hasFDerivWithinAt
          (fun r hr ↦ (hS.mem_iff hc r).1 hr)
          (hS.timeLinear_mem hp ((S.isTangentFrame p hp).2.2 i))
        rw [hc.timeMap_inv_apply, timeLinear_timeLinear] at this
        exact this
    have hframe : ∀ p i, (S.withFrame F hF hF').frame p i = F p i := fun p i ↦ by
      by_cases hp : p ∈ S.carrier
      · rw [frame_withFrame _ _ _ _ hp]
      · simp [F, (S.withFrame F hF hF').frame_eq_zero p hp, S.frame_eq_zero p hp]
    refine ⟨S.withFrame F hF hF', rfl, hframe, fun p ↦ ⟨(hS p).1, fun i ↦ ?_⟩⟩
    rw [(hS p).2 i, hframe]
    set y := heightTime p
    have hinv := hc.symm.timeLinear_fderiv_inv (y.1, φ y)
      (timeLinear (γ y) (μ y) (S.frame p i))
    simp only [hc.inv_apply, Prod.mk.eta] at hinv
    conv_lhs => rw [← hinv]
    simp only [F, a, m, timeLinear_timeLinear]
    rfl
  obtain ⟨S₀, hSc, hSf, hS₀⟩ := key S S' hS
  obtain ⟨T₀, hTc, hTf, hT₀⟩ := key T T' hT
  exact (h.reframe hK ha hm hm0 hSc hTc hSf hTf).conj_timeMap hc hS₀ hT₀

/-- An equivalence supported in `K` extends by the identity to surfaces which are the given ones
over an open set around `K` and equal to each other off `K`. -/
theorem IsFramedDiffeo.of_agreeOn (h : S.IsFramedDiffeo K T f g) (hK : IsClosed K)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hKU : K ⊆ U)
    (hS : AgreeOn (heightTime ⁻¹' U) S' S) (hT : AgreeOn (heightTime ⁻¹' U) T' T)
    (hoff : AgreeOn (heightTime ⁻¹' Kᶜ) S' T') :
    ∃ f' g', S'.IsFramedDiffeo K T' f' g' := by
  have hout : IsOpen (heightTime ⁻¹' Kᶜ) := hK.isOpen_compl.preimage continuous_heightTime
  have hST : S'.restrict hout = T'.restrict hout := by
    refine eq_of_agreeOn_univ fun q _ ↦ ?_
    by_cases hq : q ∈ heightTime ⁻¹' Kᶜ
    · exact ((agreeOn_restrict hout).trans (hoff.trans (agreeOn_restrict hout).symm)) q hq
    · have h₁ : q ∉ (S'.restrict hout).carrier := fun h ↦ hq ((mem_restrict hout).1 h).2
      have h₂ : q ∉ (T'.restrict hout).carrier := fun h ↦ hq ((mem_restrict hout).1 h).2
      exact ⟨iff_of_false h₁ h₂,
        ((S'.restrict hout).frame_eq_zero q h₁).trans ((T'.restrict hout).frame_eq_zero q h₂).symm⟩
  obtain ⟨f', g', h'⟩ := h.exists_glue (IsFramedDiffeo.refl (S'.restrict hout) ∅) hU
    hK.isOpen_compl (univ_subset_iff.1 fun x _ ↦ (em (x ∈ K)).imp (fun hx ↦ hKU hx) id)
    disjoint_compl_right (empty_disjoint U) hS (agreeOn_restrict hout).symm hT
    (hST ▸ (agreeOn_restrict hout).symm)
  exact ⟨f', g', union_empty K ▸ h'⟩

end FramedSurface

namespace FramedTwoBordism

open FramedSurface

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- Equivalent 2-bordisms are related by a framed diffeomorphism supported in positive times. -/
theorem IsEquivalent.exists_isFramedDiffeo_afterTime {S T : FramedTwoBordism M N}
    (h : S.IsEquivalent T) : ∃ η > 0, ∃ K, IsCompact K ∧ (∀ x ∈ K, η < x.2) ∧
      ∃ f g, S.toSurface.IsFramedDiffeo K T.toSurface f g := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  obtain ⟨δ₁, hδ₁, hl₁⟩ := S.exists_left
  obtain ⟨δ₂, hδ₂, hl₂⟩ := T.exists_left
  set w := min δ₁ δ₂ / 2 with hwdef
  have hw : 0 < w := half_pos (lt_min hδ₁ hδ₂)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨st, hst, hmono, hlo, hhi, hb⟩ :=
    exists_step (half_lt_self hw) (show -(|R| + w + 1) ≤ (0 : ℝ) by linarith [abs_nonneg R])
  have hd : ∀ p : ℝ × ℝ, -1 < fderiv ℝ (fun x : ℝ × ℝ ↦ st x.2) p (0, 1) := fun p ↦ by
    have : HasFDerivAt (fun x : ℝ × ℝ ↦ st x.2)
        ((deriv st p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [Function.comp_def] using
        ((hst.differentiable (by simp) p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)
    rw [this.fderiv]
    simpa using neg_one_lt_zero.trans_le hmono.deriv_nonneg
  obtain ⟨θ, hθ, hθ', hpos, hθp⟩ := exists_homeomorph_shear (C := |R| + w + 1)
    (hst.comp contDiff_snd : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ st x.2)
    (fun p ↦ abs_le.2 ⟨(hb p.2).1, (hb p.2).2.trans (by linarith [abs_nonneg R])⟩) hd
  have hfst : ∀ x, (θ x).1 = x.1 := fun x ↦ by rw [hθp]
  have hc := (IsTimeChange.of_homeomorph θ hθ hθ' hfst hpos).symm
  set φ : ℝ × ℝ → ℝ := fun x ↦ (θ.symm x).2
  have hkey : ∀ x : ℝ × ℝ, φ x + st (φ x) = x.2 := fun x ↦ by
    have := hc.inv_apply x
    rw [hθp] at this
    exact this
  have hhigh : ∀ x : ℝ × ℝ, w ≤ x.2 → φ x = x.2 := fun x hx ↦ by
    rcases le_or_gt w (φ x) with h | h
    · have := hkey x; rw [hhi _ h] at this; linarith
    · linarith [hkey x, (hb (φ x)).2]
  have hlow : ∀ x : ℝ × ℝ, x.2 < w → φ x < w := fun x hx ↦ by
    by_contra hc'
    have := hkey x; rw [hhi _ (not_lt.1 hc')] at this; linarith
  have himg : ∀ (A : FramedTwoBordism M N), AgreeOn (beforeTime (2 * w)) A.toSurface X.sheet →
      IsTimeImage φ (fun _ ↦ 0) (fun _ ↦ 1) A.toSurface A.toSurface := by
    intro A hA p
    simp only [timeLinear_zero_one]
    rcases le_or_gt w p.2.1 with hp | hp
    · rw [timeMap_eq_self (hhigh _ hp)]
      exact ⟨Iff.rfl, fun i ↦ rfl⟩
    · have hp1 : p ∈ beforeTime (2 * w) := show p.2.1 < 2 * w by linarith
      have hp2 : timeMap φ p ∈ beforeTime (2 * w) :=
        show φ (heightTime p) < 2 * w by linarith [hlow (heightTime p) hp]
      rw [(hA _ hp2).1, (hA _ hp1).1, (hA _ hp2).2, (hA _ hp1).2]
      exact ⟨Iff.rfl, fun i ↦ rfl⟩
  have h2w : 2 * w = min δ₁ δ₂ := by ring
  refine ⟨w / 2, half_pos hw, _, hK.image (continuous_fst.prodMk hc.contDiff.continuous), ?_, _, _,
    hfg.timeImage hK.isClosed hc contDiff_const contDiff_const (fun _ ↦ one_pos)
      (himg S (hl₁.mono fun q (hq : q.2.1 < 2 * w) ↦
        show q.2.1 < δ₁ by linarith [h2w, min_le_left δ₁ δ₂]))
      (himg T (hl₂.mono fun q (hq : q.2.1 < 2 * w) ↦
        show q.2.1 < δ₂ by linarith [h2w, min_le_right δ₁ δ₂]))⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hle
  have hxR : -|R| ≤ x.2 := by
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at this
    linarith [this.2.1, le_abs_self R]
  have := hkey x
  rw [hlo _ (not_lt.1 hle)] at this
  linarith [not_lt.1 hle]

end FramedTwoBordism

end CobordismLow
