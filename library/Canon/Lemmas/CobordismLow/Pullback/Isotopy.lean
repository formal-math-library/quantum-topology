import Canon.Lemmas.CobordismLow.AmbientDiffeo
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Pullback.FunctionIsotopy
import Canon.Lemmas.CobordismLow.Pullback.PulledFrame
import Canon.Lemmas.CobordismLow.Pullback.Surface

/-!
# Pull-backs along a path of functions

## Main results

* `CobordismLow.FramedBordism.isEquivalent_along`: pull-backs along functions joined by a path of
  regular functions, constant outside a compact set, are equivalent.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ : ℝ}

/-- Two times at which the points of a collared 1-bordism are the same. -/
theorem FramedBordism.IsCollared.mem_iff (hM : M.IsCollared δ) {c c' : ℝ}
    (h : ∀ e ∈ Icc (5 / 2 * δ) (M.length - 5 / 2 * δ), (c = e ↔ c' = e) ∧ (c < e ↔ c' < e))
    (u : Ambient) :
    ((0, (c, u)) : SurfaceSpace) ∈ M.toSurface.carrier ↔
      ((0, (c', u)) : SurfaceSpace) ∈ M.toSurface.carrier := by
  have hδ := hM.pos
  have hℓ := hM.le_length
  by_cases h1 : c' < 5 / 2 * δ
  · have h2 := (h _ ⟨le_rfl, by linarith⟩).2.2 h1
    rw [hM.mem_before (0, (c, u)) (show c < 3 * δ by linarith),
      hM.mem_before (0, (c', u)) (show c' < 3 * δ by linarith)]
  by_cases h2 : c' ≤ M.length - 5 / 2 * δ
  · rw [(h c' ⟨not_lt.1 h1, h2⟩).1.2 rfl]
  · have h3 := h (M.length - 5 / 2 * δ) ⟨by linarith, le_rfl⟩
    have h4 : M.length - 5 / 2 * δ < c := lt_of_le_of_ne
      (not_lt.1 fun h' ↦ h2 (h3.2.1 h').le) fun h' ↦ h2 (h3.1.1 h'.symm).le
    rw [hM.mem_after (0, (c, u)) (show M.length - 3 * δ < c by linarith),
      hM.mem_after (0, (c', u)) (show M.length - 3 * δ < c' by linarith)]

/-- Before the collar of a 1-bordism ends its framing does not depend on the time. -/
theorem FramedBordism.IsCollared.frame_eq_of_lt (hM : M.IsCollared δ) {c c' : ℝ} (h : c < δ)
    (h' : c' < δ) (u : Ambient) :
    M.toSurface.frame (0, (c, u)) = M.toSurface.frame (0, (c', u)) :=
  (hM.agreeOn_before _ h).2.trans (hM.agreeOn_before (0, (c', u)) h').2.symm

/-- After the collar at the end of a 1-bordism begins its framing does not depend on the time. -/
theorem FramedBordism.IsCollared.frame_eq_of_gt (hM : M.IsCollared δ) {c c' : ℝ}
    (h : M.length - δ < c) (h' : M.length - δ < c') (u : Ambient) :
    M.toSurface.frame (0, (c, u)) = M.toSurface.frame (0, (c', u)) :=
  (hM.agreeOn_after _ h).2.trans (hM.agreeOn_after (0, (c', u)) h').2.symm

/-- The pull-backs along the two ends of a family of plane framings are equivalent if the family
does not move outside the unit interval, and outside a compact set moves only functions with
values near one end of the interval. -/
theorem FramedBordism.isEquivalent_pull (hM : M.IsCollared δ) {G : ℝ × (ℝ × ℝ) → ℝ}
    {A : ℝ × (ℝ × ℝ) → ℝ × ℝ →L[ℝ] ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (hA : ContDiff ℝ ∞ A)
    (h : ∀ r, IsPlaneFraming δ M.length (fun x ↦ G (r, x)) fun x ↦ A (r, x))
    (h0 : ∀ r ≤ 0, ∀ x, G (r, x) = G (0, x)) (h1 : ∀ r, 1 ≤ r → ∀ x, G (r, x) = G (1, x))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hAK : ∀ x ∉ K, ∀ r, A (r, x) = A (0, x))
    (hGK : ∀ x ∉ K, (∀ r, G (r, x) = G (0, x)) ∨ (∀ r, G (r, x) < δ) ∨
      ∀ r, M.length - δ < G (r, x)) :
    (M.pull hM (h 0)).IsEquivalent (M.pull hM (h 1)) := by
  have hδ := hM.pos
  have hℓ := hM.le_length
  have hgn : ∀ q, G q ∈ Ioo (2 * δ) (M.length - 2 * δ) → fderiv ℝ G q (0, A q (0, 1)) = 1 := by
    rintro ⟨r, x⟩ hq
    have := (h r).fderiv_eq x (Ioo_subset_Icc_self hq) (0, 1)
    rw [fderiv_family hG] at this
    simpa using this
  have hgK : ∀ q ∉ Icc (0 : ℝ) 1 ×ˢ K, G q ∈ Ioo (2 * δ) (M.length - 2 * δ) →
      fderiv ℝ G q (1, 0) = 0 := by
    rintro ⟨r, x⟩ hq hv
    have hd : HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (r, x) (1, 0)) r :=
      (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_id r).prodMk (hasDerivAt_const r x))
    suffices ∃ c, (fun s ↦ G (s, x)) =ᶠ[𝓝 r] fun _ ↦ c from
      this.elim fun c hc ↦ hd.unique ((hasDerivAt_const r c).congr_of_eventuallyEq hc)
    by_cases hx : x ∈ K
    · have hr : r < 0 ∨ 1 < r := by
        by_contra! hr
        exact hq ⟨hr, hx⟩
      rcases hr with hr | hr
      · exact ⟨_, by filter_upwards [Iio_mem_nhds hr] with s hs using h0 s (le_of_lt hs) x⟩
      · exact ⟨_, by filter_upwards [Ioi_mem_nhds hr] with s hs using h1 s (le_of_lt hs) x⟩
    · rcases hGK x hx with hc | hc | hc
      · exact ⟨_, .of_forall hc⟩
      · linarith [hc r, hv.1]
      · linarith [hc r, hv.2]
  obtain ⟨ψ, θ, hψ, hθ, hθψ, hψθ, hψ0, hfix, hlev⟩ := exists_isotopy_keeping_levels
    (a := 5 / 2 * δ) (b := M.length - 5 / 2 * δ) hG (hA.clm_apply contDiff_const) (by linarith)
    (by linarith) hgn (isCompact_Icc.prod hK) hgK
  have hψc (t) : ContDiff ℝ ∞ (ψ t) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hθc (t) : ContDiff ℝ ∞ (θ t) := hθ.comp (contDiff_const.prodMk contDiff_id)
  have hψd (t) : Differentiable ℝ (ψ t) := (hψc t).differentiable (by simp)
  have hθd (t) : Differentiable ℝ (θ t) := (hθc t).differentiable (by simp)
  have hψK (t) : ∀ x ∉ K, ψ t x = x := fun x hx ↦ hfix x (fun _ h ↦ hx h.2) t
  have hθK (t) : ∀ x ∉ K, θ t x = x := fun x hx ↦ by
    conv_lhs => rw [← hψK t x hx, hθψ]
  set F : ℝ → ℝ × ℝ → ℝ := fun r x ↦ G (r, ψ r x)
  have hF : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) ↦ F q.1 q.2 := hG.comp (contDiff_fst.prodMk hψ)
  have hcar (r) (q : SurfaceSpace) : overValue (F r) q ∈ M.toSurface.carrier ↔
      overValue (fun x ↦ G (0, x)) q ∈ M.toSurface.carrier :=
    hM.mem_iff (fun e he ↦ hlev e he r _) q.2.2
  set B := pulledFrame ψ θ A
  have hB : ContDiff ℝ ∞ B := contDiff_pulledFrame hψ hθ hA
  set H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace := fun r q i ↦
    planeLinear (B (r, heightTime q)) (M.toSurface.frame (overValue (F r) q) i)
  have hH : ContDiffOn ℝ ∞ (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2)
      (univ ×ˢ (M.pull hM (h 0)).carrier) := by
    refine contDiffOn_pi.2 fun i ↦ contDiffOn_planeLinear
      (hB.comp (contDiff_fst.prodMk (contDiff_heightTime.comp contDiff_snd))).contDiffOn
      ((contDiffOn_pi.1 M.toSurface.contDiffOn_frame i).comp (ContDiff.contDiffOn ?_)
        fun x hx ↦ (hcar x.1 x.2).2 hx.2)
    exact contDiff_const.prodMk ((hF.comp (contDiff_fst.prodMk
      (contDiff_heightTime.comp contDiff_snd))).prodMk contDiff_snd.snd.snd)
  have hθm : ContDiff ℝ ∞ (movePlane (θ 1)) := contDiff_movePlane (hθc 1)
  have hψm : ContDiff ℝ ∞ (movePlane (ψ 1)) := contDiff_movePlane (hψc 1)
  let e : SurfaceSpace ≃ₜ SurfaceSpace :=
    { toFun := movePlane (θ 1)
      invFun := movePlane (ψ 1)
      left_inv := fun q ↦ by simp [movePlane, hψθ, heightTime]
      right_inv := fun q ↦ by simp [movePlane, hθψ, heightTime]
      continuous_toFun := hθm.continuous
      continuous_invFun := hψm.continuous }
  refine IsEquivalent.symm ⟨K, hK, _, _, isFramedDiffeo_of_homeomorph e hθm hψm
    (fun q hq ↦ ?_) (fun q ↦ ?_) (FramingsIsotopic.symm ⟨H, ⟨hH.continuousOn, fun r ↦ ?_,
      fun r p hp ↦ ?_, fun r p hp hpK ↦ ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩)⟩
  · change movePlane (θ 1) q = q
    rw [movePlane, hθK 1 _ hq]
    rfl
  · have := (hcar 1 (movePlane (θ 1) q)).symm
    simp only [overValue, heightTime_movePlane, F, hψθ] at this
    exact this
  · exact hH.comp (f := fun p : SurfaceSpace ↦ (r, p)) (contDiff_prodMk_right r).contDiffOn
      fun p hp ↦ ⟨mem_univ r, hp⟩
  · have key := isTangentFrame_overValue hM (hF.comp (contDiff_const.prodMk contDiff_id))
      ((hcar r p).2 hp) (L := B (r, heightTime p))
      (injective_pulledFrame hψd hθd hθψ hψθ ((h r).injective _)) fun hr v ↦ ?_
    · have hc : (M.pull hM (h 0)).carrier = overValue (F r) ⁻¹' M.toSurface.carrier :=
        Set.ext fun q ↦ (hcar r q).symm
      rw [hc]
      exact key
    · have := DFunLike.congr_fun (fderiv_comp_pulledFrame (A := A) hψd hθd hθψ hψθ
        ((h r).contDiff.differentiable (by simp)) r (heightTime p)) v
      exact this.trans ((h r).fderiv_eq _ hr v)
  · have hB0 : B (r, heightTime p) = A (0, heightTime p) := by
      refine (pulledFrame_of_eventuallyEq (hψK r _ hpK) ?_).trans (hAK _ hpK r)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with x hx using hθK r x hx
    have hF0 : M.toSurface.frame (overValue (F r) p) =
        M.toSurface.frame (overValue (fun x ↦ G (0, x)) p) := by
      simp only [overValue, F, hψK r _ hpK]
      rcases hGK _ hpK with hc | hc | hc
      · rw [hc r]
      · exact hM.frame_eq_of_lt (hc r) (hc 0) _
      · exact hM.frame_eq_of_gt (hc r) (hc 0) _
    funext i
    change planeLinear (B (r, heightTime p)) (M.toSurface.frame (overValue (F r) p) i) = _
    rw [hB0, hF0]
    rfl
  · have hB0 : B (0, heightTime p) = A (0, heightTime p) :=
      pulledFrame_of_eventuallyEq (hψ0 _) (.of_forall fun x ↦ by
        conv_lhs => rw [← hψ0 x, hθψ]
        rfl)
    funext i
    change planeLinear (B (0, heightTime p)) (M.toSurface.frame (overValue (F 0) p) i) = _
    rw [hB0, show F 0 = fun x ↦ G (0, x) from funext fun x ↦ by simp only [F, hψ0]]
    rfl
  · funext i
    change _ = fderiv ℝ (movePlane (θ 1)) (movePlane (ψ 1) p) _
    rw [(hasFDerivAt_movePlane (hθd 1 _).hasFDerivAt).fderiv]
    rfl

/-- Pull-backs along the ends of a path of regular functions which, outside a compact set, is
constant or has its values near one end of the interval, are equivalent. -/
theorem FramedBordism.isEquivalent_along (hM : M.IsCollared δ) {g : ℝ → ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, IsRegular δ M.length (g r)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hout : ∀ x ∉ K, (∀ r ∈ Icc (0 : ℝ) 1, g r x = g 0 x) ∨ (∀ r ∈ Icc (0 : ℝ) 1, g r x < δ) ∨
      ∀ r ∈ Icc (0 : ℝ) 1, M.length - δ < g r x) :
    (M.along hM (h 0 (by simp))).IsEquivalent (M.along hM (h 1 (by simp))) := by
  set σ := Real.smoothTransition
  have hσ (r) : σ r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg r, Real.smoothTransition.le_one r⟩
  have h0 (r) (hr : r ≤ 0) : σ r = 0 := Real.smoothTransition.zero_of_nonpos hr
  have h1 (r) (hr : 1 ≤ r) : σ r = 1 := Real.smoothTransition.one_of_one_le hr
  have hG : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) ↦ g (σ q.1) q.2 :=
    hg.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hfr : ∀ x ∉ K, ∀ s ∈ Icc (0 : ℝ) 1,
      slopeFrame δ M.length (g s) x = slopeFrame δ M.length (g 0) x := fun x hx s hs ↦ by
    by_cases hx0 : g 0 x ∈ Ioo δ (M.length - δ)
    · have ev : g s =ᶠ[𝓝 x] g 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx,
          (h 0 (by simp)).contDiff.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hx0)]
          with y hy hy0
        rcases hout y hy with hc | hc | hc
        · exact hc s hs
        · linarith [hc 0 (by simp), hy0.1]
        · linarith [hc 0 (by simp), hy0.2]
      simp only [slopeFrame, planeSlope, ev.fderiv_eq, ev.eq_of_nhds]
    · rw [slopeFrame_eq_id hM.pos hx0, slopeFrame_eq_id hM.pos fun hs' ↦ ?_]
      rcases hout x hx with hc | hc | hc
      · exact hx0 (hc s hs ▸ hs')
      · linarith [hc s hs, hs'.1]
      · linarith [hc s hs, hs'.2]
  have hp (r s) (hs : s ∈ Icc (0 : ℝ) 1) (hr : σ r = s) :
      M.pull hM ((h _ (hσ r)).isPlaneFraming hM.pos) = M.along hM (h s hs) := by
    subst hr
    rfl
  rw [← hp 0 0 (by simp) (h0 0 le_rfl), ← hp 1 1 (by simp) (h1 1 le_rfl)]
  exact FramedBordism.isEquivalent_pull hM hG
    (contDiff_slopeFrame hM.pos (hG.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd
      fun q ↦ h _ (hσ q.1))
    (fun r ↦ (h _ (hσ r)).isPlaneFraming hM.pos)
    (fun r hr x ↦ by simp only [h0 r hr, h0 0 le_rfl])
    (fun r hr x ↦ by simp only [h1 r hr, h1 1 le_rfl]) hK
    (fun x hx r ↦ (hfr x hx _ (hσ r)).trans (hfr x hx _ (hσ 0)).symm) fun x hx ↦
      (hout x hx).imp (fun hc r ↦ (hc _ (hσ r)).trans (hc _ (hσ 0)).symm)
        (.imp (fun hc r ↦ hc _ (hσ r)) fun hc r ↦ hc _ (hσ r))

end CobordismLow
