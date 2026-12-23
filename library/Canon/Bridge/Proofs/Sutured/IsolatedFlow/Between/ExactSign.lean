/-
A sign next to the rim that is exactly the rate at which the field of a sheet lowers the height.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Tube
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FingerFamily
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetOrbits
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The exact sign next to the rim

On the rim of a sheet flow the height falls at a positive multiple of the sign.  Minus this rate,
read at the foot in a tube, continues to a sign that is a positive multiple of the old one on the
whole edge, is constant across the sheet next to the rim and makes the rate exact there.

## Main results

* `Canon.Sutured.SheetFlow.exists_exactSign`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Functions proportional on a regular level have proportional derivatives along it where they
vanish. -/
theorem mfderiv_eq_mul_of_eq_mul {h F u k : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {x : N}
    (hk : ContinuousAt k x) (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hx : h x = 0) (h0 : u x = 0)
    (heq : ∀ᶠ y in 𝓝 x, h y = 0 → F y = k y * u y) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x w = (0 : ℝ)) :
    rateAlong (fun _ => w) F x = k x * rateAlong (fun _ => w) u x := by
  obtain ⟨e, he, hxe, -, -, he0⟩ := exists_chart_function hh hd
  have hd1 : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      DifferentiableAt ℝ (f ∘ e.symm) (e x) := fun hf =>
    (SheetFlow.contDiffAt_comp_symm hf he hxe).differentiableAt (by simp)
  set d : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e x w
  have hd0 : d 0 = 0 := by
    have h1 := SheetFlow.mfderiv_eq_fderiv_comp_symm he hxe (hd1 hh) w
    rw [hw, Filter.EventuallyEq.fderiv_eq (f := fun z : EuclideanSpace ℝ (Fin 3) => z 0) (by
      filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with z hz
      show (h ∘ e.symm) z = z 0
      rw [Function.comp_apply, ← he0 _ (e.map_target hz), e.right_inv hz])] at h1
    rw [show (fun z : EuclideanSpace ℝ (Fin 3) => z 0) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) from rfl, ContinuousLinearMap.fderiv] at h1
    exact h1.symm
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => e x + t • d
  have hγ : HasDerivAt γ d 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add (e x)).congr_deriv (one_smul ℝ d)
  have hγ0 : γ 0 = e x := by simp [γ]
  have hline : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      HasDerivAt (fun t => f (e.symm (γ t))) (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w : ℝ) 0 := fun {f} hf => by
    rw [SheetFlow.mfderiv_eq_fderiv_comp_symm he hxe (hd1 hf) w]
    exact (hd1 hf).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hc : ContinuousAt (fun t => e.symm (γ t)) 0 :=
    (e.continuousAt_symm (by rw [hγ0]; exact e.map_source hxe)).comp hγ.continuousAt
  have hx0 : e.symm (γ 0) = x := by rw [hγ0, e.left_inv hxe]
  have hev : (fun t => F (e.symm (γ t))) =ᶠ[𝓝 0]
      fun t => k (e.symm (γ t)) * u (e.symm (γ t)) := by
    filter_upwards [hc.eventually (p := fun y => h y = 0 → F y = k y * u y)
      (show ∀ᶠ y in 𝓝 (e.symm (γ 0)), h y = 0 → F y = k y * u y by rwa [hx0]),
      hγ.continuousAt.eventually (e.open_target.mem_nhds (by rw [hγ0]; exact e.map_source hxe))]
      with t ht htt
    refine ht ?_
    rw [← he0 _ (e.map_target htt), e.right_inv htt]
    show e x 0 + t * d 0 = 0
    rw [he0 x hxe, hx, hd0]
    ring
  have hm := hasDerivAt_mul_of_eq_zero (a := fun t => k (e.symm (γ t)))
    (ContinuousAt.comp' (by rwa [hx0]) hc) (hline hu) (by rw [hx0, h0])
  simp only [hx0] at hm
  exact (hline hF).unique (hm.congr_of_eventuallyEq hev)

namespace SheetFlow

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {Q : Piece N}
  {φ : N → ℂ}

/-- A finger family that keeps all signs on the edge leads to a sign that is constant across the
sheet next to the rim and is there exactly the rate at which the sheet flow lowers the height. -/
theorem exists_exactSign (G : SheetFlow o Q.height Q.sign φ) (hφ : Q.IsSheet φ)
    (T : SheetTube Q.height φ)
    (hinv : ∀ᶠ y in 𝓝ˢ (Q.rim φ), rateAlong T.field Q.sign y = 0) :
    ∃ S : ℝ → N → ℝ, Q.IsFingerFamily φ S ∧ S 0 = Q.sign ∧
      (∀ x, Q.height x = 0 → (0 < S 1 x ↔ 0 < Q.sign x) ∧ (S 1 x = 0 ↔ Q.sign x = 0)) ∧
      (∀ᶠ y in 𝓝ˢ (Q.rim φ), rateAlong T.field (S 1) y = 0) ∧
      (∀ᶠ y in 𝓝ˢ (Q.rim φ), φ y = 1 → rateAlong G.field Q.height y = -(S 1 y)) ∧
      ∃ G' : SheetFlow o Q.height (S 1) φ, G'.field = G.field ∧ G'.height = G.height ∧
        (G.HasVanishingPattern → G'.HasVanishingPattern) := by
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Q.height := Q.isCompactSide.contMDiff
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Q.sign := Q.contMDiff_sign
  obtain ⟨c, hc, hrate⟩ := G.rate_rim
  set R := Q.rim φ
  have hR : IsClosed R :=
    (isClosed_eq hh.continuous continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const)
  set D := T.domain
  have hRD : ∀ x ∈ R, x ∈ D := fun x hx => by
    simpa [T.isFlow.map_zero] using (T.segment x hx.1.ge hx.2 0 (by simpa using T.width_pos.le)).1
  have hfoot : ContMDiffOn (𝓡 3) (𝓡 3) ∞ T.foot D :=
    T.isFlow.contMDiff.comp_contMDiffOn (T.contMDiffOn_arg.neg.prodMk contMDiffOn_id)
  -- where the sign and the height are those of the foot
  obtain ⟨W, hW, hRW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hinv
  have hnear : ∀ᶠ y in 𝓝ˢ R, y ∈ D ∧ |(φ y).arg| < T.width ∧
      ∀ r ∈ uIcc 0 (-(φ y).arg), T.flow r y ∈ W ∩ D := by
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨δ, hδ, hδW⟩ := exists_pos_orbit_mem T.isFlow (isCompact_singleton (x := x))
      (W := univ ×ˢ (W ∩ D)) (isOpen_univ.prod (hW.inter T.isOpen_domain))
      fun z hz => ⟨mem_univ _, by rw [hz]; exact ⟨hRW hx, hRD x hx⟩⟩
    have hev := eventually_orbit_mem T.isFlow (hW.inter T.isOpen_domain) (S := Icc (-δ) δ)
      isCompact_Icc fun r hr => (hδW x rfl r (abs_le.2 hr)).2
    have hsmall : ∀ᶠ y in 𝓝 x, |(φ y).arg| < min δ T.width :=
      (((T.contMDiffOn_arg).contMDiffAt (T.isOpen_domain.mem_nhds (hRD x hx))).continuousAt
        ).abs.eventually_lt_const (show |(φ x).arg| < min δ T.width by
          rw [hx.2]; simpa using lt_min hδ T.width_pos)
    filter_upwards [hev, hsmall, T.isOpen_domain.mem_nhds (hRD x hx)] with y hy hyθ hyD
    obtain ⟨hy1, hy2⟩ := lt_min_iff.1 hyθ
    refine ⟨hyD, hy2, fun r hr => hy r ?_⟩
    rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact ⟨by linarith [abs_le.1 hy1.le], by linarith [abs_le.1 hy1.le]⟩
  obtain ⟨V, hV, hRV, hV1⟩ := eventually_nhdsSet_iff_exists.1 hnear
  have hVD : V ⊆ D := fun y hy => (hV1 y hy).1
  have hedge : ∀ y ∈ V, Q.height y = 0 → T.foot y ∈ R ∧
      Q.sign (T.foot y) = Q.sign y := fun y hy h0 => by
    obtain ⟨-, hθ, horb⟩ := hV1 y hy
    obtain ⟨hge, h1, hfl⟩ := T.foot_spec h0.ge hθ.le
    have hb := (T.segment _ hge h1 _ hθ.le).2.2
    rw [hfl, h0] at hb
    exact ⟨⟨(hb T.depth_pos).symm, h1⟩,
      T.apply_flow_eq hs hW hW1 fun r hr => (horb r hr).1⟩
  -- the rate read at the foot, blended in
  set E := fun y => -rateAlong G.field Q.height (T.foot y) with hEdef
  have hEs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ E D :=
    ((contMDiff_rateAlong hh G.contMDiff_field).neg).comp_contMDiffOn hfoot
  have hdisj : Disjoint Vᶜ R := disjoint_left.2 fun x hx hxR => hx (hRV hxR)
  obtain ⟨χ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hV.isClosed_compl hR hdisj
  obtain ⟨O, hO, hVO, hO0⟩ := eventually_nhdsSet_iff_exists.1 h0
  set d := fun y => χ y * (E y - Q.sign y) with hddef
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d := fun y => by
    by_cases hy : y ∈ V
    · exact (χ.contMDiff y).mul
        ((hEs.contMDiffAt (T.isOpen_domain.mem_nhds (hVD hy))).sub (hs y))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds (hVO hy)] with z hz
      simp [hddef, hO0 z hz]
  set k := fun y => χ y * (c (T.foot y) - 1) with hkdef
  have hkc : Continuous k := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ V
    · exact χ.contMDiff.continuous.continuousAt.mul
        ((hc.continuousAt.comp (hfoot.continuousOn.continuousAt
          (T.isOpen_domain.mem_nhds (hVD hy)))).sub continuousAt_const)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hO.mem_nhds (hVO hy)] with z hz
      simp [hkdef, hO0 z hz]
  have hdk : ∀ y, Q.height y = 0 → d y = k y * Q.sign y ∧ -1 < k y := fun y h0y => by
    by_cases hy : y ∈ V
    · obtain ⟨hfR, hfs⟩ := hedge y hy h0y
      obtain ⟨hpos, hr⟩ := hrate _ hfR.1 hfR.2
      refine ⟨?_, ?_⟩
      · simp only [hddef, hkdef, hEdef]
        rw [hr, hfs]
        ring
      · obtain ⟨hχ0, hχ1⟩ := h01 y
        simp only [hkdef]
        rcases hχ1.eq_or_lt with e | e
        · rw [e]; linarith
        · nlinarith [mul_nonneg hχ0 hpos.le]
    · simp [hddef, hkdef, hO0 y (hVO hy)]
  set S : ℝ → N → ℝ := fun t y => Q.sign y + Real.smoothTransition t * d y with hSdef
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t => hs.add (contMDiff_const.mul hd)
  set K : ℝ → N → ℝ := fun t y => 1 + Real.smoothTransition t * k y with hKdef
  have hSK : ∀ t y, Q.height y = 0 → S t y = K t y * Q.sign y ∧ 0 < K t y := fun t y hy => by
    obtain ⟨he, hlt⟩ := hdk y hy
    refine ⟨by simp only [hSdef, hKdef, he]; ring, ?_⟩
    rcases (Real.smoothTransition.le_one t).eq_or_lt with e | e
    · simp only [hKdef, e]; linarith
    · simp only [hKdef]; nlinarith [Real.smoothTransition.nonneg t]
  have hsz : ∀ t x, Q.height x = 0 → S t x = 0 → Q.sign x = 0 := fun t x hx h0t => by
    obtain ⟨he, hp⟩ := hSK t x hx
    exact (mul_eq_zero.1 (he ▸ h0t)).resolve_left hp.ne'
  have hreg : ∀ x, Q.height x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Q.height x ≠ 0 := Q.isCompactSide.regular
  have hder : ∀ t x, Q.height x = 0 → Q.sign x = 0 → ∀ w : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Q.height x w = (0 : ℝ) →
      rateAlong (fun _ => w) (S t) x = K t x * rateAlong (fun _ => w) Q.sign x :=
    fun t x hx h0x w hw =>
    mfderiv_eq_mul_of_eq_mul hh (hSs t) hs
      (continuous_const.add (continuous_const.mul hkc)).continuousAt (hreg x hx) hx h0x
      (Eventually.of_forall fun y hy => (hSK t y hy).1) hw
  have htr : ∀ x, Q.height x = 0 → Q.sign x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (Q.height y, Q.sign y)) x) := fun x hx h0x =>
    Q.transverse x hx (by simp [h0x])
  have hcross : Q.IsCrossingSign φ Q.sign := ⟨hs, htr, fun x hx h0x =>
    hφ.transverse_sutures x hx.1 h0x hx.2⟩
  have hfam : Q.IsFingerFamily φ S :=
    { contMDiff := (hs.comp contMDiff_snd).add
        ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (hd.comp contMDiff_snd))
      eq_zero := fun t ht => by
        simp [hSdef, Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero]
      eq_one := fun t ht => by
        simp [hSdef, Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
      transverse := fun t x hx h0t => by
        have h0x := hsz t x hx h0t
        obtain ⟨w, hw⟩ := htr x hx h0x ((0 : ℝ), (1 : ℝ))
        obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply
          ((hh x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)) w).symm.trans
            hw)
        refine surjective_mfderiv_pair ((hh x).mdifferentiableAt (by simp))
          ((hSs t x).mdifferentiableAt (by simp)) (hreg x hx) (v := w) hw1 fun hz => ?_
        have h1 := hder t x hx h0x w hw1
        rw [show rateAlong (fun _ => w) (S t) x = (0 : ℝ) from hz,
          show rateAlong (fun _ => w) Q.sign x = (1 : ℝ) from hw2, mul_one] at h1
        linarith [(hSK t x hx).2]
      allowed := fun t x hx h0t => by
        have h0x := hsz t x hx.1 h0t
        obtain ⟨w, hw1, hw2, hw3⟩ := hcross.exists_allowed hφ.contMDiff_im hx h0x
        exact ⟨w, hw1, hw2, lt_of_lt_of_eq (mul_pos (hSK t x hx.1).2 hw3)
          (hder t x hx.1 h0x w hw1).symm⟩ }
  have hsign : ∀ x, Q.height x = 0 →
      (0 < S 1 x ↔ 0 < Q.sign x) ∧ (S 1 x = 0 ↔ Q.sign x = 0) := fun x hx => by
    obtain ⟨he, hp⟩ := hSK 1 x hx
    rw [he]
    exact ⟨mul_pos_iff_of_pos_left hp, mul_eq_zero.trans (or_iff_right hp.ne')⟩
  have hS0 : S 0 = Q.sign := funext fun y => by simp [hSdef, Real.smoothTransition.zero]
  have hone : ∀ᶠ y in 𝓝ˢ R, S 1 =ᶠ[𝓝 y] E := by
    obtain ⟨O₁, hO₁, hRO₁, hO₁1⟩ := eventually_nhdsSet_iff_exists.1 h1
    filter_upwards [hO₁.mem_nhdsSet.2 hRO₁] with y hy
    filter_upwards [hO₁.mem_nhds hy] with z hz
    simp [hSdef, hddef, hO₁1 z hz, Real.smoothTransition.one]
  have hexact : ∀ᶠ y in 𝓝ˢ R, φ y = 1 → rateAlong G.field Q.height y = -(S 1 y) := by
    filter_upwards [hone] with y hy h1y
    rw [hy.self_of_nhds]
    simp [hEdef, SheetTube.foot, h1y, T.isFlow.map_zero]
  have hinv1 : ∀ᶠ y in 𝓝ˢ R, rateAlong T.field (S 1) y = 0 := by
    filter_upwards [hone, hV.mem_nhdsSet.2 hRV] with y hy hyV
    rw [rateAlong, hy.mfderiv_eq]
    have hcv : Continuous fun r => T.flow r y :=
      T.isFlow.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hcv.tendsto (0 : ℝ))
      (T.isOpen_domain.mem_nhds (show T.flow 0 y ∈ D by rw [T.isFlow.map_zero]; exact hVD hyV)))
    have hev : (fun r => E (T.flow r y)) =ᶠ[𝓝 (0 : ℝ)] fun _ => E y := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      simp only [hEdef, SheetTube.foot]
      rw [T.arg_eq_add (t := r) (y := y) fun u hu => hball ?_, ← T.isFlow.map_add]
      · congr 3
        ring
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr ⊢
        refine lt_of_le_of_lt ?_ hr
        simpa using abs_sub_left_of_mem_uIcc hu
    have hd0 := hasDerivAt_map_curve (T.isFlow.isIntegralCurve y) (t := 0) (G := E)
      (by rw [T.isFlow.map_zero]
          exact (hEs.contMDiffAt (T.isOpen_domain.mem_nhds (hVD hyV))).mdifferentiableAt
            (by simp))
      (v := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) E y (T.field y)) (by rw [T.isFlow.map_zero])
    exact hd0.unique ((hasDerivAt_const (0 : ℝ) (E y)).congr_of_eventuallyEq hev)
  let G' : SheetFlow o Q.height (S 1) φ :=
    { G with
      rate_rim := ⟨fun _ => 1, continuous_const, fun x hx h1x => ⟨one_pos, by
        rw [(eventually_nhdsSet_iff_forall.1 hexact x ⟨hx, h1x⟩).self_of_nhds h1x, one_mul]⟩⟩
      rate_sign := fun x hx h1x h0x => by
        have h0 := (hsign x hx).2.1 h0x
        have hw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Q.height x (G.field x) = (0 : ℝ) := by
          have := (hrate x hx h1x).2
          rw [h0, mul_zero, neg_zero] at this
          exact this
        exact lt_of_lt_of_eq (mul_pos (hSK 1 x hx).2 (G.rate_sign x hx h1x h0))
          (hder 1 x hx h0 _ hw).symm
      height_rim := fun x hx h1x => ⟨(G.height_rim x hx h1x).1.trans (hsign x hx).1.symm,
        (G.height_rim x hx h1x).2.trans (hsign x hx).2.symm⟩ }
  exact ⟨S, hfam, hS0, hsign, hinv1, hexact, G', rfl, rfl, fun hG e m hd hd0 hm =>
    hG e m ⟨hd.1, fun x hx h1x h0x => hd.2.1 x hx h1x ((hsign x hx).2.2 h0x), hd.2.2⟩ hd0 hm⟩

end SheetFlow

end Canon.Sutured
