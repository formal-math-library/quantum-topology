/-
Smooth loops crossing once can be made transverse by an isotopy.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Surface.CrossOnce
import Canon.Surface.SmoothLoop
import Canon.Lemmas.Surface.SmoothLoop

/-!
# Smooth loops which cross once, made transverse

`Surface.CrossOnce` is topological: two smooth loops which cross once may be tangent.  At such a
point the second loop is, in a band about the first, the graph of a function of changing sign
over the first variable; adding to the function a small multiple of the parameter, cut off near
the point, keeps the number of common points and makes the crossing transverse.  The loops so
obtained form a smooth family, so a diffeomorphism isotopic to the identity carries one to the
other.

## Main results

* `Surface.IsSmoothLoop.exists_simpleClosedCurve`: a loop as a parametrised curve of period one.
* `Surface.mul_snd_neg_of_crossOnce`: a loop changes sides where it crosses once.
* `Surface.CrossOnce.exists_transverse`: the transverse pair.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- A loop is the image of a simple closed curve of period one. -/
theorem IsSmoothLoop.exists_simpleClosedCurve {C : Set S} (h : IsSmoothLoop (𝓡 2) C) :
    ∃ γ : SimpleClosedCurve (𝓡 2) S, γ.range = C := by
  obtain ⟨c, hc, hper, hd, hinj, rfl⟩ := h.exists_periodic
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  refine ⟨⟨fun t => c (2 * Real.pi * t),
    hc.comp (contDiff_const.mul contDiff_id).contMDiff, fun t => ?_, fun s t e => ?_,
    fun t => ?_⟩, ?_⟩
  · change c (2 * Real.pi * (t + 1)) = c (2 * Real.pi * t)
    rw [mul_add, mul_one, hper]
  · obtain ⟨k, hk⟩ := hinj _ _ e
    refine ⟨-k, mul_left_cancel₀ hpi ?_⟩
    push_cast
    linarith
  · have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [show (fun t => c (2 * Real.pi * t)) = c ∘ fun t => 2 * Real.pi * t from rfl,
      mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t (hc.mdifferentiableAt (by simp))
        h2.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, h2.hasFDerivAt.fderiv]
    intro h0
    refine hd (2 * Real.pi * t) (ContinuousLinearMap.ext_ring ?_)
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (2 * Real.pi * t) ((1 : ℝ) • (2 * Real.pi)) = 0 := h0
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c (2 * Real.pi * t)
    have h4 : D ((2 * Real.pi) • (1 : ℝ)) = 0 :=
      (congrArg D (mul_comm (2 * Real.pi) 1)).trans h3
    rw [map_smul] at h4
    exact (smul_eq_zero.1 h4).resolve_left hpi
  · exact (mul_left_surjective₀ hpi).range_comp c

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The velocity at an integer parameter is the velocity at zero. -/
private theorem velocity_intCast (γ : SimpleClosedCurve (𝓡 2) S) (n : ℤ) :
    γ.velocity n = γ.velocity 0 := by
  obtain ⟨γ', hγ', -, hv⟩ := γ.exists_shift n
  have h := hv 0
  rw [zero_add] at h
  rw [← h]
  refine congrArg (fun f : ℝ → S => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 (1 : ℝ)) (funext fun t => ?_)
  exact (hγ' t).trans (by simpa using γ.periodic.int_mul n t)

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The velocity of a curve which near `0` runs along the path `L` of a band. -/
private theorem velocity_eq_of_lift {γ : SimpleClosedCurve (𝓡 2) S} {e : ℝ × ℝ → S}
    (he : IsAnnularBand (𝓡 2) e) {L : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hL : HasDerivAt L v t) (hev : γ.toFun =ᶠ[𝓝 t] e ∘ L) :
    γ.velocity t = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (L t) v := by
  rw [SimpleClosedCurve.velocity, hev.mfderiv_eq, mfderiv_comp t
    (he.contMDiff.mdifferentiableAt (by simp)) hL.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv]
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (L t) ((1 : ℝ) • v) = _
  rw [one_smul]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- Two curves meeting only at parameters `0` are transverse if the second leaves the axis of a
band about the first. -/
private theorem isTransverse_of_lift {a b : SimpleClosedCurve (𝓡 2) S} {e : ℝ × ℝ → S}
    (he : IsAnnularBand (𝓡 2) e) (hcore : ∀ x, e (x, 0) = a x) {L : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hL : HasDerivAt L v 0) (hL0 : L 0 = (0, 0)) (hev : b.toFun =ᶠ[𝓝 0] e ∘ L) (hv : v.2 ≠ 0)
    (h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m) : a.IsTransverse b := by
  intro s t hst
  obtain ⟨⟨m, rfl⟩, n, rfl⟩ := h1 s t hst
  have hx : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const _ _)
  rw [velocity_intCast, velocity_intCast,
    velocity_eq_of_lift he hx (.of_forall fun u => (hcore u).symm),
    velocity_eq_of_lift he hL hev, hL0]
  set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0) with hD
  have hbij : Bijective D := he.bijective_mfderiv _
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨u, rfl⟩ := hbij.2 z
  refine Submodule.mem_span_pair.2 ⟨u.1 - u.2 / v.2 * v.1, u.2 / v.2, ?_⟩
  change (u.1 - u.2 / v.2 * v.1) • D (1, 0) + (u.2 / v.2) • D v = D u
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext
  · simp
  · simp [div_mul_cancel₀ _ hv]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- A loop crossing a set once, at a point where the set is the core of a band, changes the side
of the band there. -/
theorem mul_snd_neg_of_crossOnce {A : Set S} {b : ℝ → S} (hbc : Continuous b)
    (hbi : ∀ s t, b s = b t → ∃ m : ℤ, t = s + m) (h : CrossOnce A (range b)) (hbA : b 0 ∈ A)
    {e : ℝ × ℝ → S} (he : IsAnnularBand (𝓡 2) e) (hA : ∀ q, e q ∈ A → q.2 = 0) {u : ℝ}
    (h0 : b 0 = e (u, 0)) {L : ℝ → ℝ × ℝ}
    (hL : ContinuousAt L 0) (hL0 : L 0 = (u, 0)) (hev : ∀ᶠ t in 𝓝 0, e (L t) = b t)
    (hne : ∀ᶠ t in 𝓝[≠] 0, (L t).2 ≠ 0) :
    ∀ᶠ t in 𝓝[>] 0, (L (-t)).2 * (L t).2 < 0 := by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h
  have hp : φ (0, 0) = b 0 := by
    have : b 0 ∈ A ∩ range b := ⟨hbA, ⟨0, rfl⟩⟩
    rw [hab, mem_singleton_iff] at this
    exact this.symm
  have : Nonempty (ℝ × ℝ) := ⟨(0, 0)⟩
  set ψ := invFun φ with hψ
  have hφψ : ∀ {y}, y ∈ range φ → φ (ψ y) = y := fun ⟨q, hq⟩ => invFun_eq ⟨q, hq⟩
  -- a box in which the band lies in the chart
  obtain ⟨ρ, hρ, hbox⟩ : ∃ ρ > 0, ∀ q ∈ Metric.ball ((u, 0) : ℝ × ℝ) ρ, e q ∈ range φ := by
    have : e ⁻¹' range φ ∈ 𝓝 ((u, 0) : ℝ × ℝ) :=
      he.contMDiff.continuous.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds
        ⟨(0, 0), by rw [hp, h0]⟩)
    exact Metric.mem_nhds_iff.1 this
  have hLt : ∀ᶠ t in 𝓝 (0 : ℝ), L t ∈ Metric.ball ((u, 0) : ℝ × ℝ) ρ :=
    hL.eventually (Metric.isOpen_ball.mem_nhds (by rw [hL0]; exact Metric.mem_ball_self hρ))
  obtain ⟨τ, hτ, hτall⟩ := Metric.eventually_nhds_iff.1
    ((hLt.and hev).and (eventually_nhdsWithin_iff.1 hne))
  have hmin : 0 < min τ (1 / 2) := lt_min hτ (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hmin] with t ht
  have hlt : ∀ s ∈ Icc (-t) t, dist s 0 < τ := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.2, min_le_left τ (1 / 2)]
  have hmem : ∀ s ∈ Icc (-t) t, b s ∈ range φ := fun s hs => by
    rw [← (hτall (hlt s hs)).1.2]
    exact hbox _ (hτall (hlt s hs)).1.1
  -- the chart's coordinate along the second curve is injective
  set g : ℝ → ℝ := fun s => (ψ (b s)).2 with hg
  have hψc : ContinuousOn (fun s => ψ (b s)) (Icc (-t) t) := by
    rw [hφ.isEmbedding.isInducing.continuousOn_iff]
    exact hbc.continuousOn.congr fun s hs => hφψ (hmem s hs)
  have hzero : ∀ s ∈ Icc (-t) t, (ψ (b s)).1 = 0 := fun s hs => by
    have : ψ (b s) ∈ φ ⁻¹' range b := by
      rw [mem_preimage, hφψ (hmem s hs)]
      exact ⟨s, rfl⟩
    rwa [hb] at this
  have hginj : InjOn g (Icc (-t) t) := fun s hs s' hs' hss => by
    have e1 : ψ (b s) = ψ (b s') := Prod.ext ((hzero s hs).trans (hzero s' hs').symm) hss
    have e2 := congrArg φ e1
    rw [hφψ (hmem s hs), hφψ (hmem s' hs')] at e2
    obtain ⟨m, hm⟩ := hbi s s' e2
    obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2
      ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2, ht.2, min_le_right τ (1 / 2)],
        by linarith [hs.1, hs.2, hs'.1, hs'.2, ht.2, min_le_right τ (1 / 2)]⟩)
    simpa using hm.symm
  have hg0 : g 0 = 0 := by
    have : ψ (b 0) = (0, 0) := by
      apply hφ.injective
      rw [hφψ (hmem 0 ⟨by linarith [ht.1], ht.1.le⟩), hp]
    simp [hg, this]
  have hl : -t ∈ Icc (-t) t := ⟨le_rfl, by linarith [ht.1]⟩
  have hr : t ∈ Icc (-t) t := ⟨by linarith [ht.1], le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc (-t) t := ⟨by linarith [ht.1], ht.1.le⟩
  have hopp : g (-t) * g t < 0 := by
    rcases (continuous_snd.comp_continuousOn hψc).strictMonoOn_of_injOn_Icc'
        (by linarith [ht.1]) hginj with hm | hm
    · have h1 := hm hl h0m (by linarith [ht.1])
      have h2 := hm h0m hr ht.1
      exact mul_neg_of_neg_of_pos (h1.trans_eq hg0) (hg0.symm.trans_lt h2)
    · have h1 := hm hl h0m (by linarith [ht.1])
      have h2 := hm h0m hr ht.1
      exact mul_neg_of_pos_of_neg (hg0.symm.trans_lt h1) (h2.trans_eq hg0)
  -- the segment between the two points would stay on one side
  by_contra hcon
  set ℓ : ℝ → ℝ × ℝ := fun l => (1 - l) • L (-t) + l • L t with hℓ
  have hℓball : ∀ l ∈ Icc (0 : ℝ) 1, ℓ l ∈ Metric.ball ((u, 0) : ℝ × ℝ) ρ := fun l hl' =>
    (convex_ball ((u, 0) : ℝ × ℝ) ρ) (hτall (hlt _ hl)).1.1 (hτall (hlt _ hr)).1.1
      (by linarith [hl'.2]) hl'.1 (by ring)
  have hℓne : ∀ l ∈ Icc (0 : ℝ) 1, (ℓ l).2 ≠ 0 := fun l hl' => by
    have hy1 := (hτall (hlt _ hl)).2 (neg_ne_zero.2 ht.1.ne')
    have hy2 := (hτall (hlt _ hr)).2 ht.1.ne'
    have hpos : 0 < (L (-t)).2 * (L t).2 := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hy1 hy2).symm
    simp only [hℓ, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases mul_pos_iff.1 hpos with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact ((convex_Ioi (0 : ℝ)) p1 p2 (sub_nonneg.2 hl'.2) hl'.1 (by ring)).ne'
    · exact ((convex_Iio (0 : ℝ)) p1 p2 (sub_nonneg.2 hl'.2) hl'.1 (by ring)).ne
  have hec : ContinuousOn (fun l => ψ (e (ℓ l))) (Icc (0 : ℝ) 1) := by
    rw [hφ.isEmbedding.isInducing.continuousOn_iff]
    refine (he.contMDiff.continuous.comp (by fun_prop : Continuous ℓ)).continuousOn.congr
      fun l hl' => hφψ (hbox _ (hℓball l hl'))
  have hoff : ∀ l ∈ Icc (0 : ℝ) 1, (ψ (e (ℓ l))).2 ≠ 0 := fun l hl' hz => by
    have : ψ (e (ℓ l)) ∈ φ ⁻¹' A := by rw [ha]; exact hz
    rw [mem_preimage, hφψ (hbox _ (hℓball l hl'))] at this
    exact hℓne l hl' (hA _ this)
  have h01 : (ψ (e (ℓ 0))).2 = g (-t) ∧ (ψ (e (ℓ 1))).2 = g t := by
    constructor <;> simp [hℓ, hg, (hτall (hlt _ hl)).1.2, (hτall (hlt _ hr)).1.2]
  have hc2 := continuous_snd.comp_continuousOn hec
  rcases mul_neg_iff.1 hopp with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · obtain ⟨l, hl', hz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc2
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h01.2.trans_le p2.le, p1.le.trans_eq h01.1.symm⟩)
    exact hoff l hl' hz
  · obtain ⟨l, hl', hz⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc2
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h01.1.trans_le p1.le, p2.le.trans_eq h01.2.symm⟩)
    exact hoff l hl' hz

/-- **A crossing made transverse.**  If two loops cross once, an isotopy carries the second to a
loop which meets the first transversely in one point. -/
theorem CrossOnce.exists_transverse (o : Manifold.Orientation (𝓡 2) S) {C D : Set S}
    (hC : IsSmoothLoop (𝓡 2) C) (hD : IsSmoothLoop (𝓡 2) D) (h : CrossOnce C D) :
    ∃ (a b : SimpleClosedCurve (𝓡 2) S) (f : S → S), IsIsotopicToIdIn (𝓡 2) univ f ∧
      a.range = C ∧ b.range = f '' D ∧ a.IsTransverse b ∧ a 0 = b 0 ∧
      ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := by
  obtain ⟨a₁, rfl⟩ := hC.exists_simpleClosedCurve
  obtain ⟨b₁, rfl⟩ := hD.exists_simpleClosedCurve
  -- shift both curves to the crossing
  obtain ⟨φ, -, hab, -, -⟩ := id h
  set p := φ (0, 0) with hp
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ a₁.range ∩ b₁.range := by rw [hab]; exact mem_singleton p
  obtain ⟨a, ha', hra, -⟩ := a₁.exists_shift s₀
  obtain ⟨b, hb', hrb, -⟩ := b₁.exists_shift t₀
  rw [← hra, ← hrb] at h hab ⊢
  have ha0 : a 0 = p := by rw [ha', zero_add]; exact hs₀
  have hb0 : b 0 = p := by rw [hb', zero_add]; exact ht₀
  have h0 : a 0 = b 0 := ha0.trans hb0.symm
  have h1 : ∀ s t, a s = b t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t hst => by
    have hm : a s ∈ a.range ∩ b.range := ⟨⟨s, rfl⟩, t, hst.symm⟩
    rw [hab, mem_singleton_iff] at hm
    obtain ⟨m, hm1⟩ := a.injective_mod 0 s (ha0.trans hm.symm)
    obtain ⟨n, hn1⟩ := b.injective_mod 0 t (hb0.trans (hm.symm.trans hst))
    exact ⟨⟨m, by linarith⟩, n, by linarith⟩
  obtain ⟨e, he, hcore⟩ := Canon.exists_annularBand o.toOther a
  obtain ⟨L, hLs, hL0, hLev⟩ := (he.isBandOn (w := 1) one_pos).exists_lift (z := (0 : ℝ))
    (mk_zero_mem_strip one_pos 0) b.contMDiff_toFun (by rw [hcore, h0])
  have hLd : HasDerivAt L (deriv L 0) 0 := (hLs.differentiableAt (by simp)).hasDerivAt
  have hev0 : b.toFun =ᶠ[𝓝 0] e ∘ L := hLev.mono fun u hu => hu.2.symm
  by_cases hη : (deriv L 0).2 ≠ 0
  · exact ⟨a, b, id, IsIsotopicToIdIn.id, rfl, (image_id _).symm,
      isTransverse_of_lift he hcore hLd hL0 hev0 hη h1, h0, h1⟩
  replace hη := not_not.1 hη
  have hx0 : (deriv L 0).1 ≠ 0 := fun hx => by
    have hv := velocity_eq_of_lift he hLd hev0
    replace hv : b.velocity 0 = 0 := by
      rw [hv, show deriv L 0 = 0 from Prod.ext hx hη]
      exact (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (L 0)).map_zero
    exact b.immersion 0 hv
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (L t).2 ≠ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hLev, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht1 ht0 hz
    have hat : a (L t).1 = b t := by
      rw [← hcore, show (((L t).1, 0) : ℝ × ℝ) = L t from Prod.ext rfl hz.symm, ht.2]
    obtain ⟨-, n, rfl⟩ := h1 _ _ hat
    exact ht0 (by
      rw [int_eq_zero_of_abs_lt (m := n) (by simpa [Real.dist_eq] using ht1)]
      simp)
  have hopp := mul_snd_neg_of_crossOnce b.contMDiff_toFun.continuous b.injective_mod h
    ⟨0, h0⟩ he (fun q ⟨x, hx⟩ => (he.injective_mod q (x, 0) (by rw [hcore]; exact hx.symm)).1)
    (h0.symm.trans (hcore 0).symm) hLs.continuousAt hL0 (hLev.mono fun t ht => ht.2) hne
  -- the window
  have hslope : ∀ᶠ t in 𝓝 (0 : ℝ), (deriv L t).1 ≠ 0 := by
    have hc : ContinuousAt (fun t => fderiv ℝ L t 1) 0 :=
      (hLs.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
    simp only [fderiv_apply_one_eq_deriv] at hc
    exact hc.fst.eventually_ne hx0
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), |(L t).1| < 1 / 4 :=
    hLs.continuousAt.fst.abs.eventually_lt continuousAt_const (by rw [hL0]; norm_num)
  obtain ⟨τ, hτ, hτall⟩ := Metric.eventually_nhds_iff.1
    (((hLev.and hslope).and hsmall).and
      ((eventually_nhdsWithin_iff.1 hne).and (eventually_nhdsWithin_iff.1 hopp)))
  obtain ⟨δ, hδ, hδτ, hδ4⟩ : ∃ δ, 0 < δ ∧ δ < τ ∧ δ < 1 / 4 :=
    ⟨min τ (1 / 4) / 2, by positivity,
      (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  have hwin : ∀ {t : ℝ}, |t| ≤ δ → dist t 0 < τ := fun {t} ht => by
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt hδτ
  have hxinj : ∀ {s t : ℝ}, |s| ≤ δ → |t| ≤ δ → (L s).1 = (L t).1 → s = t := by
    have key : ∀ {s t : ℝ}, |s| ≤ δ → |t| ≤ δ → s < t → (L s).1 ≠ (L t).1 := by
      intro s t hs ht hlt heq
      have hd : ∀ u ∈ Icc s t, HasDerivAt (fun u => (L u).1) (deriv L u).1 u := fun u hu => by
        have hu' : |u| ≤ δ :=
          abs_le.2 ⟨(abs_le.1 hs).1.trans hu.1, hu.2.trans (abs_le.1 ht).2⟩
        exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
          ((((hτall (hwin hu')).1.1.1).1.differentiableAt (by simp)).hasDerivAt)
      obtain ⟨u, hu, hu0⟩ := exists_hasDerivAt_eq_zero hlt
        (fun u hu => (hd u hu).continuousAt.continuousWithinAt) heq
        (fun u hu => hd u (Ioo_subset_Icc_self hu))
      have hu' : |u| ≤ δ :=
        abs_le.2 ⟨(abs_le.1 hs).1.trans hu.1.le, hu.2.le.trans (abs_le.1 ht).2⟩
      exact (hτall (hwin hu')).1.1.2 hu0
    intro s t hs ht heq
    rcases lt_trichotomy s t with hlt | rfl | hlt
    · exact absurd heq (key hs ht hlt)
    · rfl
    · exact absurd heq.symm (key ht hs hlt)
  -- the side of the band on which the curve runs
  set σ := (L δ).2 with hσ
  have hσ0 : σ ≠ 0 := (hτall (hwin (abs_of_pos hδ).le)).2.1 hδ.ne'
  have hLc : ∀ t, |t| ≤ δ → ContinuousAt (fun u => (L u).2) t := fun t ht =>
    ((hτall (hwin ht)).1.1.1).1.continuousAt.snd
  have hnz : ∀ t, |t| ≤ δ → t ≠ 0 → (L t).2 ≠ 0 := fun t ht ht0 => (hτall (hwin ht)).2.1 ht0
  have hpos : ∀ t, 0 < t → t ≤ δ → 0 < (L t).2 * σ := fun t ht htδ => by
    by_contra hcon
    rcases eq_or_lt_of_le htδ with rfl | hlt
    · exact hcon (mul_self_pos.2 hσ0)
    have hc : ContinuousOn (fun u => (L u).2 * σ) (Icc t δ) := fun u hu =>
      ((hLc u (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)).mul continuousAt_const).continuousWithinAt
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hlt.le hc
      (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon, mul_self_nonneg σ⟩)
    exact hnz u (abs_le.2 ⟨by linarith [hu.1], hu.2⟩) (by linarith [hu.1])
      ((mul_eq_zero.1 hu0).resolve_right hσ0)
  have hsign : ∀ t, |t| ≤ δ → t ≠ 0 → 0 < (L t).2 * (σ * t) := fun t ht ht0 => by
    rcases lt_or_gt_of_ne ht0 with hneg | hgt
    · have htn : |-t| ≤ δ := (abs_neg t).trans_le ht
      have h2 := (hτall (hwin htn)).2.2 (show (0 : ℝ) < -t by linarith)
      rw [neg_neg] at h2
      have h3 := hpos (-t) (by linarith) ((le_abs_self _).trans htn)
      have h4 : (L t).2 * σ < 0 := by
        by_contra hcon
        have := mul_nonneg (not_lt.1 hcon) h3.le
        nlinarith [mul_self_pos.2 hσ0]
      nlinarith
    · nlinarith [hpos t hgt ((le_abs_self _).trans ht)]
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hχ : ∀ t, δ / 2 ≤ |t| → χ t = 0 := fun t ht =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq] using ht)
  set P : ℝ → ℝ → ℝ × ℝ := fun v t => ((L t).1, (L t).2 + v * (σ * t) * χ t) with hP
  -- near the crossing the perturbed curves avoid the rest of the loop
  have hap : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ z ∈ Icc (-(δ / 2)) (δ / 2) ×ˢ Icc δ (1 - δ),
      e (P v z.1) ≠ b z.2 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun z hz => ?_
    have hzw : |z.1| ≤ δ := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hne' : e (P 0 z.1) ≠ b z.2 := fun heq => by
      have hP0 : P 0 z.1 = L z.1 := by simp [hP]
      rw [hP0, (hτall (hwin hzw)).1.1.1.2] at heq
      obtain ⟨k, hk⟩ := b.injective_mod _ _ heq
      have h2 := hz.1
      have h3 := hz.2
      have hk0 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [h2.2, h3.1]
      have hk1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h2.1, h3.2]
      have := Int.cast_lt.1 hk0
      have := Int.cast_lt.1 hk1
      omega
    have hLz : ContinuousAt L z.1 := (hτall (hwin hzw)).1.1.1.1.continuousAt
    have hc : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => (e (P y.1 y.2.1), b y.2.2)) (0, z) := by
      have hLy : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => L y.2.1) (0, z) :=
        ContinuousAt.comp (x := ((0 : ℝ), z)) (f := fun y : ℝ × (ℝ × ℝ) => y.2.1) hLz
          (by fun_prop)
      refine ContinuousAt.prodMk ?_ ((b.contMDiff_toFun.continuous.comp
        (continuous_snd.comp continuous_snd)).continuousAt)
      refine ContinuousAt.comp (x := ((0 : ℝ), z)) he.contMDiff.continuous.continuousAt ?_
      exact hLy.fst.prodMk (hLy.snd.add (((continuousAt_fst).mul (by fun_prop)).mul
        (χ.continuous.continuousAt.comp (by fun_prop))))
    exact hc.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne')
  obtain ⟨ε₁, hε₁, hε₁ap⟩ := Metric.eventually_nhds_iff.1 hap
  set ε := ε₁ / 2 with hε
  have hεpos : 0 < ε := by positivity
  -- the family
  set H : ℝ × ℝ → S := fun z => if |z.2 - round z.2| < δ
    then e (P (z.1 * ε) (z.2 - round z.2)) else b z.2 with hH
  have hbP : ∀ (v t : ℝ), |t| ≤ δ → δ / 2 ≤ |t| → e (P v t) = b t := fun v t ht ht' => by
    have : P v t = L t := by simp [hP, hχ t ht']
    rw [this, (hτall (hwin ht)).1.1.1.2]
  have hHout : ∀ (u t : ℝ), δ / 2 ≤ |t - round t| → H (u, t) = b t := fun u t ht => by
    rw [hH]
    dsimp only
    split_ifs with hlt
    · rw [hbP _ _ hlt.le ht]
      simpa using b.periodic.sub_int_mul_eq (round t) (x := t)
    · rfl
  have hround : ∀ (m : ℤ) (t : ℝ), |t - m| < 1 / 2 → round t = m := fun m t ht => by
    obtain ⟨p1, p2⟩ := abs_lt.1 ht
    exact round_eq_iff.2 ⟨by linarith, by linarith⟩
  have hfar : ∀ (t₁ : ℝ) (r : ℝ), r < |t₁ - round t₁| →
      ∀ᶠ t : ℝ in 𝓝 t₁, r < |t - round t| := by
    intro t₁ r hr
    filter_upwards [Metric.ball_mem_nhds t₁ (sub_pos.2 hr)] with t ht
    have h2 := round_le t₁ (round t)
    have h3 := abs_sub_le t₁ t (round t : ℝ)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at ht
    linarith
  have hnearH : ∀ (z : ℝ × ℝ), |z.2 - round z.2| < δ →
      H =ᶠ[𝓝 z] fun y => e (P (y.1 * ε) (y.2 - round z.2)) := fun z hz => by
    filter_upwards [((continuous_snd.sub continuous_const).abs.continuousAt (x := z)).eventually_lt
      continuousAt_const hz] with y hy
    have hy' : |y.2 - (round z.2 : ℝ)| < δ := hy
    rw [hH]
    dsimp only
    rw [hround (round z.2) y.2 (by linarith), if_pos hy']
  have hPs : ∀ (v t : ℝ), |t| ≤ δ → ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => P y.1 y.2) (v, t) :=
    fun v t ht => by
    have hLt : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => L y.2) (v, t) :=
      ((hτall (hwin ht)).1.1.1.1).comp ((v, t) : ℝ × ℝ) contDiffAt_snd
    exact (contDiff_fst.contDiffAt.comp _ hLt).prodMk
      ((contDiff_snd.contDiffAt.comp _ hLt).add
        ((contDiffAt_fst.mul (contDiffAt_const.mul contDiffAt_snd)).mul
          (χ.contDiff.contDiffAt.comp _ contDiffAt_snd)))
  have hHs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ H := fun z => by
    rcases lt_or_ge |z.2 - round z.2| δ with hz | hz
    · refine (he.contMDiff.contMDiffAt.comp z (ContDiffAt.contMDiffAt ?_)).congr_of_eventuallyEq
        (hnearH z hz)
      exact (hPs (z.1 * ε) (z.2 - round z.2) hz.le).comp z
        (f := fun y : ℝ × ℝ => (y.1 * ε, y.2 - (round z.2 : ℝ)))
        ((contDiffAt_fst.mul contDiffAt_const).prodMk (contDiffAt_snd.sub contDiffAt_const))
    · refine (b.contMDiff_toFun.comp contDiff_snd.contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.tendsto z).eventually
        (hfar z.2 (δ / 2) (by linarith))] with y hy
      exact hHout y.1 y.2 hy.le
  have hHper : ∀ u t, H (u, t + 1) = H (u, t) := fun u t => by
    simp only [hH, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub,
      b.periodic t]
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ u * ε ∧ dist (u * ε) 0 < ε₁ := fun u hu => by
    refine ⟨mul_nonneg hu.1 hεpos.le, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hu.1 hεpos.le)]
    nlinarith [hu.2]
  have hmix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, |s - round s| < δ → δ ≤ |t - round t| →
      e (P (u * ε) (s - round s)) ≠ b t := by
    intro u hu s t hs ht heq
    rcases le_or_gt (δ / 2) |s - round s| with h2 | h2
    · rw [hbP _ _ hs.le h2] at heq
      obtain ⟨k, hk⟩ := b.injective_mod _ _ heq
      have h3 := round_le t k
      rw [hk, add_sub_cancel_right] at h3
      rw [hk] at ht
      linarith
    · refine hε₁ap (hv u hu).2 (s - round s, Int.fract t) ⟨?_, ?_⟩ ?_
      · exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
      · have h3 := (ht.trans (round_le t ⌊t⌋))
        have h4 := (ht.trans (round_le t (⌊t⌋ + 1)))
        rw [abs_of_nonneg (by linarith [Int.floor_le t])] at h3
        rw [abs_of_nonpos (by push_cast; linarith [Int.lt_floor_add_one t])] at h4
        push_cast at h4
        exact ⟨h3, by unfold Int.fract; linarith⟩
      · rw [show b (Int.fract t) = b t from
          (congrArg b.toFun (show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor])).trans
            (b.periodic.sub_int_mul_eq ⌊t⌋)]
        exact heq
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ γ : SimpleClosedCurve (𝓡 2) S, ∀ t, γ t = H (u, t) := by
    intro u hu
    refine ⟨⟨fun t => H (u, t), hHs.comp (contDiff_const.prodMk contDiff_id).contMDiff,
      hHper u, fun s t hst => ?_, fun t => ?_⟩, fun t => rfl⟩
    · have hst' : H (u, s) = H (u, t) := hst
      simp only [hH] at hst'
      split_ifs at hst' with hs ht ht
      · obtain ⟨-, m, hm⟩ := he.injective_mod _ _ hst'
        have hm' : (L (t - round t)).1 = (L (s - round s)).1 + m := hm
        obtain rfl : m = 0 := int_eq_zero_of_abs_lt (by
          have p1 := abs_lt.1 (hτall (hwin hs.le)).1.2
          have p2 := abs_lt.1 (hτall (hwin ht.le)).1.2
          rw [abs_lt]
          constructor <;> linarith)
        refine ⟨round t - round s, ?_⟩
        have := hxinj ht.le hs.le (by simpa using hm')
        push_cast
        linarith
      · exact absurd hst' (hmix u hu s t hs (not_lt.1 ht))
      · exact absurd hst'.symm (hmix u hu t s ht (not_lt.1 hs))
      · exact b.injective_mod s t hst'
    · intro hzero
      rcases lt_or_ge |t - round t| δ with ht | ht
      · have hev : (fun t' => H (u, t')) =ᶠ[𝓝 t] e ∘ fun t' => P (u * ε) (t' - round t) :=
          ((continuous_const.prodMk continuous_id).tendsto t).eventually (hnearH (u, t) ht)
        have hdP : DifferentiableAt ℝ (fun t' => P (u * ε) (t' - round t)) t :=
          ((hPs (u * ε) (t - round t) ht.le).comp t
            (f := fun t' : ℝ => (u * ε, t' - (round t : ℝ)))
            (contDiffAt_const.prodMk (contDiffAt_id.sub contDiffAt_const))).differentiableAt
              (by simp)
        rw [hev.mfderiv_eq, mfderiv_comp t (he.contMDiff.mdifferentiableAt (by simp))
          hdP.mdifferentiableAt, mfderiv_eq_fderiv] at hzero
        have h2 : fderiv ℝ (fun t' => P (u * ε) (t' - round t)) t 1 = 0 :=
          (he.bijective_mfderiv _).1 (hzero.trans (map_zero _).symm)
        rw [fderiv_apply_one_eq_deriv] at h2
        refine (hτall (hwin ht.le)).1.1.2 ?_
        have h3 : HasDerivAt (fun t' : ℝ => (L (t' - round t)).1)
            (deriv L (t - round t)).1 t :=
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
            ((hτall (hwin ht.le)).1.1.1.1.differentiableAt (by simp)).hasDerivAt).comp_sub_const
              t (round t : ℝ)
        have h4 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          hdP.hasDerivAt).unique h3
        rw [← h4, h2]
        exact map_zero _
      · have hev : (fun t' => H (u, t')) =ᶠ[𝓝 t] b.toFun :=
          (hfar t (δ / 2) (by linarith)).mono fun t' ht' => hHout u t' ht'.le
        rw [hev.mfderiv_eq] at hzero
        exact b.immersion t hzero
  obtain ⟨f, hf, hfH⟩ := exists_isIsotopicToIdIn_of_family o.toOther hHs hfam hHper isOpen_univ
    (fun _ _ _ => mem_univ _)
  obtain ⟨c, hc⟩ := hfam 1 (right_mem_Icc.2 zero_le_one)
  have hH0 : ∀ t, H (0, t) = b t := fun t => by
    simp only [hH, hP, zero_mul, add_zero, Prod.mk.eta]
    split_ifs with ht
    · rw [(hτall (hwin ht.le)).1.1.1.2]
      simpa using b.periodic.sub_int_mul_eq (round t) (x := t)
    · rfl
  have hc' : ∀ s t, a s = c t → (∃ m : ℤ, s = m) ∧ ∃ m : ℤ, t = m := fun s t hst => by
    rw [hc] at hst
    simp only [hH, one_mul] at hst
    split_ifs at hst with ht
    · rw [← hcore] at hst
      obtain ⟨hy, m, hm⟩ := he.injective_mod _ _ hst
      have hy' : 0 = (L (t - round t)).2 + ε * (σ * (t - round t)) * χ (t - round t) := hy
      have htr : t - round t = 0 := by
        by_contra hne'
        have h2 := hsign _ ht.le hne'
        have h3 : 0 ≤ ε * χ (t - round t) := mul_nonneg hεpos.le χ.nonneg
        have h4 : 0 = (L (t - round t)).2 * (σ * (t - round t)) +
            ε * χ (t - round t) * (σ * (t - round t)) ^ 2 := by
          linear_combination (σ * (t - round t)) * hy'
        nlinarith [mul_nonneg h3 (sq_nonneg (σ * (t - round t)))]
      refine ⟨⟨-m, ?_⟩, round t, by linarith⟩
      have hm' : (P ε (t - round t)).1 = s + m := hm
      simp only [hP, htr, hL0] at hm'
      push_cast
      linarith
    · obtain ⟨-, n, rfl⟩ := h1 s t hst
      exact absurd (by simpa using hδ) ht
  have hc0 : ∀ᶠ t in 𝓝 (0 : ℝ), c t = e (P ε t) := by
    have h2 := hnearH (1, 0) (by simpa using hδ)
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).eventually h2]
      with t ht
    simpa [hc] using ht
  refine ⟨a, c, f, hf, rfl, ?_, ?_, ?_, hc'⟩
  · rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => by rw [comp_apply, hc, ← hH0, hfH])
  · have hχ0 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (by simp; positivity)
    have hl : HasDerivAt (fun t : ℝ => ε * (σ * t) * χ t) (ε * σ) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => ε * (σ * t)) (ε * σ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul σ).const_mul ε)
      refine (h2.mul ((χ.contDiff (n := 1)).differentiable one_ne_zero 0).hasDerivAt).congr_deriv ?_
      simp [hχ0]
    refine isTransverse_of_lift he hcore (L := P ε)
      (v := ((deriv L 0).1, (deriv L 0).2 + ε * σ))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hLd).prodMk
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hLd).add hl)) (by simp [hP, hL0]) hc0 ?_ hc'
    simp [hη, hεpos.ne', hσ0]
  · rw [hc0.self_of_nhds]
    simp [hP, hL0, hcore]

end Surface
