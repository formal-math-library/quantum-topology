/-
The arcs of aligned tunnels are smooth.
-/
import Canon.Lemmas.Checks.Proofs.SmoothTunnels
import Canon.Lemmas.Checks.Tunnels.Aligned

/-!
# The arcs of aligned tunnels

The arc of a tunnel which is aligned with a tube runs along a radius of the tube, along the axis of
the tunnel and along another radius back to the knot.  It is smooth, as the coordinates of the tube
and of the tunnel agree near the ends of the tunnel.

## Main results

* `Checks.Tunnels.IsAligned.exists_isSmoothSystem`: the arcs are a smooth system.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling

/-- The radius `exp (1 - s)`, continued so that it decreases through zero. -/
theorem exists_radius {η : ℝ} (hη : 0 < η) : ∃ (r : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ r ∧
    (∀ s, deriv r s < 0) ∧ (∀ s ≤ 1 + η, r s = Real.exp (1 - s)) ∧ 1 < c ∧ r c = 0 := by
  set r : ℝ → ℝ := fun s => Real.exp (1 - s) - Real.smoothTransition (s - (1 + η))
  have hχ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hr : ContDiff ℝ ∞ r := (contDiff_const.sub contDiff_id).exp.sub
    (hχ.comp (contDiff_id.sub contDiff_const))
  have h0 : ∀ s ≤ 1 + η, r s = Real.exp (1 - s) := fun s hs => by
    simp only [r, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs), sub_zero]
  have h1 : 0 < r (1 + η) := by rw [h0 _ le_rfl]; exact Real.exp_pos _
  have h2 : r (2 + η) < 0 := by
    simp only [r, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + η - (1 + η)),
      sub_neg, Real.exp_lt_one_iff]
    linarith
  obtain ⟨c, hc, hrc⟩ := intermediate_value_Icc' (by linarith : 1 + η ≤ 2 + η)
    hr.continuous.continuousOn ⟨h2.le, h1.le⟩
  refine ⟨r, c, hr, fun s => ?_, h0, by linarith [hc.1], hrc⟩
  have hd : HasDerivAt r
      (Real.exp (1 - s) * -1 - deriv Real.smoothTransition (s - (1 + η)) * 1) s :=
    ((hasDerivAt_id s).const_sub 1).exp.sub
      ((hχ.differentiable (by simp) _).hasDerivAt.comp s ((hasDerivAt_id s).sub_const (1 + η)))
  have hm : 0 ≤ deriv Real.smoothTransition (s - (1 + η)) := by
    rw [← derivWithin_univ]
    exact (Real.smoothTransition.monotone.monotoneOn univ).derivWithin_nonneg
  rw [hd.deriv]
  linarith [Real.exp_pos (1 - s)]

/-- The sign of the third coordinate at an end of a tunnel. -/
def endSign (b : Bool) : ℝ := if b then 1 else -1

/-- The end on the side of a point. -/
theorem endSign_decide_mul (s : ℝ) : endSign (decide (0 < s)) * s = |s| := by
  rcases lt_or_ge 0 s with hs | hs
  · simp [endSign, hs, abs_of_pos hs]
  · simp [endSign, hs.not_gt, abs_of_nonpos hs]

/-- The sign of an end has absolute value one. -/
theorem abs_endSign_mul (b : Bool) (s : ℝ) : |endSign b * s| = |s| := by
  cases b <;> simp [endSign]

/-- The sign of an end is its own inverse. -/
theorem endSign_mul_self_mul (b : Bool) (s : ℝ) : endSign b * (endSign b * s) = s := by
  cases b <;> simp [endSign]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve which is near one time the image of another curve. -/
theorem mfderiv_apply_one_of_eventuallyEq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → M} {κ : ℝ → P} {v : P} {s : ℝ} {γ : ℝ → M}
    (hf : MDifferentiableAt 𝓘(ℝ, P) (𝓡 3) f (κ s)) (hκ : HasDerivAt κ v s)
    (hγ : γ =ᶠ[𝓝 s] fun u => f (κ u)) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (mfderiv 𝓘(ℝ, P) (𝓡 3) f (κ s) v : EuclideanSpace ℝ (Fin 3)) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ s _ :=
    (HasMFDerivAt.comp s hf.hasMFDerivAt hκ.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hγ
  rw [h.mfderiv]
  exact congrArg (mfderiv 𝓘(ℝ, P) (𝓡 3) f (κ s)) (one_smul ℝ v)

variable {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → EuclideanSpace ℝ (Fin 3) → M} {a : Fin t × Bool → EuclideanSpace ℝ (Fin 3)}

/-- Aligned tunnels have curves which run along the axis and then along the radii at its ends, at
the distance `r |s|` from the knot at the time `s`. -/
theorem IsAligned.exists_curve (h : IsAligned T φ a) :
    ∃ (r : ℝ → ℝ) (c η : ℝ) (γ : Fin t → ℝ → M), 0 < η ∧ ContDiff ℝ ∞ r ∧ (∀ s, deriv r s < 0) ∧
      r 1 = 1 ∧ 1 < c ∧ r c = 0 ∧
      (∀ i s, |s| < 1 + η → γ i s = φ i (s • EuclideanSpace.single 2 1)) ∧
      ∀ i b s, 1 - η < endSign b * s → γ i s = T 0 (a (i, b) 0,
        r (endSign b * s) * Complex.exp (a (i, b) 1 * Complex.I)) := by
  obtain ⟨-, ha, hev⟩ := h
  set x : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => s • EuclideanSpace.single 2 1
  set e : Fin t × Bool → ℂ := fun k => Complex.exp (a k 1 * Complex.I)
  -- the coordinates agree near the ends
  obtain ⟨η, hη, hη1, hc⟩ : ∃ η > 0, η < 1 ∧ ∀ k s, |endSign k.2 * s - 1| ≤ η →
      T 0 (a k 0, Real.exp (1 - endSign k.2 * s) * e k) = φ k.1 (x s) := by
    have hx : Tendsto x (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (by simp)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (hx.eventually (eventually_all.2 hev))
    refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt one_half_lt_one,
      fun k s hs => ?_⟩
    have h1 := h (y := endSign k.2 * s - 1) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (hs.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)) k
    have e1 : collarPoint (a k + x (endSign k.2 * s - 1)) =
        (a k 0, Real.exp (1 - endSign k.2 * s) * e k) := by
      simp [collarPoint, x, ha, e, Complex.exp_add]
    have e2 : endMap k.2 (x (endSign k.2 * s - 1)) = x s := by
      ext i
      cases k.2 <;> fin_cases i <;> simp [endMap, x, endSign]
    rwa [e1, e2] at h1
  obtain ⟨r, c, hr, hr', hre, hc1, hrc⟩ := exists_radius hη
  set γ : Fin t → ℝ → M := fun i s => if |s| ≤ 1 then φ i (x s) else
    T 0 (a (i, decide (0 < s)) 0, r |s| * e (i, decide (0 < s)))
  have hin : ∀ i s, |s| < 1 + η → γ i s = φ i (x s) := fun i s hs => by
    by_cases h1 : |s| ≤ 1
    · exact if_pos h1
    · have h2 := hc (i, decide (0 < s)) s (by
        rw [endSign_decide_mul, abs_of_pos (by linarith)]
        linarith)
      rw [endSign_decide_mul, ← hre _ hs.le] at h2
      exact (if_neg h1).trans h2
  refine ⟨r, c, η, γ, hη, hr, hr', by rw [hre 1 (by linarith), sub_self, Real.exp_zero], hc1, hrc,
    hin, fun i b s hs => ?_⟩
  have h1 : |s| = endSign b * s := by rw [← abs_endSign_mul b, abs_of_nonneg (by linarith)]
  rcases lt_or_ge (endSign b * s) (1 + η) with h2 | h2
  · rw [hin i s (h1.trans_lt h2), hre _ h2.le,
      hc (i, b) s (abs_le.2 ⟨by linarith, by linarith⟩)]
  · have hb : decide (0 < s) = b := by
      cases b
      · simp only [endSign, Bool.false_eq_true, if_false] at h2
        exact decide_eq_false (by linarith)
      · simp only [endSign, if_true] at h2
        exact decide_eq_true (by linarith)
    refine (if_neg (by linarith)).trans ?_
    rw [hb, h1]

/-- **The arcs of aligned tunnels are smooth.**  If the ends of the tunnels lie over distinct points
of the knot, then their arcs are the arcs of a smooth system. -/
theorem IsAligned.exists_isSmoothSystem (h : IsAligned T φ a)
    (hK : Injective fun k => K 0 (a k 0)) :
    ∃ τ : Fin t → ℝ → M, IsSmoothSystem K τ ∧ ∀ i, τ i '' Icc 0 1 = alignedArc T φ a i := by
  obtain ⟨r, c, η, γ, hη, hr, hr', hr1, hc1, hrc, hin, hout⟩ := h.exists_curve
  obtain ⟨⟨hφ, hφd, hφT⟩, -, -⟩ := h
  set x : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => s • EuclideanSpace.single 2 1
  set e : Fin t × Bool → ℂ := fun k => Complex.exp (a k 1 * Complex.I)
  have hanti : StrictAnti r := strictAnti_of_deriv_neg hr'
  have hout' : ∀ i s, 1 ≤ |s| →
      γ i s = T 0 (a (i, decide (0 < s)) 0, r |s| * e (i, decide (0 < s))) := fun i s hs => by
    have h := hout i (decide (0 < s)) s (by rw [endSign_decide_mul]; linarith)
    rwa [endSign_decide_mul] at h
  have hr0 : ∀ s, |s| ≤ c → 0 ≤ r |s| := fun s hs => hrc.symm.trans_le (hanti.antitone hs)
  have hnorm : ∀ s k, |s| ≤ c → ‖(r |s| : ℂ) * e k‖ = r |s| := fun s k hs => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr0 s hs)]
  -- the curve is simple and meets the knot in its ends
  have hS : ∀ i s, |s| ≤ c → (γ i s ∈ T.closedTube ↔ 1 ≤ |s|) := fun i s hs => by
    rcases lt_or_ge |s| 1 with h1 | h1
    · rw [hin i s (by linarith)]
      exact (Set.ext_iff.1 (hφT i) (x s)).trans (by simp [x])
    · rw [hout' i s h1, apply_mem_closedTube_iff, hnorm s _ hs]
      exact iff_of_true ((hanti.antitone h1).trans_eq hr1) h1
  have hinj : ∀ i j s s', |s| ≤ c → |s'| ≤ c → γ i s = γ j s' → i = j ∧ s = s' := by
    intro i j s s' hs hs' h
    have hss : 1 ≤ |s| ↔ 1 ≤ |s'| := by rw [← hS i s hs, ← hS j s' hs', h]
    rcases lt_or_ge |s| 1 with h1 | h1
    · rw [hin i s (by linarith), hin j s' (by linarith [not_le.1 (hss.not.1 h1.not_ge)])] at h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hφd hij) (mem_range_self (x s)) (h ▸ mem_range_self _)
      exact ⟨rfl, by simpa [x] using congrArg (· 2) ((hφ i).2 h)⟩
    · rw [hout' i s h1, hout' j s' (hss.1 h1)] at h
      obtain ⟨-, hw, m, hm⟩ := T.injective h
      have h2 : |s| = |s'| := hanti.injective (by
        rw [← hnorm s (i, decide (0 < s)) hs, hw, hnorm s' _ hs'])
      have h3 := hK (a₁ := (i, decide (0 < s))) (a₂ := (j, decide (0 < s'))) (by
        show K 0 _ = K 0 _
        rw [← T.core, ← T.core, sub_eq_iff_eq_add'.1 hm, T.apply_add_int_mul])
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
      rw [← endSign_decide_mul, ← endSign_decide_mul,
        show decide (0 < s) = decide (0 < s') from h5] at h2
      exact ⟨h4, by rw [← endSign_mul_self_mul (decide (0 < s')) s, h2, endSign_mul_self_mul]⟩
  have hγK : ∀ i s, |s| ≤ c → (γ i s ∈ range (K 0) ↔ |s| = c) := by
    refine fun i s hs => ⟨fun ⟨α, hα⟩ => ?_, fun h => ?_⟩
    · rw [← T.core] at hα
      have h1 : 1 ≤ |s| := (hS i s hs).1 (hα ▸ (apply_mem_closedTube_iff T _).2 (by simp))
      rw [hout' i s h1] at hα
      refine hanti.injective ?_
      rw [hrc, ← hnorm s _ hs, ← (T.injective hα).2.1, norm_zero]
    · rw [hout' i s (by linarith), h, hrc, Complex.ofReal_zero, zero_mul, T.core]
      exact mem_range_self _
  -- the curve is smooth
  have hev₁ : ∀ i s, |s| < 1 + η → γ i =ᶠ[𝓝 s] fun u => φ i (x u) := fun i s hs => by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hs] with u hu
    exact hin i u hu
  have hev₂ : ∀ i b s, 1 - η < endSign b * s →
      γ i =ᶠ[𝓝 s] fun u => T 0 (a (i, b) 0, r (endSign b * u) * e (i, b)) := fun i b s hs => by
    filter_upwards [(isOpen_lt continuous_const (continuous_const_mul (endSign b))).mem_nhds hs]
      with u hu
    exact hout i b u hu
  have hκ : ∀ k (α s : ℝ), HasDerivAt (fun u : ℝ => (α, (r (endSign k.2 * u) : ℂ) * e k))
      (0, ((deriv r (endSign k.2 * s) * endSign k.2 : ℝ) : ℂ) * e k) s := fun k α s => by
    have h := (hr.differentiable (by simp) (endSign k.2 * s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_mul (endSign k.2))
    rw [mul_one] at h
    exact (hasDerivAt_const s α).prodMk (h.ofReal_comp.mul_const (e k))
  have hw : ∀ k s, ((deriv r (endSign k.2 * s) * endSign k.2 : ℝ) : ℂ) * e k ≠ 0 := fun k s =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (hr' _).ne (by
      cases k.2 <;> simp [endSign]))) (Complex.exp_ne_zero _)
  have hγs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ i) := fun i s => by
    rcases lt_or_ge |s| (1 + η) with h1 | h1
    · exact (((hφ i).1.contMDiff.comp (contDiff_id.smul contDiff_const).contMDiff) s
        ).congr_of_eventuallyEq (hev₁ i s h1)
    · exact (((T.contMDiff_self 0).comp (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp
        (hr.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)).contMDiff) s
        ).congr_of_eventuallyEq (hev₂ i _ s (by rw [endSign_decide_mul]; linarith))
  have hγv : ∀ i s, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ i) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro i s h
    rcases lt_or_ge |s| (1 + η) with h1 | h1
    · rw [mfderiv_apply_one_of_eventuallyEq ((hφ i).1.contMDiff.mdifferentiable (by simp) _)
        ((hasDerivAt_id s).smul_const _) (hev₁ i s h1)] at h
      have h2 : (1 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 :=
        (((hφ i).1 (x s)).mfderivToContinuousLinearEquiv (by simp)).injective
          (h.trans (map_zero _).symm)
      simp at h2
    · rw [mfderiv_apply_one_of_eventuallyEq ((T.contMDiff_self 0).mdifferentiable (by simp) _)
        (hκ (i, decide (0 < s)) _ s) (hev₂ i _ s (by rw [endSign_decide_mul]; linarith))] at h
      exact hw _ s (congrArg Prod.snd (show ((0 : ℝ), _) = ((0 : ℝ), (0 : ℂ)) from
        T.mfderiv_self_injective 0 _ (h.trans (map_zero _).symm)))
  -- the parametrisation by the unit interval
  set l : ℝ → ℝ := fun u => c * (2 * u - 1)
  have hl : ∀ u, HasDerivAt l (c * 2) u := fun u => by
    simpa using (((hasDerivAt_id u).const_mul 2).sub_const 1).const_mul c
  have hli : Injective l := fun u v h => by
    linarith [mul_left_cancel₀ (by linarith : c ≠ 0) h]
  have hl0 : l 0 = -c := by simp [l]
  have hl1 : l 1 = c := by simp only [l]; ring
  have hlc : ∀ u ∈ Icc (0 : ℝ) 1, |l u| ≤ c := fun u hu =>
    abs_le.2 ⟨by simp only [l]; nlinarith [hu.1], by simp only [l]; nlinarith [hu.2]⟩
  have hls : ∀ s, |s| ≤ c → ∃ u ∈ Icc (0 : ℝ) 1, l u = s := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    refine ⟨(s + c) / (2 * c), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    simp only [l]
    field_simp
    ring
  have hτs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun u => γ i (l u) := fun i =>
    (hγs i).comp
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff
  have hτv : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) (fun u => γ i (l u)) (Icc 0 1) s (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = (c * 2) •
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ i) (l s) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    intro i s hs
    rw [mfderivWithin_eq_mfderiv (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
      ((hτs i).mdifferentiableAt (by simp)), mfderiv_apply_one_of_eventuallyEq
        ((hγs i).mdifferentiableAt (by simp)) (hl s) .rfl]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ i) (l s)) (mul_one (c * 2)).symm).trans
      (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ i) (l s)) (c * 2) (1 : ℝ))
  refine ⟨fun i u => γ i (l u), ⟨⟨fun i => (hτs i).contMDiffOn, fun i s hs h => ?_,
    fun i u hu v hv h => hli (hinj i i _ _ (hlc u hu) (hlc v hv) h).2, fun i => ?_,
    fun i j hij => ?_⟩, fun i s hs α c' hα h => ?_⟩, fun i => ?_⟩
  · refine smul_ne_zero (by linarith : c * 2 ≠ 0) (hγv i (l s)) ((hτv i s hs).symm.trans ?_)
    rw [h]
    rfl
  · ext u
    refine ⟨fun ⟨hu, h⟩ => ?_, fun hu => ?_⟩
    · rcases (abs_eq (by linarith)).1 ((hγK i _ (hlc u hu)).1 h) with h | h
      · exact .inr (hli (h.trans hl1.symm))
      · exact .inl (hli (h.trans hl0.symm))
    · have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
      refine ⟨hu', (hγK i _ (hlc u hu')).2 ((abs_eq (by linarith)).2 ?_)⟩
      rcases hu with rfl | rfl
      exacts [.inr hl0, .inl hl1]
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
    exact hij (hinj j i _ _ (hlc v hv) (hlc u hu) h).1.symm
  · obtain ⟨b, hb⟩ : ∃ b, endSign b * l s = c := by
      rcases hs with rfl | rfl
      · exact ⟨false, by simp [endSign, hl0]⟩
      · exact ⟨true, by simp [endSign, hl1]⟩
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    have hα' : T 0 (α, 0) = T 0 (a (i, b) 0, r (endSign b * l s) * e (i, b)) := by
      rw [T.core, hα, hout i b _ (by linarith)]
    obtain ⟨-, h0, m, hm⟩ := T.injective hα'
    rw [hτv i s hs', mfderiv_apply_one_of_eventuallyEq
      ((T.contMDiff_self 0).mdifferentiable (by simp) _) (hκ (i, b) α (l s))
        ((hev₂ i b (l s) (by linarith)).trans (.of_forall fun u => by
          dsimp only
          rw [sub_eq_iff_eq_add'.1 hm, T.apply_add_int_mul])), ← h0,
      mfderiv_apply_one_of_eventuallyEq (γ := K 0) (f := T 0) (κ := fun u => (u, 0))
        ((T.contMDiff_self 0).mdifferentiable (by simp) _)
        ((hasDerivAt_id α).prodMk (hasDerivAt_const α (0 : ℂ)))
        (.of_forall fun u => (T.core 0 u).symm)] at h
    have h1 : (c * 2) • ((0 : ℝ), _) = c' • ((1 : ℝ), (0 : ℂ)) :=
      T.mfderiv_self_injective 0 (α, 0) ((map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (α, 0))
        (c * 2) _).trans (h.trans (map_smul _ c' _).symm))
    exact smul_ne_zero (by linarith : c * 2 ≠ 0) (hw (i, b) (l s))
      ((congrArg Prod.snd h1).trans (smul_zero c'))
  · ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases le_total |l u| 1 with h | h
      · exact .inl ⟨x (l u), by simpa [x] using h, (hin i _ (by linarith)).symm⟩
      · exact .inr (mem_iUnion.2 ⟨decide (0 < l u), r |l u|, ⟨hr0 _ (hlc u hu),
          (hanti.antitone h).trans_eq hr1⟩, (hout' i _ h).symm⟩)
    · rintro (⟨q, ⟨h0, h1, h2⟩, rfl⟩ | h)
      · obtain ⟨u, hu, h⟩ := hls (q 2) (h2.trans hc1.le)
        refine ⟨u, hu, ?_⟩
        dsimp only
        rw [h, hin i _ (by linarith)]
        congr 1
        ext j
        fin_cases j <;> simp [h0, h1]
      · obtain ⟨b, ρ, hρ, rfl⟩ := mem_iUnion.1 h
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hc1.le hr.continuous.continuousOn
          (show ρ ∈ Icc (r c) (r 1) by rwa [hrc, hr1])
        obtain ⟨u, hu, h⟩ := hls (endSign b * s) (by
          rw [abs_endSign_mul, abs_of_nonneg (by linarith [hs.1])]
          exact hs.2)
        refine ⟨u, hu, ?_⟩
        dsimp only
        rw [h, hout i b _ (by rw [endSign_mul_self_mul]; linarith [hs.1]), endSign_mul_self_mul]

end Checks.Tunnels

end
