import Canon.Lemmas.CobordismLow.TimeTransport
import Canon.Lemmas.CobordismLow.WhiskerRightExists

/-!
# Whiskering on the right respects equivalence

Two whiskerings of equivalent 2-bordisms on the right by the same 1-bordism are equivalent: the
profile and the switch of the framing can be moved to common ones by a slide in time, and an
equivalence supported before the common profile extends by the identity.

## Main results

* `CobordismLow.FramedTwoBordism.IsWhiskerRight.exists_bounded_switch`.
* `CobordismLow.FramedTwoBordism.isEquivalent_of_profile_le`.
* `CobordismLow.FramedTwoBordism.IsWhiskerRight.isEquivalent`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedTwoBordism

open FramedSurface

variable {X Y Z : FramedPoints} {M M' : FramedBordism X Y} {N : FramedBordism Y Z}
  {S S' : FramedTwoBordism M M'} {U U' : FramedTwoBordism (M.comp N) (M'.comp N)}

/-- The switch of a whiskering on the right can be taken to vanish at all large times. -/
theorem IsWhiskerRight.exists_bounded_switch (h : IsWhiskerRight S N U) :
    ∃ c μ : ℝ → ℝ, ∃ η > 0, IsProfile M.length M'.length c ∧ ContDiff ℝ ∞ μ ∧
      (∀ r < η, μ r = 0) ∧ (∃ R, ∀ r, R < r → μ r = 0) ∧
      AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet ∧
      AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface ∧
      ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
        (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
          U.toSurface.frame q = N.toSurface.shearFrame c μ q := by
  obtain ⟨c, μ, η, hη, hc, hμ, hμ0, hS, hl, hr⟩ := h
  obtain ⟨R, hR⟩ := U.exists_right
  obtain ⟨δ, hδ, -, hZ⟩ := N.exists_collar
  set R₁ := max (max R N.length) 0
  obtain ⟨f, hf, hf1, hfl, hfr, -⟩ :=
    exists_bump (show -1 - η < -η by linarith) (show R₁ + 1 < R₁ + 2 by linarith) (a := -η)
  refine ⟨c, fun r ↦ μ r * f r, η, hη, hc, hμ.mul hf, fun r hr ↦ by simp [hμ0 r hr],
    ⟨R₁ + 2, fun r hr ↦ by simp [hfr r hr.le]⟩, hS, hl, fun q hq ↦ ⟨(hr q hq).1, ?_⟩⟩
  rw [(hr q hq).2]
  rcases le_or_gt (q.2.1 - c q.1) R₁ with h | h
  · have hq' : c q.1 - η < q.2.1 := hq
    funext i
    simp [shearFrame, hf1 _ ⟨show -η ≤ q.2.1 - c q.1 by linarith,
      show q.2.1 - c q.1 ≤ R₁ + 1 by linarith⟩]
  · have e₁ := hR q (show R < q.2.1 by
      linarith [hc.nonneg q.1, le_max_left R N.length, le_max_left (max R N.length) 0])
    have e₂ := hZ (unshear c q) (show N.length - δ < q.2.1 - c q.1 by
      linarith [le_max_right R N.length, le_max_left (max R N.length) 0])
    have e : N.toSurface.shearFrame c μ q = N.toSurface.frame (unshear c q) := by
      rw [← (hr q hq).2, e₁.2, e₂.2]
      rfl
    funext i
    have e' := congrArg (fun v : SurfaceSpace ↦ v.2.1) (congrFun e i)
    simp only [shearFrame, Prod.snd_add, Prod.fst_add, add_eq_left] at e'
    have e'' : μ (q.2.1 - c q.1) * f (q.2.1 - c q.1) *
        (N.toSurface.frame (unshear c q) i).1 * deriv c q.1 = 0 := by
      linear_combination f (q.2.1 - c q.1) * e'
    simp [shearFrame, e', e'']

/-- Whiskerings along profiles `c ≤ k` with switches vanishing at large times are equivalent, by a
slide in time. -/
theorem isEquivalent_of_profile_le {c k μ ν : ℝ → ℝ} {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η')
    (hc : IsProfile M.length M'.length c) (hk : IsProfile M.length M'.length k)
    (hle : ∀ s, c s ≤ k s) (hμ0 : ∀ r < η, μ r = 0)
    (hμR : ∃ R, ∀ r, R < r → μ r = 0) (hν0 : ∀ r < η', ν r = 0)
    (hνR : ∃ R, ∀ r, R < r → ν r = 0)
    (hS : AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet)
    (hl : AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface)
    (hr : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
        U.toSurface.frame q = N.toSurface.shearFrame c μ q)
    (hl' : AgreeOn (leftOfCurve fun s ↦ k s + η') U'.toSurface S.toSurface)
    (hr' : ∀ q ∈ rightOfCurve (fun s ↦ k s - η'),
      (q ∈ U'.toSurface.carrier ↔ unshear k q ∈ N.toSurface.carrier) ∧
        U'.toSurface.frame q = N.toSurface.shearFrame k ν q) :
    U.IsEquivalent U' := by
  obtain ⟨Kc, hcl, hcr⟩ := hc.exists_eq
  obtain ⟨Kk, hkl, hkr⟩ := hk.exists_eq
  obtain ⟨hcl', hcr', -⟩ := exists_abs_deriv_le_of_eq_const hc.contDiff hcl hcr
  obtain ⟨hkl', hkr', -⟩ := exists_abs_deriv_le_of_eq_const hk.contDiff hkl hkr
  obtain ⟨D, hD⟩ := hk.exists_le
  obtain ⟨Rμ, hRμ⟩ := hμR
  obtain ⟨Rν, hRν⟩ := hνR
  obtain ⟨δN, hδN, -, hZ⟩ := N.exists_collar
  set ζ := min η η'
  have hζ : 0 < ζ := lt_min hη hη'
  have hζle : ζ ≤ η ∧ ζ ≤ η' := ⟨min_le_left _ _, min_le_right _ _⟩
  set RN := max (max Rμ Rν) (max N.length 0)
  have hRN : Rμ ≤ RN ∧ Rν ≤ RN ∧ N.length ≤ RN ∧ 0 ≤ RN :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  set R := D + RN + 1
  obtain ⟨θ, R', hθ, hθ', hfst, hfix, hlow, hmove, hhigh, hslope, hbd⟩ :=
    exists_timeSlide (δ := fun s ↦ k s - c s) (a := fun s ↦ c s - ζ / 2) (D := D) (w := ζ / 4)
      (R := R) (hk.contDiff.sub hc.contDiff) (hc.contDiff.sub contDiff_const)
      (fun s ↦ sub_nonneg.2 (hle s)) (fun s ↦ by linarith [hc.nonneg s, hD s]) (by positivity)
      (fun s ↦ by linarith [hle s, hD s])
  have hch := IsTimeChange.of_homeomorph θ hθ hθ' hfst hslope
  set γ : ℝ × ℝ → ℝ := fun x ↦
    ν (x.2 - c x.1) * deriv k x.1 - μ (x.2 - c x.1) * deriv c x.1
  have hγ0 : ∀ x : ℝ × ℝ, x.2 - c x.1 < ζ → γ x = 0 := fun x hx ↦ by
    simp [γ, hμ0 _ (hx.trans_le hζle.1), hν0 _ (hx.trans_le hζle.2)]
  have hγR : ∀ x : ℝ × ℝ, RN < x.2 - c x.1 → γ x = 0 := fun x hx ↦ by
    simp [γ, hRμ _ (hRN.1.trans_lt hx), hRν _ (hRN.2.1.trans_lt hx)]
  have hI : IsTimeImage (fun x ↦ (θ x).2) γ (fun _ ↦ 1) U.toSurface U'.toSurface := by
    intro p
    have hb : p.2.1 ≤ (θ (heightTime p)).2 ∧
        (θ (heightTime p)).2 ≤ p.2.1 + (k p.1 - c p.1) := hbd (heightTime p)
    rcases le_or_gt p.2.1 (c p.1 - ζ / 2) with h₁ | h₁
    · -- fixed points before the ramp
      have hfp : (θ (heightTime p)).2 = p.2.1 := by rw [hlow (heightTime p) h₁]; rfl
      have e := hl p (show p.2.1 < c p.1 + η by linarith)
      have e' := hl' p (show p.2.1 < k p.1 + η' by linarith [hle p.1])
      rw [timeMap_eq_self (q := p) hfp, hγ0 _ (show p.2.1 - c p.1 < ζ by linarith), e.1, e.2, e'.1,
        e'.2]
      exact ⟨Iff.rfl, fun i ↦ (timeLinear_zero_one _).symm⟩
    rcases lt_or_ge p.2.1 (c p.1 - ζ / 2 + ζ / 4) with h₂ | h₂
    · -- the ramp lies in the sheet
      have e := hl p (show p.2.1 < c p.1 + η by linarith)
      have e₂ := hS p (show c p.1 - η < p.2.1 by linarith)
      have e' := hl' (timeMap (fun x ↦ (θ x).2) p)
        (show (θ (heightTime p)).2 < k p.1 + η' by linarith)
      have e₂' := hS (timeMap (fun x ↦ (θ x).2) p)
        (show c p.1 - η < (θ (heightTime p)).2 by linarith)
      rw [hγ0 _ (show p.2.1 - c p.1 < ζ by linarith), e.1, e.2, e'.1, e'.2, e₂.1, e₂.2, e₂'.1,
        e₂'.2]
      exact ⟨Iff.rfl, fun i ↦ (timeLinear_zero_one _).symm⟩
    rcases le_or_gt p.2.1 R with h₃ | h₃
    · -- points moved by the difference of the profiles
      have hθp : (θ (heightTime p)).2 = p.2.1 + (k p.1 - c p.1) := by
        rw [hmove (heightTime p) h₂ h₃]; rfl
      have e := hr p (show c p.1 - η < p.2.1 by linarith)
      have e' := hr' (timeMap (fun x ↦ (θ x).2) p)
        (show k p.1 - η' < (θ (heightTime p)).2 by linarith)
      have hu : unshear k (timeMap (fun x ↦ (θ x).2) p) = unshear c p := by
        simp only [unshear, timeMap, hθp, Prod.mk.injEq, true_and, and_true]
        ring
      refine ⟨by rw [e.1, e'.1, hu], fun i ↦ ?_⟩
      have ht : (timeMap (fun x ↦ (θ x).2) p).2.1 - k (timeMap (fun x ↦ (θ x).2) p).1 =
          p.2.1 - c p.1 := by
        simp only [timeMap, hθp]
        ring
      rw [e.2, e'.2, shearFrame_eq_timeLinear, shearFrame_eq_timeLinear, timeLinear_timeLinear,
        hu, ht]
      congr 2 <;> simp [γ, heightTime, timeMap]
    · -- far out both are the sheet of the target
      have hr₁ : RN < p.2.1 - c p.1 := by simp only [R] at h₃; linarith [hle p.1, hD p.1]
      have hr₂ : RN < (θ (heightTime p)).2 - k p.1 := by
        simp only [R] at h₃
        linarith [hb.1, hD p.1]
      have e := hr p (show c p.1 - η < p.2.1 by linarith)
      have e' := hr' (timeMap (fun x ↦ (θ x).2) p)
        (show k p.1 - η' < (θ (heightTime p)).2 by linarith)
      have z := hZ (unshear c p) (show N.length - δN < p.2.1 - c p.1 by linarith)
      have z' := hZ (unshear k (timeMap (fun x ↦ (θ x).2) p))
        (show N.length - δN < (θ (heightTime p)).2 - k p.1 by linarith)
      rw [hγR _ hr₁, e.1, e.2, e'.1, e'.2,
        shearFrame_eq_frame _ (Or.inl (hRμ _ (hRN.1.trans_lt hr₁))),
        shearFrame_eq_frame _ (Or.inl (hRν ((timeMap (fun x ↦ (θ x).2) p).2.1 - k p.1)
          (hRN.2.1.trans_lt hr₂))), z.1, z.2, z'.1, z'.2]
      exact ⟨Iff.rfl, fun i ↦ (timeLinear_zero_one _).symm⟩
  set B := max |Kc| |Kk|
  refine hI.isEquivalent hch (fun _ ↦ one_pos)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-B) B ×ˢ Icc (-ζ) (max R R'))) ?_
  rintro ⟨s, t⟩ hx
  simp only [mem_prod, mem_Icc, not_and_or, not_le] at hx
  have hB : Kc ≤ B ∧ Kk ≤ B :=
    ⟨(le_abs_self _).trans (le_max_left _ _), (le_abs_self _).trans (le_max_right _ _)⟩
  rcases hx with (h | h) | h | h
  · have hγs : γ (s, t) = 0 := by simp [γ, hcl' s (by linarith), hkl' s (by linarith)]
    refine ⟨?_, hγs, rfl⟩
    change (θ (s, t)).2 = t
    rw [hfix (s, t) (by simp [hcl s (by linarith), hkl s (by linarith)])]
  · have hγs : γ (s, t) = 0 := by simp [γ, hcr' s (by linarith), hkr' s (by linarith)]
    refine ⟨?_, hγs, rfl⟩
    change (θ (s, t)).2 = t
    rw [hfix (s, t) (by simp [hcr s (by linarith), hkr s (by linarith)])]
  · refine ⟨?_, hγ0 _ (by simp only; linarith [hc.nonneg s]), rfl⟩
    change (θ (s, t)).2 = t
    rw [hlow (s, t) (show t ≤ c s - ζ / 2 by linarith [hc.nonneg s])]
  · refine ⟨?_, hγR _ (by simp only; linarith [le_max_left R R', hle s, hD s]), rfl⟩
    change (θ (s, t)).2 = t
    rw [hhigh (s, t) (show R' ≤ t by linarith [le_max_right R R'])]

/-- Whiskerings on the right of equivalent 2-bordisms are equivalent. -/
theorem IsWhiskerRight.isEquivalent (h : IsWhiskerRight S N U) (h' : IsWhiskerRight S' N U')
    (hS : S.IsEquivalent S') : U.IsEquivalent U' := by
  obtain ⟨c, μ, η, hη, hc, hμ, hμ0, hμR, hcS, hl, hr⟩ := h.exists_bounded_switch
  obtain ⟨c', μ', η', hη', hc', hμ', hμ'0, hμ'R, hcS', hl', hr'⟩ := h'.exists_bounded_switch
  obtain ⟨K, hK, f, g, hfg⟩ := hS
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨η₁, B₁, D₁, hη₁, hB₁, hL₁, hL₁', hp₁⟩ := S.exists_adapted_bound
  obtain ⟨η₂, B₂, D₂, hη₂, -, -, -, hp₂⟩ := S'.exists_adapted_bound
  obtain ⟨Kc, hcl, hcr⟩ := hc.exists_eq
  obtain ⟨Kc', hcl', hcr'⟩ := hc'.exists_eq
  obtain ⟨Dc, hDc⟩ := hc.exists_le
  obtain ⟨Dc', hDc'⟩ := hc'.exists_le
  obtain ⟨ν, ην, hην, hν, hν0, hνR, htan⟩ := N.exists_switch
  obtain ⟨δN, hδN, hN, -⟩ := N.exists_collar
  obtain ⟨B, hB⟩ : ∃ B, B₁ ≤ B ∧ B₂ ≤ B ∧ Kc ≤ B ∧ Kc' ≤ B ∧ RK ≤ B :=
    ⟨max (max B₁ B₂) (max (max Kc Kc') RK), by simp⟩
  obtain ⟨D, hD⟩ : ∃ D, D₁ ≤ D ∧ D₂ ≤ D ∧ Dc ≤ D ∧ Dc' ≤ D ∧ RK + 1 ≤ D :=
    ⟨max (max D₁ D₂) (max (max Dc Dc') (RK + 1)), by simp⟩
  obtain ⟨k, hk, hkm, hkl, hkr⟩ := exists_plateau_profile M.length_nonneg M'.length_nonneg
    (hB₁.trans hB.1) (hL₁.trans hD.1) (hL₁'.trans hD.1)
  have hge : ∀ {d : ℝ → ℝ} {A E : ℝ}, A ≤ B → E ≤ D → (∀ s, s ≤ -A → d s = M.length) →
      (∀ s, A ≤ s → d s = M'.length) → (∀ s, d s ≤ E) → ∀ s, d s ≤ k s := by
    intro d A E hA hE hl hr hd s
    rcases le_or_gt s (-B) with h | h
    · rw [hl s (by linarith)]; exact hkl s h
    rcases le_or_gt B s with h' | h'
    · rw [hr s (by linarith)]; exact hkr s h'
    · rw [hkm s ⟨h.le, h'.le⟩]; exact (hd s).trans hE
  obtain ⟨ζ, hζ, hζle⟩ : ∃ ζ > 0, ζ ≤ η₁ ∧ ζ ≤ η₂ ∧ ζ ≤ ην ∧ ζ ≤ δN :=
    ⟨min (min η₁ η₂) (min ην δN), lt_min (lt_min hη₁ hη₂) (lt_min hην hδN), by simp⟩
  have hkS : AgreeOn (rightOfCurve fun s ↦ k s - ζ) S.toSurface Y.sheet :=
    (hp₁ B hB.1 k (fun s hs ↦ by rw [hkm s hs]; exact hD.1) hkl hkr).mono
      fun q (hq : k q.1 - ζ < q.2.1) ↦ show k q.1 - η₁ < q.2.1 by linarith
  have hkS' : AgreeOn (rightOfCurve fun s ↦ k s - ζ) S'.toSurface Y.sheet :=
    (hp₂ B hB.2.1 k (fun s hs ↦ by rw [hkm s hs]; exact hD.2.1) hkl hkr).mono
      fun q (hq : k q.1 - ζ < q.2.1) ↦ show k q.1 - η₂ < q.2.1 by linarith
  have hν0' : ∀ r < ζ, ν r = 0 := fun r hr ↦ hν0 r (hr.trans_le hζle.2.2.1)
  have hNζ : AgreeOn (beforeTime ζ) N.toSurface Y.sheet :=
    hN.mono fun q (hq : q.2.1 < ζ) ↦ hq.trans_le hζle.2.2.2
  obtain ⟨W, hWl, hWr⟩ :=
    S.exists_isWhiskerRight_of_profile N hζ hk hν hν0' ⟨_, hνR⟩ htan hkS hNζ
  obtain ⟨W', hWl', hWr'⟩ :=
    S'.exists_isWhiskerRight_of_profile N hζ hk hν hν0' ⟨_, hνR⟩ htan hkS' hNζ
  have e₁ : U.IsEquivalent W := isEquivalent_of_profile_le hη hζ hc hk
    (hge hB.2.2.1 hD.2.2.1 hcl hcr hDc) hμ0 hμR hν0' ⟨_, hνR⟩ hcS hl hr hWl hWr
  have e₂ : U'.IsEquivalent W' := isEquivalent_of_profile_le hη' hζ hc' hk
    (hge hB.2.2.2.1 hD.2.2.2.1 hcl' hcr' hDc') hμ'0 hμ'R hν0' ⟨_, hνR⟩ hcS' hl' hr'
      hWl' hWr'
  have hagree := hfg.agreeOn hK.isClosed
  obtain ⟨f', g', hfg'⟩ := hfg.of_agreeOn (S' := W.toSurface) (T' := W'.toSurface) hK.isClosed
    (U := {x | x.2 < k x.1 + ζ})
    (isOpen_lt continuous_snd ((hk.contDiff.continuous.comp continuous_fst).add continuous_const))
    (fun x hx ↦ by
      have hb := hRK hx
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_le, abs_le] at hb
      change x.2 < k x.1 + ζ
      rw [hkm x.1 ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩]
      linarith [hb.2.2])
    hWl hWl' fun q hq ↦ by
      rcases lt_or_ge q.2.1 (k q.1 + ζ) with h | h
      · exact (((hWl.mono (inter_subset_left)).trans (hagree.mono inter_subset_right)).trans
          (hWl'.mono inter_subset_left).symm) q ⟨h, hq⟩
      · have hq' : q ∈ rightOfCurve (fun s ↦ k s - ζ) :=
          show k q.1 - ζ < q.2.1 by linarith
        exact ⟨(hWr q hq').1.trans (hWr' q hq').1.symm, (hWr q hq').2.trans (hWr' q hq').2.symm⟩
  exact FramedSurface.IsEquivalent.trans e₁
    (FramedSurface.IsEquivalent.trans ⟨K, hK, f', g', hfg'⟩ (FramedSurface.IsEquivalent.symm e₂))

end FramedTwoBordism

end CobordismLow
