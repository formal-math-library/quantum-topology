import Canon.Lemmas.CobordismLow.WhiskerRight

/-!
# Associativity of the whiskerings

The two whiskerings commute up to equivalence, and whiskering on the right by a composite is
whiskering twice up to equivalence: in both cases one composite is a whiskering of the other kind
along a profile moved by a constant.

## Main results

* `CobordismLow.FramedTwoBordism.IsWhiskerLeft.assoc`: the whiskerings commute.
* `CobordismLow.FramedTwoBordism.IsWhiskerRight.comp_right`: whiskering by a composite.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedTwoBordism

open FramedSurface

variable {W X Y Z : FramedPoints}

/-- A profile moved up by a constant is a profile between the moved constants. -/
theorem IsProfile.add_const {L L' a : ℝ} {c : ℝ → ℝ} (h : IsProfile L L' c) (ha : 0 ≤ a) :
    IsProfile (L + a) (L' + a) fun s ↦ c s + a :=
  let ⟨K, hl, hr⟩ := h.exists_eq
  ⟨h.contDiff.add contDiff_const, fun s ↦ add_nonneg (h.nonneg s) ha, K,
    fun s hs ↦ by simp only [hl s hs], fun s hs ↦ by simp only [hr s hs]⟩

/-- Whiskering on the left commutes with whiskering on the right. -/
theorem IsWhiskerLeft.assoc {M : FramedBordism W X} {N N' : FramedBordism X Y}
    {P : FramedBordism Y Z} {S : FramedTwoBordism N N'}
    {U : FramedTwoBordism (M.comp N) (M.comp N')}
    {V : FramedTwoBordism ((M.comp N).comp P) ((M.comp N').comp P)}
    {U' : FramedTwoBordism (N.comp P) (N'.comp P)}
    {V' : FramedTwoBordism (M.comp (N.comp P)) (M.comp (N'.comp P))}
    (hU : IsWhiskerLeft M S U) (hV : IsWhiskerRight U P V) (hU' : IsWhiskerRight S P U')
    (hV' : IsWhiskerLeft M U' V') : V.toSurface.IsEquivalent V'.toSurface := by
  obtain ⟨V₀, hV₀⟩ := exists_copy V' (M.comp_assoc N P).symm (M.comp_assoc N' P).symm
  obtain ⟨η₁, hη₁, hA, hB⟩ := hU
  obtain ⟨c, μ, η₂, hη₂, hc, hμ, hμ0, hS, hl, hr⟩ := hU'
  obtain ⟨η₃, hη₃, hA', hB'⟩ := hV'
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  set η := min η₁ (min η₂ η₃)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  obtain ⟨i₁, i₂, i₃⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ := by simp [η]
  have hU : IsWhiskerRight U P V₀ := by
    refine ⟨fun s ↦ c s + L, μ, η, hη, ?_, hμ, fun r hr ↦ hμ0 r (hr.trans_le i₂), ?_, ?_, ?_⟩
    · change IsProfile (L + N.length) (L + N'.length) _
      rw [add_comm L N.length, add_comm L N'.length]
      exact hc.add_const hL
    · intro q (hq : c q.1 + L - η < q.2.1)
      have e := hB q (show L - η₁ < q.2.1 by linarith [hc.nonneg q.1])
      have e' := (hS.translate 0 L) q (show c (q.1 - 0) - η₂ < q.2.1 - L by
        rw [sub_zero]; linarith)
      rw [Y.translate_sheet] at e'
      exact ⟨e.1.trans e'.1, e.2.trans e'.2⟩
    · rw [hV₀]
      intro q (hq : q.2.1 < c q.1 + L + η)
      rcases le_or_gt q.2.1 L with h | h
      · exact ((hA'.mono inter_subset_left).trans (hA.mono inter_subset_right).symm) q
          ⟨show q.2.1 < L + η₃ by linarith, show q.2.1 < L + η₁ by linarith⟩
      · have e₁ := hB' q (show L - η₃ < q.2.1 by linarith)
        have e₂ := (hl.translate 0 L) q (show q.2.1 - L < c (q.1 - 0) + η₂ by
          rw [sub_zero]; linarith)
        have e₃ := hB q (show L - η₁ < q.2.1 by linarith)
        exact ⟨(e₁.1.trans e₂.1).trans e₃.1.symm, (e₁.2.trans e₂.2).trans e₃.2.symm⟩
    · rw [hV₀]
      intro q (hq : c q.1 + L - η < q.2.1)
      have e₁ := hB' q (show L - η₃ < q.2.1 by linarith [hc.nonneg q.1])
      have e₂ := hr (q.1 - 0, (q.2.1 - L, q.2.2)) (show c (q.1 - 0) - η₂ < q.2.1 - L by
        rw [sub_zero]; linarith)
      have ht : q.2.1 - (c q.1 + L) = q.2.1 - L - c q.1 := by ring
      have hu : unshear (fun s ↦ c s + L) q = unshear c (q.1 - 0, (q.2.1 - L, q.2.2)) := by
        simp only [unshear, sub_zero, ht]
      refine ⟨e₁.1.trans (mem_translate.trans (e₂.1.trans (by rw [hu]))), ?_⟩
      rw [e₁.2, frame_translate, e₂.2]
      funext i
      simp only [shearFrame, hu, sub_zero, ht, deriv_add_const]
  exact hV₀ ▸ hV.isEquivalent hU (.refl _)

/-- Right whiskerings exist with a switch that vanishes near and after the end of the 1-bordism. -/
theorem exists_isWhiskerRight_switch {M M' : FramedBordism W X} (S : FramedTwoBordism M M')
    (N : FramedBordism X Y) :
    ∃ U : FramedTwoBordism (M.comp N) (M'.comp N), ∃ c μ : ℝ → ℝ, ∃ η > 0,
      IsProfile M.length M'.length c ∧ ContDiff ℝ ∞ μ ∧ (∀ r < η, μ r = 0) ∧
      (∀ r, N.length - η < r → μ r = 0) ∧
      AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface X.sheet ∧
      AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface ∧
      ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
        (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
          U.toSurface.frame q = N.toSurface.shearFrame c μ q := by
  obtain ⟨μ, η₁, hη₁, hμ, hμ0, hμR, htan⟩ := N.exists_switch
  obtain ⟨δ, hδ, hN, -⟩ := N.exists_collar
  obtain ⟨η₂, B, D, hη₂, hB, hD, hD', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkl, hkr⟩ :=
    exists_plateau_profile M.length_nonneg M'.length_nonneg hB hD hD'
  set η := min η₁ (min δ η₂)
  have hη : 0 < η := lt_min hη₁ (lt_min hδ hη₂)
  obtain ⟨i₁, i₂, i₃⟩ : η ≤ η₁ ∧ η ≤ δ ∧ η ≤ η₂ := by simp [η]
  have hS : AgreeOn (rightOfCurve fun s ↦ k s - η) S.toSurface X.sheet :=
    (hp B le_rfl k (fun s hs ↦ (hkm s hs).ge) hkl hkr).mono
      fun q (hq : k q.1 - η < q.2.1) ↦ show k q.1 - η₂ < q.2.1 by linarith
  have hμ0' : ∀ r < η, μ r = 0 := fun r hr ↦ hμ0 r (hr.trans_le i₁)
  obtain ⟨U, hl, hr⟩ := S.exists_isWhiskerRight_of_profile N hη hk hμ hμ0' ⟨_, hμR⟩ htan hS
    (hN.mono fun q (hq : q.2.1 < η) ↦ hq.trans_le i₂)
  exact ⟨U, k, μ, η, hη, hk, hμ, hμ0', fun r hr ↦ hμR r (by linarith), hS, hl, hr⟩

/-- Whiskering on the right by a composite is whiskering twice. -/
theorem IsWhiskerRight.comp_right {M M' : FramedBordism W X} {N : FramedBordism X Y}
    {P : FramedBordism Y Z} {S : FramedTwoBordism M M'}
    {U : FramedTwoBordism (M.comp (N.comp P)) (M'.comp (N.comp P))}
    {V : FramedTwoBordism (M.comp N) (M'.comp N)}
    {V' : FramedTwoBordism ((M.comp N).comp P) ((M'.comp N).comp P)}
    (hU : IsWhiskerRight S (N.comp P) U) (hV : IsWhiskerRight S N V)
    (hV' : IsWhiskerRight V P V') : U.toSurface.IsEquivalent V'.toSurface := by
  obtain ⟨V₁, c, μ, η₁, hη₁, hc, hμ, hμ0, hμR, hS, hl, hr⟩ := exists_isWhiskerRight_switch S N
  obtain ⟨ν, η₂, hη₂, hν, hν0, hνR, htan⟩ := P.exists_switch
  obtain ⟨δN, hδN, -, hNY⟩ := N.exists_collar
  obtain ⟨δP, hδP, hP, -⟩ := P.exists_collar
  set L := N.length
  have hL : 0 ≤ L := N.length_nonneg
  set η := min (min η₁ η₂) (min δN δP)
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min hδN hδP)
  obtain ⟨⟨i₁, i₂⟩, i₃, i₄⟩ : (η ≤ η₁ ∧ η ≤ η₂) ∧ η ≤ δN ∧ η ≤ δP := by simp [η]
  have hk : IsProfile (M.comp N).length (M'.comp N).length fun s ↦ c s + L := hc.add_const hL
  have hV₁Y : AgreeOn (rightOfCurve fun s ↦ c s + L - η) V₁.toSurface Y.sheet := by
    intro q (hq : c q.1 + L - η < q.2.1)
    have e := hr q (show c q.1 - η₁ < q.2.1 by linarith)
    have e' := hNY (unshear c q) (show L - δN < q.2.1 - c q.1 by linarith)
    refine ⟨e.1.trans e'.1, ?_⟩
    rw [e.2, shearFrame_eq_frame _ (Or.inl (hμR _ (by linarith))), e'.2]
    rfl
  obtain ⟨V₂, hl', hr'⟩ := V₁.exists_isWhiskerRight_of_profile P hη hk hν
    (fun r hr ↦ hν0 r (hr.trans_le i₂)) ⟨_, hνR⟩ htan hV₁Y
    (hP.mono fun q (hq : q.2.1 < η) ↦ hq.trans_le i₄)
  obtain ⟨U₁, hU₁⟩ := exists_copy V₂ (M.comp_assoc N P) (M'.comp_assoc N P)
  have e₁ : V.IsEquivalent V₁ :=
    hV.isEquivalent ⟨c, μ, η₁, hη₁, hc, hμ, hμ0, hS, hl, hr⟩ (.refl _)
  have e₂ : V'.IsEquivalent V₂ := hV'.isEquivalent
    ⟨_, ν, η, hη, hk, hν, fun r hr ↦ hν0 r (hr.trans_le i₂), hV₁Y, hl', hr'⟩ e₁
  have hU' : IsWhiskerRight S (N.comp P) U₁ := by
    refine ⟨c, fun r ↦ μ r + ν (r - L), η, hη, hc,
      hμ.add (hν.comp (contDiff_id.sub contDiff_const)), fun r hr ↦ ?_,
      hS.mono fun q (hq : c q.1 - η < q.2.1) ↦ show c q.1 - η₁ < q.2.1 by linarith, ?_, ?_⟩
    · simp [hμ0 r (hr.trans_le i₁), hν0 (r - L) (by linarith)]
    · rw [hU₁]
      exact (hl'.mono fun q (hq : q.2.1 < c q.1 + η) ↦
        show q.2.1 < c q.1 + L + η by linarith).trans
          (hl.mono fun q (hq : q.2.1 < c q.1 + η) ↦ show q.2.1 < c q.1 + η₁ by linarith)
    · rw [hU₁]
      intro q (hq : c q.1 - η < q.2.1)
      rcases le_or_gt q.2.1 (c q.1 + L) with h | h
      · have e := hl' q (show q.2.1 < c q.1 + L + η by linarith)
        have e' := hr q (show c q.1 - η₁ < q.2.1 by linarith)
        have e'' := N.agreeOn_comp_of_le P (unshear c q) (show q.2.1 - c q.1 ≤ L by linarith)
        refine ⟨(e.1.trans e'.1).trans e''.1.symm, ?_⟩
        funext i
        rw [e.2, e'.2]
        simp only [shearFrame, e''.2, hν0 (q.2.1 - c q.1 - L) (by linarith), add_zero]
      · have e := hr' q (show c q.1 + L - η < q.2.1 by linarith)
        have e'' := N.agreeOn_comp_of_gt P (unshear c q) (show L < q.2.1 - c q.1 by linarith)
        have ht : q.2.1 - c q.1 - L = q.2.1 - (c q.1 + L) := by ring
        have hu : ((unshear c q).1 - 0, ((unshear c q).2.1 - L, (unshear c q).2.2)) =
            unshear (fun s ↦ c s + L) q := by
          simp only [unshear, sub_zero, ht]
        have e₃ := e''.1.trans mem_translate
        have e₄ := e''.2.trans (frame_translate _ _ _)
        rw [hu] at e₃ e₄
        refine ⟨e.1.trans e₃.symm, ?_⟩
        funext i
        rw [e.2]
        simp only [shearFrame, e₄, hμR (q.2.1 - c q.1) (by linarith), zero_add, ht,
          deriv_add_const]
  exact FramedSurface.IsEquivalent.trans (hU₁ ▸ hU.isEquivalent hU' (.refl _))
    (FramedSurface.IsEquivalent.symm e₂)

end FramedTwoBordism

end CobordismLow
