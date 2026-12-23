import Canon.Lemmas.CobordismLow.VerticalComp
import Canon.Lemmas.CobordismLow.WhiskerRight

/-!
# Laws of whiskering on the right

A cylinder whiskered on the right is the cylinder on the composite, whiskering by an identity
changes nothing up to equivalence, and whiskering respects vertical composition.

## Main results

* `CobordismLow.FramedTwoBordism.isWhiskerRight_id`,
  `CobordismLow.FramedTwoBordism.IsWhiskerRight.id_right`,
  `CobordismLow.FramedTwoBordism.IsWhiskerRight.vcomp`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- Slid frames along two functions with the same value and slope at a height are equal there. -/
theorem FramedSurface.shearFrame_congr (A : FramedSurface) {c c' μ : ℝ → ℝ} {q : SurfaceSpace}
    (h : c q.1 = c' q.1) (h' : deriv c q.1 = deriv c' q.1) :
    FramedSurface.unshear c q = FramedSurface.unshear c' q ∧
      A.shearFrame c μ q = A.shearFrame c' μ q := by
  have hu : FramedSurface.unshear c q = FramedSurface.unshear c' q := by
    simp [FramedSurface.unshear, h]
  refine ⟨hu, funext fun i ↦ ?_⟩
  simp [FramedSurface.shearFrame, hu, h, h']

namespace FramedTwoBordism

open FramedSurface

variable {X Y Z : FramedPoints} {M M' M'' : FramedBordism X Y} {N : FramedBordism Y Z}

/-- A cylinder whiskered on the right is the cylinder on the composite. -/
theorem isWhiskerRight_id {I : FramedTwoBordism M M} {J : FramedTwoBordism (M.comp N) (M.comp N)}
    (hI : I.toSurface = M.toSurface) (hJ : J.toSurface = (M.comp N).toSurface) :
    IsWhiskerRight I N J := by
  obtain ⟨δ, hδ, hl, hr⟩ := M.exists_agreeOn_comp N
  obtain ⟨δ₁, hδ₁, -, hM⟩ := M.exists_collar
  set η := min δ δ₁
  refine ⟨fun _ ↦ M.length, fun _ ↦ 0, η, lt_min hδ hδ₁,
    ⟨contDiff_const, fun _ ↦ M.length_nonneg, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, contDiff_const,
    fun _ _ ↦ rfl, ?_, ?_, fun q hq ↦ ?_⟩
  · exact hI ▸ hM.mono fun q (hq : M.length - η < q.2.1) ↦
      show M.length - δ₁ < q.2.1 by linarith [min_le_right δ δ₁]
  · refine fun q (hq : q.2.1 < M.length + η) ↦ ?_
    rw [hI, hJ]
    exact hl q (show q.2.1 < M.length + δ by linarith [min_le_left δ δ₁])
  · have hq' : M.length - η < q.2.1 := hq
    have e := hr q (show M.length - δ < q.2.1 by linarith [min_le_left δ δ₁])
    obtain ⟨h₁, h₂⟩ := N.toSurface.frame_unshear_eq_translate (c := fun _ ↦ M.length) (q := q) rfl
    rw [hJ, e.1, e.2, shearFrame_eq_frame _ (Or.inl rfl), h₁, h₂]
    exact ⟨Iff.rfl, rfl⟩

/-- Whiskering on the right by an identity gives an equivalent surface. -/
theorem IsWhiskerRight.id_right {S : FramedTwoBordism M M'}
    {U : FramedTwoBordism (M.comp (FramedBordism.id Y)) (M'.comp (FramedBordism.id Y))}
    (h : IsWhiskerRight S (FramedBordism.id Y) U) : U.toSurface.IsEquivalent S.toSurface := by
  obtain ⟨η, B, D, hη, hB, hD, hD', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkl, hkr⟩ :=
    exists_plateau_profile M.length_nonneg M'.length_nonneg hB hD hD'
  have hS := hp B le_rfl k (fun s hs ↦ (hkm s hs).ge) hkl hkr
  obtain ⟨S', hS'⟩ := S.exists_copy (M.comp_id).symm (M'.comp_id).symm
  have hw : IsWhiskerRight S (FramedBordism.id Y) S' :=
    ⟨k, fun _ ↦ 0, η, hη, hk, contDiff_const, fun _ _ ↦ rfl, hS, hS' ▸ AgreeOn.refl _ _,
      fun q hq ↦ by
        rw [hS', (hS q hq).1, (hS q hq).2, shearFrame_eq_frame _ (Or.inl rfl)]
        exact ⟨Iff.rfl, rfl⟩⟩
  exact hS' ▸ h.isEquivalent hw (FramedSurface.IsEquivalent.refl _)

/-- Whiskerings on the right along two profiles glue, the second translated in height, to a
whiskering of the glued 2-bordism along the glued profile, when the profiles are constant on the
band of gluing. -/
theorem isWhiskerRight_glue {S : FramedTwoBordism M M'} {T : FramedTwoBordism M' M''}
    {V : FramedTwoBordism M M''} {U₁ : FramedTwoBordism (M.comp N) (M'.comp N)}
    {U₂ : FramedTwoBordism (M'.comp N) (M''.comp N)}
    {G : FramedTwoBordism (M.comp N) (M''.comp N)} {c c' μ : ℝ → ℝ} {ζ K K' k₁ a : ℝ}
    (hζ : 0 < ζ) (hc : IsProfile M.length M'.length c) (hc' : IsProfile M'.length M''.length c')
    (hμ : ContDiff ℝ ∞ μ) (hμ0' : ∀ r < ζ, μ r = 0)
    (hcS : AgreeOn (rightOfCurve fun s ↦ c s - ζ) S.toSurface Y.sheet)
    (hcT : AgreeOn (rightOfCurve fun s ↦ c' s - ζ) T.toSurface Y.sheet)
    (hl : AgreeOn (leftOfCurve fun s ↦ c s + ζ) U₁.toSurface S.toSurface)
    (hr : ∀ q ∈ rightOfCurve (fun s ↦ c s - ζ),
      (q ∈ U₁.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
        U₁.toSurface.frame q = N.toSurface.shearFrame c μ q)
    (hl' : AgreeOn (leftOfCurve fun s ↦ c' s + ζ) U₂.toSurface T.toSurface)
    (hr' : ∀ q ∈ rightOfCurve (fun s ↦ c' s - ζ),
      (q ∈ U₂.toSurface.carrier ↔ unshear c' q ∈ N.toSurface.carrier) ∧
        U₂.toSurface.frame q = N.toSurface.shearFrame c' μ q)
    (hKl : ∀ s, s ≤ -K → c s = M.length) (hKr : ∀ s, K ≤ s → c s = M'.length)
    (hKl' : ∀ s, s ≤ -K' → c' s = M'.length) (hKr' : ∀ s, K' ≤ s → c' s = M''.length)
    (hk : K ≤ k₁) (ha : k₁ + 1 - a ≤ -K')
    (v₁ : AgreeOn (belowHeight (k₁ + 1)) V.toSurface S.toSurface)
    (v₂ : AgreeOn (aboveHeight k₁) V.toSurface (T.toSurface.translate a 0))
    (g₁ : AgreeOn (belowHeight (k₁ + 1)) G.toSurface U₁.toSurface)
    (g₂ : AgreeOn (aboveHeight k₁) G.toSurface (U₂.toSurface.translate a 0)) :
    IsWhiskerRight V N G := by
  set c₂ : ℝ → ℝ := fun s ↦ c s + c' (s - a) - M'.length
  have hlow : ∀ s, s < k₁ + 1 → c₂ s = c s := fun s hs ↦ by
    simp only [c₂, hKl' (s - a) (by linarith)]
    ring
  have hhigh : ∀ s, k₁ < s → c₂ s = c' (s - a) := fun s hs ↦ by
    simp only [c₂, hKr s (by linarith)]
    ring
  have hcases : ∀ q : SurfaceSpace, q ∈ belowHeight (k₁ + 1) ∨ q ∈ aboveHeight k₁ := fun q ↦
    (lt_or_ge q.1 (k₁ + 1)).imp id fun h ↦ show k₁ < q.1 by linarith
  refine ⟨c₂, μ, ζ, hζ, ⟨(hc.contDiff.add
    (hc'.contDiff.comp (contDiff_id.sub contDiff_const))).sub contDiff_const, fun s ↦ ?_, ?_⟩,
    hμ, hμ0', fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases lt_or_ge s (k₁ + 1) with h | h
    · exact hlow s h ▸ hc.nonneg s
    · exact hhigh s (by linarith) ▸ hc'.nonneg _
  · obtain ⟨K₂, hK₂⟩ : ∃ K₂, K ≤ K₂ ∧ -(k₁ + 1) < K₂ ∧ k₁ < K₂ ∧ K' + a ≤ K₂ :=
      ⟨max (max K (-(k₁ + 1) + 1)) (max (k₁ + 1) (K' + a)),
        (le_max_left _ _).trans (le_max_left _ _),
        (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_left _ _)),
        (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    exact ⟨K₂, fun s hs ↦ by rw [hlow s (by linarith), hKl s (by linarith)],
      fun s hs ↦ by rw [hhigh s (by linarith), hKr' _ (by linarith)]⟩
  · have hq' : c₂ q.1 - ζ < q.2.1 := hq
    rcases hcases q with h | h
    · exact ((v₁.mono inter_subset_left).trans (hcS.mono inter_subset_right)) q
        ⟨h, show c q.1 - ζ < q.2.1 by linarith [hlow q.1 h]⟩
    · exact ((v₂.mono inter_subset_left).trans ((Y.translate_sheet a 0 ▸ hcT.translate a 0).mono
        inter_subset_right)) q
        ⟨h, show c' (q.1 - a) - ζ < q.2.1 - 0 by linarith [hhigh q.1 h]⟩
  · have hq' : q.2.1 < c₂ q.1 + ζ := hq
    rcases hcases q with h | h
    · exact (((g₁.mono inter_subset_left).trans (hl.mono inter_subset_right)).trans
        (v₁.mono inter_subset_left).symm) q
        ⟨h, show q.2.1 < c q.1 + ζ by linarith [hlow q.1 h]⟩
    · exact (((g₂.mono inter_subset_left).trans ((hl'.translate a 0).mono
        inter_subset_right)).trans (v₂.mono inter_subset_left).symm) q
        ⟨h, show q.2.1 - 0 < c' (q.1 - a) + ζ by linarith [hhigh q.1 h]⟩
  · have hq' : c₂ q.1 - ζ < q.2.1 := hq
    rcases hcases q with h | h
    · have e := g₁ q h
      have e' := hr q (show c q.1 - ζ < q.2.1 by linarith [hlow q.1 h])
      obtain ⟨hu, hf⟩ := N.toSurface.shearFrame_congr (μ := μ) (hlow q.1 h)
        (EventuallyEq.deriv_eq (eventuallyEq_of_mem (Iio_mem_nhds h) fun s hs ↦ hlow s hs))
      rw [hu, hf]
      exact ⟨e.1.trans e'.1, e.2.trans e'.2⟩
    · have e := g₂ q h
      rw [mem_translate, frame_translate, sub_zero] at e
      have e' := hr' (q.1 - a, (q.2.1, q.2.2))
        (show c' (q.1 - a) - ζ < q.2.1 by linarith [hhigh q.1 h])
      have hd : deriv c₂ q.1 = deriv c' (q.1 - a) := by
        rw [EventuallyEq.deriv_eq (f := fun s ↦ c' (s - a))
          (eventuallyEq_of_mem (Ioi_mem_nhds h) fun s hs ↦ hhigh s hs), deriv_comp_sub_const]
      have hu : ((q.1 - a, (q.2.1 - c' (q.1 - a), q.2.2)) : SurfaceSpace) =
          (q.1 - a, (unshear c₂ q).2) := by
        simp [unshear, hhigh q.1 h]
      refine ⟨(e.1.trans e'.1).trans ?_, (e.2.trans e'.2).trans (funext fun i ↦ ?_)⟩
      · change ((q.1 - a, (q.2.1 - c' (q.1 - a), q.2.2)) : SurfaceSpace) ∈ _ ↔ _
        rw [hu]
        exact (N.isHeightInvariant.mem_iff _ _).symm
      · simp only [shearFrame, hd, hhigh q.1 h]
        rw [show unshear c' (q.1 - a, (q.2.1, q.2.2)) = (q.1 - a, (unshear c₂ q).2) from hu,
          ← N.isHeightInvariant.frame_eq]

/-- Whiskering on the right respects vertical composition. -/
theorem IsWhiskerRight.vcomp {S : FramedTwoBordism M M'} {T : FramedTwoBordism M' M''}
    {U : FramedTwoBordism (M.comp N) (M'.comp N)} {U' : FramedTwoBordism (M'.comp N) (M''.comp N)}
    {V : FramedTwoBordism M M''} {G W : FramedTwoBordism (M.comp N) (M''.comp N)}
    (hU : IsWhiskerRight S N U) (hU' : IsWhiskerRight T N U') (hV : IsVertComp S T V)
    (hG : IsVertComp U U' G) (hW : IsWhiskerRight V N W) : G.IsEquivalent W := by
  obtain ⟨μ, ημ, hημ, hμ, hμ0, hμR, htan⟩ := N.exists_switch
  obtain ⟨δN, hδN, hN, -⟩ := N.exists_collar
  obtain ⟨η₁, B, D, hη₁, hB, hD₁, hD₁', hp⟩ := S.exists_adapted_bound
  obtain ⟨η₂, B', D', hη₂, hB', hD₂, hD₂', hp'⟩ := T.exists_adapted_bound
  obtain ⟨c, hc, hcm, hcl, hcr⟩ :=
    exists_plateau_profile M.length_nonneg M'.length_nonneg hB hD₁ hD₁'
  obtain ⟨c', hc', hcm', hcl', hcr'⟩ :=
    exists_plateau_profile M'.length_nonneg M''.length_nonneg hB' hD₂ hD₂'
  obtain ⟨ζ, hζ, hζle⟩ : ∃ ζ > 0, ζ ≤ η₁ ∧ ζ ≤ η₂ ∧ ζ ≤ ημ ∧ ζ ≤ δN :=
    ⟨min (min η₁ η₂) (min ημ δN), lt_min (lt_min hη₁ hη₂) (lt_min hημ hδN), by simp⟩
  have hcS : AgreeOn (rightOfCurve fun s ↦ c s - ζ) S.toSurface Y.sheet :=
    (hp B le_rfl c (fun s hs ↦ (hcm s hs).ge) hcl hcr).mono
      fun q (hq : c q.1 - ζ < q.2.1) ↦ show c q.1 - η₁ < q.2.1 by linarith
  have hcT : AgreeOn (rightOfCurve fun s ↦ c' s - ζ) T.toSurface Y.sheet :=
    (hp' B' le_rfl c' (fun s hs ↦ (hcm' s hs).ge) hcl' hcr').mono
      fun q (hq : c' q.1 - ζ < q.2.1) ↦ show c' q.1 - η₂ < q.2.1 by linarith
  have hμ0' : ∀ r < ζ, μ r = 0 := fun r hr ↦ hμ0 r (hr.trans_le hζle.2.2.1)
  have hNζ : AgreeOn (beforeTime ζ) N.toSurface Y.sheet :=
    hN.mono fun q (hq : q.2.1 < ζ) ↦ hq.trans_le hζle.2.2.2
  obtain ⟨U₁, hl, hr⟩ :=
    S.exists_isWhiskerRight_of_profile N hζ hc hμ hμ0' ⟨_, hμR⟩ htan hcS hNζ
  obtain ⟨U₁', hl', hr'⟩ :=
    T.exists_isWhiskerRight_of_profile N hζ hc' hμ hμ0' ⟨_, hμR⟩ htan hcT hNζ
  obtain ⟨K, hKl, hKr⟩ := hc.exists_eq
  obtain ⟨K', hKl', hKr'⟩ := hc'.exists_eq
  obtain ⟨bS, hbS⟩ := S.exists_top
  obtain ⟨bU, hbU⟩ := U₁.exists_top
  obtain ⟨aT, haT⟩ := T.exists_bottom
  obtain ⟨aU, haU⟩ := U₁'.exists_bottom
  -- the band of gluing and the shift
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, K ≤ k₁ ∧ bS ≤ k₁ ∧ bU ≤ k₁ := ⟨max K (max bS bU), by simp⟩
  obtain ⟨a, ha⟩ : ∃ a, k₁ + 1 - a ≤ -K' ∧ k₁ + 1 ≤ aT + a ∧ k₁ + 1 ≤ aU + a :=
    ⟨max (k₁ + 1 + K') (max (k₁ + 1 - aT) (k₁ + 1 - aU)), by
      refine ⟨?_, ?_, ?_⟩ <;>
      linarith [le_max_left (k₁ + 1 + K') (max (k₁ + 1 - aT) (k₁ + 1 - aU)),
        le_max_right (k₁ + 1 + K') (max (k₁ + 1 - aT) (k₁ + 1 - aU)),
        le_max_left (k₁ + 1 - aT) (k₁ + 1 - aU), le_max_right (k₁ + 1 - aT) (k₁ + 1 - aU)]⟩
  have hS₁ := hbS.mono fun q (hq : k₁ < q.1) ↦ hk₁.2.1.trans_lt hq
  have hT₁ := (agreeOn_translate_below haT a).mono fun q (hq : q.1 < k₁ + 1) ↦ hq.trans_le ha.2.1
  have hU₁ := hbU.mono fun q (hq : k₁ < q.1) ↦ hk₁.2.2.trans_lt hq
  have hU₁' := (agreeOn_translate_below haU a).mono fun q (hq : q.1 < k₁ + 1) ↦ hq.trans_le ha.2.2
  obtain ⟨V₁, v₁, v₂⟩ := exists_glue_heights S T (lt_add_one k₁) hS₁ hT₁
  obtain ⟨G₁, g₁, g₂⟩ := exists_glue_heights U₁ U₁' (lt_add_one k₁) hU₁ hU₁'
  have hG₁ : IsWhiskerRight V₁ N G₁ :=
    isWhiskerRight_glue hζ hc hc' hμ hμ0' hcS hcT hl hr hl' hr' hKl hKr hKl' hKr' hk₁.1 ha.1
      v₁ v₂ g₁ g₂
  have hVV : V.IsEquivalent V₁ :=
    hV.isEquivalent_of_same ⟨a, k₁, k₁ + 1, lt_add_one k₁, hS₁, hT₁, v₁, v₂⟩
  have hGG : G.IsEquivalent G₁ :=
    hG.isEquivalent ⟨a, k₁, k₁ + 1, lt_add_one k₁, hU₁, hU₁', g₁, g₂⟩
      (hU.isEquivalent ⟨c, μ, ζ, hζ, hc, hμ, hμ0', hcS, hl, hr⟩ (FramedSurface.IsEquivalent.refl _))
      (hU'.isEquivalent ⟨c', μ, ζ, hζ, hc', hμ, hμ0', hcT, hl', hr'⟩
        (FramedSurface.IsEquivalent.refl _))
  exact FramedSurface.IsEquivalent.trans hGG
    (FramedSurface.IsEquivalent.symm (hW.isEquivalent hG₁ hVV))

end FramedTwoBordism

end CobordismLow
