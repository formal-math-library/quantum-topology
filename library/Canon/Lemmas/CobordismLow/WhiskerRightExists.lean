import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.Shear

/-!
# Existence of whiskerings on the right

A 2-bordism followed by a 1-bordism slid along a given profile, with a given switch of the
framing, exists.

## Main results

* `CobordismLow.FramedTwoBordism.exists_isWhiskerRight_of_profile`: prescribed data.
* `CobordismLow.FramedTwoBordism.exists_isWhiskerRight`: right whiskerings exist.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedTwoBordism

open FramedSurface

variable {X Y Z : FramedPoints} {M M' : FramedBordism X Y}

/-- A 2-bordism followed by a slid 1-bordism exists for every profile `c` beyond which the
2-bordism is the sheet, every switch `μ` of the framing, and every `η` within the collar. -/
theorem exists_isWhiskerRight_of_profile (S : FramedTwoBordism M M') (N : FramedBordism Y Z)
    {c μ : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hc : IsProfile M.length M'.length c)
    (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ r < η, μ r = 0) (hμR : ∃ R, ∀ r, R < r → μ r = 0)
    (htan : ∀ p ∈ N.toSurface.carrier, μ p.2.1 ≠ 1 →
      timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ N.toSurface.carrier p))
    (hS : AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet)
    (hN : AgreeOn (beforeTime η) N.toSurface Y.sheet) :
    ∃ U : FramedTwoBordism (M.comp N) (M'.comp N),
      AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface ∧
        ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
          (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
            U.toSurface.frame q = N.toSurface.shearFrame c μ q := by
  obtain ⟨B, hB⟩ := exists_shear N.toSurface hc.contDiff hμ htan
  have hcc : Continuous c := hc.contDiff.continuous
  set A := S.toSurface
  set U₁ := leftOfCurve fun s ↦ c s + η
  set U₂ := rightOfCurve fun s ↦ c s - η
  have hBY : AgreeOn U₁ B Y.sheet := fun q (hq : q.2.1 < c q.1 + η) ↦ by
    have hu : q.2.1 - c q.1 < η := by linarith
    rw [(hB q).1, (hB q).2, shearFrame_eq_frame _ (Or.inl (hμ0 _ hu))]
    exact hN _ hu
  have hAB : AgreeOn (U₁ ∩ U₂) A B :=
    (hS.mono inter_subset_right).trans (hBY.mono inter_subset_left).symm
  set W := glue A B (isOpen_leftOfCurve (hcc.add continuous_const))
    (isOpen_rightOfCurve (hcc.sub continuous_const)) hAB
  have hWA : AgreeOn U₁ W A := agreeOn_glue_left _ _ hAB
  have hWB : AgreeOn U₂ W B := agreeOn_glue_right _ _ hAB
  obtain ⟨K, hKl, hKr⟩ := hc.exists_eq
  -- far below and far above the glued surface is a composite
  have hend : ∀ {O : Set ℝ} {P : FramedBordism X Y}, IsOpen O → (∀ s ∈ O, c s = P.length) →
      AgreeOn (Prod.fst ⁻¹' O) A P.toSurface →
      AgreeOn (Prod.fst ⁻¹' O) W (P.comp N).toSurface := by
    intro O P hO hcO hA q hq
    obtain ⟨δ, hδ, hl, hr⟩ := P.exists_agreeOn_comp N
    have hc' : c q.1 = P.length := hcO _ hq
    rcases lt_or_ge q.2.1 (P.length + min δ η) with h | h
    · exact (((hWA.mono (inter_subset_left.trans inter_subset_left)).trans
        (hA.mono (inter_subset_left.trans inter_subset_right))).trans
        (hl.mono inter_subset_right).symm) q
        ⟨⟨show q.2.1 < c q.1 + η by linarith [min_le_right δ η], hq⟩,
          show q.2.1 < P.length + δ by linarith [min_le_left δ η]⟩
    · have hm := lt_min hδ hη
      have e₁ := hWB q (show c q.1 - η < q.2.1 by linarith)
      have e₂ := hr q (show P.length - δ < q.2.1 by linarith)
      obtain ⟨e₃, e₄⟩ := N.toSurface.frame_unshear_eq_translate hc'
      have hd : deriv c q.1 = 0 :=
        (EventuallyEq.deriv_eq (f := fun _ ↦ P.length) (eventuallyEq_of_mem (hO.mem_nhds hq)
          fun s hs ↦ hcO s hs)).trans (deriv_const _ _)
      refine ⟨(e₁.1.trans (hB q).1).trans (e₃.trans e₂.1.symm), ?_⟩
      rw [e₁.2, (hB q).2, shearFrame_eq_frame _ (Or.inr hd), e₄, e₂.2]
  obtain ⟨D, hD⟩ := hc.exists_le
  obtain ⟨R, hR⟩ := hμR
  refine ⟨⟨W, fun C hC ↦ ?_, ?_, ?_, ?_, ?_⟩, hWA, fun q hq ↦
    ⟨(hWB q hq).1.trans (hB q).1, (hWB q hq).2.trans (hB q).2⟩⟩
  · have hsh : Continuous (fun q : SurfaceSpace ↦ (q.1, (q.2.1 + c q.1, q.2.2))) := by fun_prop
    have hpl : Continuous (fun x : ℝ × ℝ ↦ (x.1, x.2 - c x.1)) := by fun_prop
    have hBc : B.carrier ∩ heightTime ⁻¹' C = (fun q : SurfaceSpace ↦ (q.1, (q.2.1 + c q.1, q.2.2)))
        '' (N.toSurface.carrier ∩ heightTime ⁻¹' ((fun x : ℝ × ℝ ↦ (x.1, x.2 - c x.1)) '' C)) := by
      ext q
      constructor
      · rintro ⟨hq, hqC⟩
        exact ⟨unshear c q, ⟨(hB q).1.1 hq, _, hqC, rfl⟩, by simp [unshear]⟩
      · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
        refine ⟨(hB _).1.2 (by simpa [unshear] using hr), ?_⟩
        have : heightTime (r.1, (r.2.1 + c r.1, r.2.2)) = x := by
          simp only [heightTime, Prod.ext_iff] at hxr ⊢
          exact ⟨hxr.1.symm, by rw [← hxr.1]; linarith [hxr.2]⟩
        rwa [mem_preimage, this]
    have he : W.carrier ∩ heightTime ⁻¹' C =
        (A.carrier ∩ heightTime ⁻¹' C ∩ {q | q.2.1 ≤ c q.1}) ∪
          (B.carrier ∩ heightTime ⁻¹' C ∩ {q | c q.1 ≤ q.2.1}) := by
      ext q
      constructor
      · rintro ⟨hq, hqC⟩
        rcases le_or_gt q.2.1 (c q.1) with h | h
        · exact .inl ⟨⟨(hWA q (show q.2.1 < c q.1 + η by linarith)).1.1 hq, hqC⟩, h⟩
        · exact .inr ⟨⟨(hWB q (show c q.1 - η < q.2.1 by linarith)).1.1 hq, hqC⟩, h.le⟩
      · rintro (⟨⟨hq, hqC⟩, (h : q.2.1 ≤ c q.1)⟩ | ⟨⟨hq, hqC⟩, (h : c q.1 ≤ q.2.1)⟩)
        · exact ⟨(hWA q (show q.2.1 < c q.1 + η by linarith)).1.2 hq, hqC⟩
        · exact ⟨(hWB q (show c q.1 - η < q.2.1 by linarith)).1.2 hq, hqC⟩
    rw [he, hBc]
    exact ((S.isCompact_inter C hC).inter_right
      (isClosed_le (continuous_fst.comp continuous_snd) (hcc.comp continuous_fst))).union
      (((N.isCompact_inter (hC.image hpl)).image hsh).inter_right
        (isClosed_le (hcc.comp continuous_fst) (continuous_fst.comp continuous_snd)))
  · obtain ⟨a, ha⟩ := S.exists_bottom
    exact ⟨min (-K) a, hend (O := Iio (min (-K) a)) isOpen_Iio
      (fun s (hs : s < min (-K) a) ↦ hKl s (hs.le.trans (min_le_left _ _)))
      (ha.mono fun q (hq : q.1 < min (-K) a) ↦ hq.trans_le (min_le_right _ _))⟩
  · obtain ⟨b, hb⟩ := S.exists_top
    exact ⟨max K b, hend (O := Ioi (max K b)) isOpen_Ioi
      (fun s (hs : max K b < s) ↦ hKr s ((le_max_left _ _).trans hs.le))
      (hb.mono fun q (hq : max K b < q.1) ↦ (le_max_right _ _).trans_lt hq)⟩
  · obtain ⟨δ, hδ, h⟩ := S.exists_left
    exact ⟨min δ η, lt_min hδ hη,
      (hWA.mono fun q (hq : q.2.1 < min δ η) ↦ show q.2.1 < c q.1 + η by
        linarith [hc.nonneg q.1, min_le_right δ η]).trans
      (h.mono fun q (hq : q.2.1 < min δ η) ↦ hq.trans_le (min_le_left _ _))⟩
  · obtain ⟨δ, hδ, -, hZ⟩ := N.exists_collar
    refine ⟨D + max (max R N.length) 0, fun q (hq : _ < q.2.1) ↦ ?_⟩
    have h₁ : max (max R N.length) 0 < q.2.1 - c q.1 := by linarith [hD q.1]
    have e := hWB q (show c q.1 - η < q.2.1 by linarith [le_max_right (max R N.length) 0])
    have e' := hZ (unshear c q) (show N.length - δ < q.2.1 - c q.1 by
      linarith [le_max_right R N.length, le_max_left (max R N.length) 0])
    refine ⟨(e.1.trans (hB q).1).trans e'.1, ?_⟩
    rw [e.2, (hB q).2, shearFrame_eq_frame _ (Or.inl (hR _ (by
      linarith [le_max_left R N.length, le_max_left (max R N.length) 0]))), e'.2]
    rfl

/-- Right whiskerings exist. -/
theorem exists_isWhiskerRight (S : FramedTwoBordism M M') (N : FramedBordism Y Z) :
    ∃ U, IsWhiskerRight S N U := by
  obtain ⟨μ, η₁, hη₁, hμ, hμ0, hμR, htan⟩ := N.exists_switch
  obtain ⟨δ, hδ, hN, -⟩ := N.exists_collar
  obtain ⟨η₂, B, D, hη₂, hB, hD, hD', hp⟩ := S.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkl, hkr⟩ :=
    exists_plateau_profile M.length_nonneg M'.length_nonneg hB hD hD'
  set η := min η₁ (min δ η₂)
  have hη : 0 < η := lt_min hη₁ (lt_min hδ hη₂)
  have hS : AgreeOn (rightOfCurve fun s ↦ k s - η) S.toSurface Y.sheet :=
    (hp B le_rfl k (fun s hs ↦ (hkm s hs).ge) hkl hkr).mono
      fun q (hq : k q.1 - η < q.2.1) ↦ show k q.1 - η₂ < q.2.1 by
        linarith [(min_le_right η₁ (min δ η₂)).trans (min_le_right δ η₂)]
  have hμ0' : ∀ r < η, μ r = 0 := fun r hr ↦ hμ0 r (hr.trans_le (min_le_left _ _))
  obtain ⟨U, hl, hr⟩ := S.exists_isWhiskerRight_of_profile N hη hk hμ hμ0' ⟨_, hμR⟩ htan hS
    (hN.mono fun q (hq : q.2.1 < η) ↦
      hq.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  exact ⟨U, k, μ, η, hη, hk, hμ, hμ0', hS, hl, hr⟩

end FramedTwoBordism

end CobordismLow
