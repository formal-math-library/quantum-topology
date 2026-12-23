/-
Odd parts pass from the children of a sheet to the piece.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Extend
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Parent
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.SaddleFlow
import Canon.KnotFloer.Proofs.Fibred.TwoPartsUnion

/-!
# Transfers from a cut to the piece

A flow extended over the slab of a sheet is a transfer from the flow of the cut: the extended
states are those avoiding the middle fibres, and no non-negative domain leads out of them.  With
fingers made and the width made small every flow of a cut along a sheet with reaching rim so has
a transfer to one of the piece, through a slab flow; so two odd parts of a child give two of the
piece.

## Main results

* `FarFloer.FibredDetection.isTransfer_extendedState`
* `FarFloer.FibredDetection.exists_slabTransfer_fingers`, `exists_slabTransfer`
* `FarFloer.FibredDetection.hasTwoParts_of_child`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **The extension over a slab is a transfer.** -/
theorem isTransfer_extendedState {h s h₀ s₀ : N → ℝ} {F : SideFlow o h s}
    {F₀ : SideFlow o h₀ s₀} {S : Set N} {m : ℕ} {lo hi : SideFlow.SlabIndex F₀.size m ≃ Fin F.size}
    (hE : F.IsSlabExtension F₀ S lo hi) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hh₀ : Chartwise.IsCompactSide h₀)
    (hs₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s₀) : IsTransfer F₀ F (F.extendedState F₀ lo hi) := by
  obtain ⟨φ, hφ⟩ := exists_isFlowOf F.contMDiff_field
  refine ⟨fun y hy => hE.isState_extendedState hh₀ hs₀ hφ hy, fun y hy z hz he => ?_,
    fun x y' hx hy' ⟨D, hD, hnn, q, hq, hne⟩ => ?_⟩
  · have hkey : ∀ {x : Set N}, F₀.IsState x →
        F.extendedState F₀ lo hi x ∩ {q | 0 ≤ h₀ q} = x := fun {x} hx => by
      refine Subset.antisymm ?_ fun q hq =>
        ⟨Or.inl hq, (pos_of_mem_isState F₀ hx hq).le⟩
      rintro q ⟨hq | hq, hq₀⟩
      · exact hq
      · obtain ⟨z, hz | hz⟩ := mem_iUnion.1 hq
        · exact absurd hz.1 (hE.off_cut z q hq₀).1
        · exact absurd hz.2 (hE.off_cut z q hq₀).2.1
    rw [← hkey hy, he, hkey hz]
  have hxs := hE.isState_extendedState hh₀ hs₀ hφ hx
  have hav := hE.disjoint_extendedState_middle hh₀ hs₀ hφ hx
  have hfin : ∀ y₀, F₀.IsState y₀ → (∀ q ∈ F.regular ∩ S, D q = 0) →
      (F.IsDomain (F.extendedState F₀ lo hi x) (F.extendedState F₀ lo hi y₀) D ∨
        F.IsDomain (F.extendedState F₀ lo hi y₀) (F.extendedState F₀ lo hi x) D) →
      IsLinked F₀ x y₀ := fun y₀ hy₀ hsheet hD => by
    by_contra hl
    have hiso : ∀ E : N → ℤ, (F₀.IsDomain x y₀ E ∨ F₀.IsDomain y₀ x E) →
        (∀ q ∈ F₀.regular, 0 ≤ E q) → ∀ q ∈ F₀.regular, E q = 0 := fun E hE' hE'' r hr =>
      by_contra fun h => hl ⟨E, hE', hE'', r, hr, h⟩
    rcases hD with hD | hD
    · exact hne (hE.eq_zero_of_isDomain hh₀ hs₀ hφ hh hs hx hy₀ hD hnn hsheet
        (fun E hE' => hiso E (Or.inl hE')) q hq)
    · exact hne (hE.eq_zero_of_isDomain hh₀ hs₀ hφ hh hs hy₀ hx hD hnn hsheet
        (fun E hE' => hiso E (Or.inr hE')) q hq)
  rcases hD with hD | hD
  · obtain ⟨hsheet, havoid⟩ := hE.pattern _ _ D hxs hy' hD hnn (Or.inl hav)
    obtain ⟨y₀, hy₀, rfl⟩ := hE.exists_eq_extendedState hh₀ hs₀ hφ hy' fun z => (havoid z).2
    exact ⟨y₀, hy₀, rfl, hfin y₀ hy₀ hsheet (Or.inl hD)⟩
  · obtain ⟨hsheet, havoid⟩ := hE.pattern _ _ D hy' hxs hD hnn (Or.inr hav)
    obtain ⟨y₀, hy₀, rfl⟩ := hE.exists_eq_extendedState hh₀ hs₀ hφ hy' fun z => (havoid z).1
    exact ⟨y₀, hy₀, rfl, hfin y₀ hy₀ hsheet (Or.inr hD)⟩

/-- Every flow of a thin cut along a sheet whose sign is exact next to the rim extends over the
slab. -/
theorem exists_slabExtension_forall {Q : Piece N} {φ : N → ℂ} {S : ℝ → N → ℝ}
    (T : SheetTube Q.height φ) (hφ : Q.IsSheet φ) (hS : Q.IsFingerFamily φ S)
    (hinv : ∀ᶠ y in 𝓝ˢ (Q.rim φ), rateAlong T.field (S 1) y = 0)
    (G : SheetFlow o Q.height (S 1) φ)
    (hexact : ∀ᶠ y in 𝓝ˢ (Q.rim φ), φ y = 1 → rateAlong G.field Q.height y = -(S 1 y))
    (hG : G.HasVanishingPattern) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
      ∀ F₀ : SideFlow o (Q.cutHeight φ δ)
          fun x => Piece.cutGauge φ x * S 1 x - Q.height x * (φ x).im,
        ∃ (F : SideFlow o Q.height (S 1))
          (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (c : ℝ),
          F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧ F.IsSlabReading G lo hi c := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) :=
    hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨χ, hside, him, T', B, -, -, -, -, hB, hzone, hheight⟩ :=
    G.exists_betweenData hs Q.isCompactSide.regular (hS.transverse 1) T hinv hexact
  obtain ⟨e, he, hext⟩ := hB.exists_slabExtension Q.isCompactSide (hS.transverse 1)
    hzone hheight (hG.ofMap hside him) fun r hr hr4 hw hz => by
      obtain ⟨up, dn, -, hgate⟩ := hB.exists_gatedBand G hφ hs hside him hr hr4 hw hz
      exact ⟨up, dn, hgate⟩
  refine ⟨e, he, fun δ hδ hadm F₀ => ?_⟩
  have hh₀ : Chartwise.IsCompactSide fun x => Complex.normSq (φ x - 1) * Q.height x - δ :=
    (hadm.2 δ ⟨hadm.1, le_rfl⟩).1
  obtain ⟨hχ₀, hpos, hzero, hsign, hedge, hrate⟩ :=
    SideFlow.cut_congr_map Q.isCompactSide.contMDiff hside hδ.1 F₀ hh₀ B.contMDiff_map
  obtain ⟨F, lo, hi, c, hE, hR⟩ := hext δ hδ hχ₀ (F₀.ofEdge hpos hzero hsign hedge hrate)
  have hsheet : {x | 0 ≤ Q.height x ∧ χ x = 1} = Q.sheet φ := ext fun x =>
    and_congr_right fun hx => by rw [hside x hx]
  exact ⟨F, lo, hi, c, hsheet ▸ hE.of_ofEdge, hR.of_ofMap⟩

variable [PreconnectedSpace N] {P : Piece N} {φ : N → ℂ} {ε : ℝ}

/-- A narrower cut carries the flows of a cut of admissible width. -/
theorem carries_of_mem (hε : P.IsAdmissibleWidth φ ε) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 ε) :
    Carries o (P.cutHeight φ ε) (P.cutSign φ) (P.cutHeight φ δ) (P.cutSign φ) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * ε + t * δ ∈ Ioc 0 ε := fun t ht => by
    constructor
    · rcases ht.1.eq_or_lt with rfl | h
      · simpa using hε.1
      · nlinarith [mul_pos h hδ.1, mul_nonneg (sub_nonneg.2 ht.2) hε.1.le]
    · nlinarith [mul_le_mul_of_nonneg_left hδ.2 ht.1]
  have hw : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × N => (1 - p.1) * ε + p.1 * δ :=
    ((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
      (contMDiff_fst.mul contMDiff_const)
  simpa using carries_of_family (o := o)
    (H := fun t => P.cutHeight φ ((1 - t) * ε + t * δ)) (S := fun _ => P.cutSign φ)
    ((((Piece.contMDiff_cutGauge hφ).comp contMDiff_snd).mul
      (P.isCompactSide.contMDiff.comp contMDiff_snd)).sub hw)
    ((Piece.contMDiff_cutSign hφ).comp contMDiff_snd)
    (fun t ht => (hε.2 _ (hmem t ht)).1) (fun t ht => (hε.2 _ (hmem t ht)).2)

/-- A narrower cut receives the flows of a cut of admissible width. -/
theorem transfers_of_mem (hε : P.IsAdmissibleWidth φ ε) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    {δ : ℝ} (hδ : δ ∈ Ioc 0 ε) :
    Transfers o (P.cutHeight φ ε) (P.cutSign φ) (P.cutHeight φ δ) (P.cutSign φ) :=
  (carries_of_mem hε hφ hδ).transfers

/-- For small widths the cut by the last sign of a finger family carries the flows of the cut by
the first. -/
theorem exists_width_carries {S : ℝ → N → ℝ} (hS : P.IsFingerFamily φ S) (hφ : P.IsSheet φ) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, Chartwise.IsCompactSide (P.cutHeight φ δ) →
      Carries o (P.cutHeight φ δ)
        (fun x => Piece.cutGauge φ x * S 0 x - P.height x * (φ x).im) (P.cutHeight φ δ)
        (fun x => Piece.cutGauge φ x * S 1 x - P.height x * (φ x).im) := by
  obtain ⟨e, he, hw⟩ := hS.exists_width hφ
  refine ⟨e, he, fun δ hδ hc => ?_⟩
  exact carries_of_family (H := fun _ => P.cutHeight φ δ)
    (S := fun t x => Piece.cutGauge φ x * S t x - P.height x * (φ x).im)
    ((Piece.contMDiff_cutHeight hφ.contMDiff δ).comp contMDiff_snd)
    ((((Piece.contMDiff_cutGauge hφ.contMDiff).comp contMDiff_snd).mul hS.contMDiff).sub
      ((P.isCompactSide.contMDiff.mul hφ.contMDiff_im).comp contMDiff_snd))
    (fun _ _ => hc) (fun t ht => hw δ hδ t ht)

/-- The piece receives the flows of the end of a finger family of its sign. -/
theorem transfers_back {T : ℝ → N → ℝ} (hT : P.IsFingerFamily φ T) (h0 : T 0 = P.sign) :
    Transfers o P.height (T 1) P.height P.sign := by
  simpa [h0] using transfers_of_family (o := o) (H := fun _ => P.height) (S := fun t => T (1 - t))
    (P.isCompactSide.contMDiff.comp contMDiff_snd)
    (hT.contMDiff.comp (((contMDiff_const (c := (1 : ℝ))).sub contMDiff_fst).prodMk contMDiff_snd))
    (fun _ _ => P.isCompactSide) (fun t _ => hT.transverse (1 - t))

/-- **The slab transfer of a cut, with its fingers.** Along a sheet with reaching rim every flow
of a cut of admissible width has a transfer to a flow of a thin cut with as many zeros that
extends over the slab of the sheet, for a sheet flow with vanishing pattern, to a flow whose sign
is the end of a finger family of the sign of the piece. -/
theorem exists_slabTransfer_fingers (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hr : P.HasReachingRim φ) (hε : P.IsAdmissibleWidth φ ε)
    (F₁ : SideFlow o (P.cutHeight φ ε) (P.cutSign φ)) :
    ∃ (Q : Piece N) (S : ℝ → N → ℝ) (δ : ℝ) (G : SheetFlow o Q.height (S 1) φ)
      (F : SideFlow o Q.height (S 1))
      (F₀ : SideFlow o (Q.cutHeight φ δ)
        fun x => Piece.cutGauge φ x * S 1 x - Q.height x * (φ x).im)
      (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (c : ℝ) (f : Set N → Set N)
      (U : ℝ → N → ℝ),
      Q.height = P.height ∧ Q.IsSheet φ ∧ Q.IsFingerFamily φ S ∧ Q.IsAdmissibleWidth φ δ ∧
        G.HasVanishingPattern ∧ F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧
        F.IsSlabReading G lo hi c ∧ IsTransfer F₁ F₀ f ∧ F₀.size = F₁.size ∧
        P.IsFingerFamily φ U ∧ U 0 = P.sign ∧ U 1 = S 1 := by
  obtain ⟨S, hS, h0, hend, G, hG⟩ := hφ.exists_vanishingPattern o hm hr
  obtain ⟨Q₁, k, hk, hh₁, hf₁, hs₁, hφ₁, -, T₁, hT₁, hT₁0, hT₁1⟩ := hS.exists_piece hend hφ
  obtain ⟨Q, v, hh₂, hf₂, hsgn, ⟨k', hk', hnear⟩, hφ₂, ⟨S₂, hS₂, hS₂0, hS₂1⟩, hv, hvS, hvR⟩ :=
    hφ₁.exists_straight
  have hh : Q.height = P.height := hh₂.trans hh₁
  have hS₂' : P.IsFingerFamily φ S₂ := hS₂.congr_height hh₁
  obtain ⟨T, hT, hT0, hT1⟩ := hT₁.exists_trans hS₂' (hT₁1.trans hS₂0.symm)
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : SheetFlow o Q.height (S 1) φ, G₀.HasVanishingPattern := by
    rw [hh]
    exact ⟨G, hG⟩
  obtain ⟨G', -, -, hG'⟩ := G₀.exists_ofSign (s' := Q.sign) Q.isCompactSide.contMDiff.continuous
    hφ.contMDiff.continuous hend.contMDiff Q.contMDiff_sign.continuous
    (fun x _ _ => by
      rw [(hsgn x).1, (hsgn x).2, hs₁]
      exact ⟨mul_pos_iff_of_pos_left hk, mul_eq_zero.trans (or_iff_right hk.ne')⟩)
    (mul_pos hk' hk) fun x _ _ hz => (hnear x (by simp [hs₁, hz])).mono fun y hy => by
      simp only [hy, hs₁, mul_assoc]
  have hsheet : Q.sheet φ = Q₁.sheet φ := by simp [Piece.sheet, hh₂]
  have hrim : Q.rim φ = Q₁.rim φ := by simp [Piece.rim, hh₂]
  obtain ⟨W, rfl⟩ := exists_sheetTube Q.isCompactSide.contMDiff hφ₂.contMDiff hφ₂.norm_eq_one hv
    (by rw [hh₂]; exact hvS) (by simp only [hh₂]; exact hvR.mono fun x hx => hx.1)
  obtain ⟨S', hS', hS'0, -, hinv, hexact, G'', hG''e, -, hpat⟩ :=
    G'.exists_exactSign hφ₂ W (by rw [hrim]; exact hvR.mono fun x hx => hx.2)
  obtain ⟨e₁, he₁, hext⟩ := exists_slabExtension_forall W hφ₂ hS' hinv G''
    (hG''e.symm ▸ hexact) (hpat (hG' hG₀))
  obtain ⟨e₂, he₂, hwidth⟩ := exists_width_carries (o := o) hS' hφ₂
  obtain ⟨η, hη, hTη⟩ := exists_width_carries (o := o) hT hφ
  obtain ⟨δ, hd, hQd⟩ :=
    hφ₂.exists_isAdmissibleWidth (lt_min (lt_min (lt_min he₁ he₂) hη) hε.1)
  simp only [le_min_iff] at hd
  obtain ⟨⟨⟨hd₁, hd₂⟩, hdη⟩, hdε⟩ := hd
  have hδε : δ ∈ Ioc 0 ε := ⟨hQd.1, hdε⟩
  have hheight : Q.cutHeight φ δ = P.cutHeight φ δ := by
    funext x
    simp [Piece.cutHeight, hh]
  have htrans : Carries o (P.cutHeight φ ε) (P.cutSign φ) (Q.cutHeight φ δ)
      fun x => Piece.cutGauge φ x * S' 1 x - Q.height x * (φ x).im := by
    have h₁ := carries_of_mem (o := o) hε hφ.contMDiff hδε
    have h₂ := hTη δ ⟨hQd.1, hdη⟩ (hε.2 δ hδε).1
    rw [hT0.trans (hT₁0.trans h0)] at h₂
    have h₃ := hwidth δ ⟨hQd.1, hd₂⟩ (hQd.2 δ ⟨hQd.1, le_rfl⟩).1
    rw [hS'0, hheight, hh] at h₃
    rw [hT1.trans hS₂1] at h₂
    rw [hheight, hh]
    exact h₁.trans (h₂.trans h₃)
  obtain ⟨F₀, f, hf₀, hsize⟩ := htrans F₁
  obtain ⟨F, lo, hi, c, hE, hR⟩ := hext δ ⟨hQd.1, hd₁⟩ hQd F₀
  obtain ⟨U, hU, hU0, hU1⟩ := hT.exists_trans (hS'.congr_height hh)
    ((hT1.trans hS₂1).trans hS'0.symm)
  exact ⟨Q, S', δ, G'', F, F₀, lo, hi, c, f, U, hh, hφ₂, hS', hQd, hpat (hG' hG₀), hE, hR, hf₀,
    hsize, hU, hU0.trans (hT0.trans (hT₁0.trans h0)), hU1⟩

/-- **The slab transfer of a cut.** The flows at the end of the fingers pass back to the piece. -/
theorem exists_slabTransfer (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ)
    (hε : P.IsAdmissibleWidth φ ε)
    (F₁ : SideFlow o (P.cutHeight φ ε) (P.cutSign φ)) :
    ∃ (Q : Piece N) (S : ℝ → N → ℝ) (δ : ℝ) (G : SheetFlow o Q.height (S 1) φ)
      (F : SideFlow o Q.height (S 1))
      (F₀ : SideFlow o (Q.cutHeight φ δ)
        fun x => Piece.cutGauge φ x * S 1 x - Q.height x * (φ x).im)
      (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (c : ℝ) (f : Set N → Set N),
      Q.height = P.height ∧ Q.IsSheet φ ∧ Q.IsFingerFamily φ S ∧ Q.IsAdmissibleWidth φ δ ∧
        G.HasVanishingPattern ∧ F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧
        F.IsSlabReading G lo hi c ∧ IsTransfer F₁ F₀ f ∧
        Transfers o Q.height (S 1) P.height P.sign := by
  obtain ⟨Q, S, δ, G, F, F₀, lo, hi, c, f, U, hh, hQφ, hS, hQd, hG, hE, hR, hf₀, -, hU, hU0,
    hU1⟩ :=
    exists_slabTransfer_fingers hφ hm hr hε F₁
  have h := transfers_back (o := o) hU hU0
  rw [hU1, ← hh] at h
  exact ⟨Q, S, δ, G, F, F₀, lo, hi, c, f, hh, hQφ, hS, hQd, hG, hE, hR, hf₀, by rw [← hh]; exact h⟩

/-- **The piece receives the flows of its cut.** -/
theorem transfers_cut_parent (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hr : P.HasReachingRim φ)
    (hε : P.IsAdmissibleWidth φ ε) :
    Transfers o (P.cutHeight φ ε) (P.cutSign φ) P.height P.sign := fun F₁ => by
  obtain ⟨Q, S, δ, G, F, F₀, lo, hi, c, f, -, hQφ, hS, hδ, -, hE, -, hf₀, hback⟩ :=
    exists_slabTransfer hφ hm hr hε F₁
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) :=
    hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hext := isTransfer_extendedState hE Q.isCompactSide hs (hδ.2 δ ⟨hδ.1, le_rfl⟩).1
    (((Piece.contMDiff_cutGauge hQφ.contMDiff).mul hs).sub
      (Q.isCompactSide.contMDiff.mul hQφ.contMDiff_im))
  obtain ⟨F', g, hg⟩ := hback F
  exact ⟨F', _, hg.comp (hext.comp hf₀)⟩

/-- **Two odd parts of a child give two of the piece.** -/
theorem hasTwoParts_of_child {P' : Piece N} (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hr : P.HasReachingRim φ) (hP' : P.IsChildOfWidth φ ε P')
    (H : ∀ P'', P.IsChildOfWidth φ ε P'' → HasIsolatedFlow o P''.height P''.sign)
    (h : HasTwoParts o P'.height P'.sign) : HasTwoParts o P.height P.sign :=
  ((transfers_child_cut hφ hP' H).trans (transfers_cut_parent hφ hm hr hP'.1)).hasTwoParts h

end FarFloer.FibredDetection
