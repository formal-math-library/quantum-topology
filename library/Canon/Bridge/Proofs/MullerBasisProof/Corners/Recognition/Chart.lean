/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.DetourDisc
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Margin
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.RingMap

/-!
# An arc homotopic to a path around a fan is a corner curve

Let a simple arc between two boundary points be homotopic with fixed ends to a path around the
fan of a cusp on the boundary, the ends being in their order if they lie on one side.  The arc
and the detour through the depth of the cusp bound a disc; with the small half-disc at the cusp
and a margin beyond the arc it makes a chart at the cusp in which the arc is the standard curve.

## Main statements

* `Surface.IdealRealization.isCornerCurveAt_of_ordered`: the chart.
-/

open scoped Manifold Topology unitInterval
open Set Metric Skein Skein.MullerBasisProof Canon

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {c r A B A' B' : ℝ} {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F}
  {k : ℕ → Fin 3} {ψ : EuclideanHalfSpace 2 → IdealRealization side}
  {γ : ℝ → IdealRealization side} {G : ℂ → IdealRealization side}

omit [Finite F] [Nonempty F] hs in
/-- Two numbers beyond the ends, in their order where the sides are one. -/
private theorem exists_beyond (hA : A ∈ Ioo (0 : ℝ) 1) (hB : B ∈ Ioo (0 : ℝ) 1) {P : Prop}
    (hAB : P → A < B) :
    ∃ A' B', A < A' ∧ A' < 1 ∧ 0 < B' ∧ B' < B ∧ (P → A' < B') := by
  by_cases hP : P
  · have h := hAB hP
    exact ⟨(2 * A + B) / 3, (A + 2 * B) / 3, by linarith, by linarith [hB.2],
      by linarith [hA.1, hB.1], by linarith, fun _ => by linarith⟩
  · exact ⟨(A + 1) / 2, B / 2, by linarith [hA.2], by linarith [hA.2], by linarith [hB.1],
      by linarith [hB.1], fun h => absurd h hP⟩

section Pieces

variable (h : IsBoundaryFan hs.out c₀ n a k) (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c)
  (hc' : c ≤ 1 / 16) (hr : 0 < r) (hr' : r ≤ c / 2) (hA : A ∈ Ioo r 1) (hB : B ∈ Ioo 0 (1 - r))
  (hAA' : A < A') (hA' : A' < 1) (hB' : 0 < B') (hBB' : B' < B)
  (hsep : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A' < B')
  (hG : IsDetourDisc ψ c r (a 0) (k 0) A (a (n - 1)) (k (n - 1) + 2) B γ G)
  (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
    (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
  (h0 : γ 0 = sidePt side (a 0) (k 0) A) (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)

include h hψ hc hc' hr hr' hA hB hAA' hA' hB' hBB' hsep hG hγb h0 h1 in
/-- The sides beyond the ends of the arc are outside the disc. -/
private theorem tail_notMem {x : IdealRealization side}
    (hx : x ∈ endParts side a k n (Ioc A A') (Ico B' B)) : x ∉ G '' closedBall 0 1 := fun hD => by
  have hb : x ∈ (𝓡∂ 2).boundary (IdealRealization side) := by
    rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact sidePt_mem_boundary h.first
        ⟨by linarith [hu.1, hA.1], hu.2.trans_lt hA'⟩
    · exact sidePt_mem_boundary h.last ⟨hB'.trans_le hu.1, by linarith [hu.2, hB.2]⟩
  have hx' := hG.inter_boundary_subset h hψ hc hc' hr hr' hA hB hγb h0 h1 ⟨hD, hb⟩
  refine disjoint_left.1 (disjoint_endParts h hsep ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hx hx'
  · exact fun u hu => ⟨by linarith [hu.1, hA.1], hu.2.trans_lt hA'⟩
  · exact fun u hu => ⟨hr.trans_le hu.1, by linarith [hu.2, hA.2]⟩
  · exact fun u hu => ⟨hB'.trans_le hu.1, by linarith [hu.2, hB.2]⟩
  · exact fun u hu => ⟨hB.1.trans_le hu.1, by linarith [hu.2]⟩
  · rintro u (hu | hu)
    exacts [hu.2, hu.2.trans hAA'.le]
  · rintro u (hu | hu)
    exacts [hu.1, hBB'.le.trans hu.1]
  · exact disjoint_left.2 fun u hu hu' => absurd hu'.2 (not_le.2 hu.1)
  · exact disjoint_left.2 fun u hu hu' => absurd hu'.1 (not_le.2 hu.2)

include h hψ hc hc' hr hr' hA hB hAA' hA' hB' hBB' hsep in
/-- The sides beyond the ends of the arc are outside the small half-disc. -/
private theorem tail_ne {x : IdealRealization side}
    (hx : x ∈ endParts side a k n (Ioc A A') (Ico B' B)) {z : ℂ} (hz : z ∈ innerPiece)
    (hz0 : z.re = 0) : innerMap ψ c r z ≠ x := fun e => by
  obtain ⟨u, ⟨hu0, hu1⟩, -, hcase⟩ := innerMap_axis h hψ hc hr hr' hc' hz hz0
  have hx' : x ∈ endParts side a k n (Ioc 0 r) (Ico (1 - r) 1) := by
    rw [← e]
    rcases hcase with hc₁ | hc₁
    · exact Or.inl ⟨u, ⟨hu0, hu1⟩, hc₁.symm⟩
    · exact Or.inr ⟨1 - u, ⟨by linarith, by linarith⟩, hc₁.symm⟩
  refine disjoint_left.1 (disjoint_endParts h hsep ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hx hx'
  · exact fun v hv => ⟨by linarith [hv.1, hA.1], hv.2.trans_lt hA'⟩
  · exact fun v hv => ⟨hv.1, by linarith [hv.2, hA.1, hA.2]⟩
  · exact fun v hv => ⟨hB'.trans_le hv.1, by linarith [hv.2, hB.2]⟩
  · exact fun v hv => ⟨by linarith [hv.1, hB.1, hB.2], hv.2⟩
  · rintro v (hv | hv)
    exacts [hv.2, hv.2.trans (hA.1.trans hAA').le]
  · rintro v (hv | hv)
    exacts [hv.1, (show B' ≤ v by linarith [hv.1, hB.2])]
  · exact disjoint_left.2 fun v hv hv' => absurd hv'.2 (not_le.2 (hA.1.trans hv.1))
  · exact disjoint_left.2 fun v hv hv' =>
      absurd hv'.1 (not_le.2 (by linarith [hv.2, hB.2]))

include h hψ hc hc' hr hr' hA hB hA' hB' hG in
/-- Near a point of a side beyond or at an end of the arc the boundary runs on the sides beyond
the ends or in the disc. -/
private theorem boundary_near {p : ℝ → IdealRealization side}
    (hp : endParts side a k n (Icc A A') (Icc B' B) ⊆
      p '' {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 ≤ |t|})
    {x : IdealRealization side} (hx : x ∈ endParts side a k n (Ico A A') (Ioc B' B)) :
    p '' {t | t ∈ Icc (-3 : ℝ) 3 ∧ 1 ≤ |t|} ∪ G '' closedBall 0 1 ∈
      𝓝[(𝓡∂ 2).boundary (IdealRealization side)] x := by
  have hrun : endParts side a k n (Icc r A) (Icc B (1 - r)) ⊆ G '' closedBall 0 1 := by
    rw [← image_fanDetour_runs h hψ hc hc' hr hr' hA hB]
    exact (image_mono fun t ht => ht.1).trans (subset_union_right.trans hG.rim_subset)
  rcases hx with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · refine Filter.mem_of_superset (image_sidePt_mem_nhdsWithin_boundary h.first (a := r) (b := A')
      ⟨hA.1.trans_le hv.1, hv.2⟩ hr.le hA'.le) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt u A with h' | h'
    · exact Or.inr (hrun (Or.inl (mem_image_of_mem _ ⟨hu.1.le, h'⟩)))
    · exact Or.inl (hp (Or.inl (mem_image_of_mem _ ⟨h'.le, hu.2.le⟩)))
  · refine Filter.mem_of_superset (image_sidePt_mem_nhdsWithin_boundary h.last (a := B')
      (b := 1 - r) ⟨hv.1, hv.2.trans_lt hB.2⟩ hB'.le (by linarith)) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_or_gt B u with h' | h'
    · exact Or.inr (hrun (Or.inr (mem_image_of_mem _ ⟨h', hu.2.le⟩)))
    · exact Or.inl (hp (Or.inr (mem_image_of_mem _ ⟨hu.1.le, h'.le⟩)))

end Pieces

omit [Finite F] [Nonempty F] hs in
private theorem mem_ringPiece_of_parabola {z : ℂ} (hz : z ∈ rectParabola) :
    z ∈ ringPiece ∧ z.im ∈ Icc (-1 : ℝ) 1 := by
  have h2 := abs_le.1 hz.2
  have hre : 0 ≤ z.re := by nlinarith [hz.1]
  exact ⟨⟨hre, le_trans (by norm_num) (quarter_le_norm hre hz.1.ge), hz.1.le⟩, h2⟩

/-- **An arc homotopic to a path around a fan, with its ends in their order, is a corner
curve.** -/
theorem isCornerCurveAt_of_ordered (h : IsBoundaryFan hs.out c₀ n a k)
    (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (hA : A ∈ Ioo (0 : ℝ) 1) (hB : B ∈ Ioo (0 : ℝ) 1) (h0 : γ 0 = sidePt side (a 0) (k 0) A)
    (h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B)
    (hAB : (a 0, k 0) = (a (n - 1), k (n - 1) + 2) → A < B)
    {γ' : ℝ → IdealRealization side} (hγ' : IsFanPath side n a k γ')
    {g₀ g : C(I, IdealRealization side)} (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s)
    (hh : g₀.HomotopicRel g {0, 1}) : IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1) := by
  have : T2Space (IdealRealization side) := t2Space_of_sideLeTwo hs.out
  obtain ⟨A', B', hAA', hA'1, hB'0, hB'B, hsep⟩ := exists_beyond hA hB hAB
  -- the radius
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    (continuous_cuspRadius.comp_continuousOn hγ)
  obtain ⟨r, hr, hr', hrA, hrB, hrm⟩ :
      ∃ r, 0 < r ∧ r ≤ c / 2 ∧ r < A ∧ B < 1 - r ∧ r < cuspRadius side (γ s₀) := by
    set m := min (min (c / 2) (cuspRadius side (γ s₀))) (min A (1 - B))
    have hm : 0 < m :=
      lt_min (lt_min (by linarith) (cuspRadius_pos _)) (lt_min hA.1 (by linarith [hB.2]))
    have l1 : m ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have l2 : m ≤ cuspRadius side (γ s₀) := (min_le_left _ _).trans (min_le_right _ _)
    have l3 : m ≤ A := (min_le_right _ _).trans (min_le_left _ _)
    have l4 : m ≤ 1 - B := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨m / 2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hA₁ : A ∈ Ioo r 1 := ⟨hrA, hA.2⟩
  have hB₁ : B ∈ Ioo 0 (1 - r) := ⟨hB.1, hrB⟩
  obtain ⟨G, hG⟩ := exists_isDetourDisc h hψ hc hc' hr hr' hA₁ hB₁ hγi hγb
    (fun s hs' => hrm.trans_le (hmin hs')) h0 h1 hAB hγ' hg₀ hg hh
  obtain ⟨hqc, hqb, -⟩ := fanDetour_spec h hψ hc hc' hr hr' hA₁ hB₁
  obtain ⟨hq₀, -, hq₂⟩ := fanDetour_eq (A := A) (B := B) h hψ hc hc' hr hr'
  obtain ⟨p, hpc, hpi, hpb, hp₁, hptail, hptail', hpline⟩ := exists_sideExtension h hγ hγi hγb
    h0 h1 hA.1 hAA' hA'1 hB'0 hB'B hB.2 hsep
  have hhalf : ∀ t ∈ Icc (-1 : ℝ) 1, (t + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpimg : p '' Icc (-1) 1 = γ '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, hhalf t ht, (hp₁ t ht).symm⟩
    · rintro ⟨s, hs', rfl⟩
      refine ⟨2 * s - 1, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, ?_⟩
      rw [hp₁ _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
      congr 1
      ring
  have hsub13 : Icc (-1 : ℝ) 1 ⊆ Icc (-3) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
  -- the ring and the margin
  obtain ⟨f₁, hf₁, hf₁i, hf₁img, hf₁p, hf₁q, hf₁b⟩ := exists_ringMap hG.isDiscMap
    (hpc.mono hsub13) (hpi.mono hsub13) hqc hG.detour_injOn
    (by rw [hp₁ (-1) (by norm_num), hq₀ (-3) (by norm_num)]; norm_num [h0])
    (by rw [hp₁ 1 (by norm_num), hq₂ 3 (by norm_num)]; norm_num [h1])
    (fun s hs' t ht e => by
      rw [hp₁ s hs'] at e
      rcases hG.meet _ (hhalf s hs') t ht e with e' | e'
      · rw [show s = -1 by linarith]; norm_num
      · rw [show s = 1 by linarith]; norm_num)
    (by rw [hpimg]; exact hG.rim) (B := (𝓡∂ 2).boundary (IdealRealization side)) hG.interior
    (fun s hs' => (hpb s (hsub13 hs')).trans
      ⟨fun e => le_antisymm (abs_le.2 hs') e, fun e => e.ge⟩) hqb
  obtain ⟨f₂, hf₂, hf₂i, hf₂b, hf₂p, hf₂out, hf₂axis, N, hN, hNd, hN0, hf₂N⟩ :=
    exists_margin hG.isDiscMap hpc hpi (hpimg ▸ hG.rim ▸ subset_union_left)
      (fun t ht ht1 => tail_notMem h hψ hc hc' hr hr' hA₁ hB₁ hAA' hA'1 hB'0 hB'B hsep hG hγb
        h0 h1 (hptail (mem_image_of_mem p ⟨ht, ht1⟩)))
      hpb (fun t ht ht1 => boundary_near h hψ hc hc' hr hr' hA₁ hB₁ hA'1 hB'0 hG
        hptail' (hpline t ht ht1))
  obtain ⟨hemb, hspec⟩ := innerMap_spec hψ h.first hc hc' hr hr'
  have hNout : Disjoint N (innerMap ψ c r '' innerPiece) :=
    disjoint_image_innerMap h hψ hc hr hr' hc' hN hN0
      (by rw [hp₁ 0 (by norm_num)]; exact hG.arc_notMem h hψ hc hc' hr hr' (by norm_num))
      fun z hz e hzN => by
        obtain ⟨-, -, -, -, hmem⟩ := hG.circle_mem_rim h hψ hc hc' hr hr' hz e
        exact disjoint_left.1 hNd hzN (Or.inr (image_mono sphere_subset_closedBall hmem))
  have hcirc : ∀ z ∈ innerPiece, ‖z‖ = 1 / 8 → f₁ z = innerMap ψ c r z := fun z hz e => by
    obtain ⟨θ, hθ, hze, hval, -⟩ := hG.circle_mem_rim h hψ hc hc' hr hr' hz e
    rw [hval, hze, hf₁q θ hθ]
  have hinter : ∀ z, z ∈ ringPiece → z ∈ marginPiece → z ∈ rectParabola := fun z hz hz' => by
    have e : 4 * z.re = 1 - z.im ^ 2 := le_antisymm hz.2.2 hz'.2
    exact ⟨e, abs_le.2 ⟨by nlinarith [hz.1], by nlinarith [hz.1]⟩⟩
  -- the chart
  obtain ⟨ψ', hψ', hnear, himg⟩ := exists_isCornerChart_of_pieces
    (f₀ := innerMap ψ c r) hemb hf₁ hf₁i hf₂ hf₂i
    (fun z hz => (hcirc z hz.1 (le_antisymm hz.1.2.2 hz.2.2.1)).symm)
    (fun z hz => (hf₁p z (hinter z hz.1 hz.2)).trans (hf₂p z (hinter z hz.1 hz.2)).symm)
    (fun z hz w hw e => by
      have hn := hG.norm_eq h hψ hc hc' hr hr' hA₁ hB₁ hAB hz
        (by rw [e, ← hf₁img]; exact mem_image_of_mem f₁ hw)
      have hzr : z ∈ ringPiece := ⟨hz.2.1, hn.ge, by
        nlinarith [Complex.abs_re_le_norm z, le_abs_self z.re, Complex.abs_im_le_norm z,
          sq_abs z.im, abs_nonneg z.im]⟩
      exact hf₁i hzr hw ((hcirc z hz hn).trans e))
    (fun z hz w hw e => by
      by_cases hwp : w ∈ rectParabola
      · rw [hf₂p w hwp, hp₁ _ (mem_ringPiece_of_parabola hwp).2] at e
        exact hG.arc_notMem h hψ hc hc' hr hr' (hhalf _ (mem_ringPiece_of_parabola hwp).2)
          ⟨z, hz, e⟩
      by_cases hw0 : w.re = 0
      · obtain ⟨t, ⟨ht, ht1⟩, et⟩ := hf₂axis w hw hwp hw0
        rw [← et] at e
        have hzb : z.re = 0 :=
          (hspec z hz).1.1 (show innerMap ψ c r z ∈ _ from e ▸ (hpb t ht).2 ht1.le)
        exact tail_ne h hψ hc hc' hr hr' hA₁ hB₁ hAA' hA'1 hB'0 hB'B hsep
          (hptail (mem_image_of_mem p ⟨ht, ht1⟩)) hz hzb e
      · exact disjoint_left.1 hNout (hf₂N w hw hwp hw0) (e ▸ mem_image_of_mem _ hz))
    (fun z hz w hw e => by
      have hwp : w ∈ rectParabola := by_contra fun hwp => hf₂out w hw hwp (by
        rw [← e, ← hf₁img]
        exact mem_image_of_mem f₁ hz)
      exact hf₁i hz (mem_ringPiece_of_parabola hwp).1 (by rw [e, hf₁p w hwp, hf₂p w hwp]))
    (fun z hz => (hspec z hz).1) hf₁b hf₂b
  refine ⟨ψ', hψ', ?_, ?_⟩
  · have hev : ∀ᶠ x in 𝓝 (0 : EuclideanHalfSpace 2), ‖clampCoord x‖ < 1 / 8 :=
      continuous_clampCoord.norm.continuousAt.eventually_lt continuousAt_const
        (by rw [(clampCoord_eq_zero_iff 0).2 rfl, norm_zero]; norm_num)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
    have hz : clampCoord x ∈ innerPiece :=
      ⟨mt (clampCoord_eq_zero_iff x).1 hx0, (mem_halfRect.1 (clampCoord_mem x)).1.1, hx.le⟩
    have hw0 : 0 ≤ (((8 * r : ℝ) : ℂ) * clampCoord x).re := by
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (by linarith) hz.2.1
    have hw1 : ‖((8 * r : ℝ) : ℂ) * clampCoord x‖ ≤ c / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith
    refine ⟨squeezeInv c (((8 * r : ℝ) : ℂ) * clampCoord x),
      ⟨squeezeInv_mem_standardHalfDisc hc hw0 hw1, fun e => ?_⟩, (hnear x hx0 hz).symm⟩
    have e' := (squeezeInv_eq_zero_iff hc hw0 hw1).1 e
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at e'
    exact e'.elim (fun e' => by linarith) fun e' => hz.1 e'
  · rw [himg, image_congr hf₂p, ← hpimg]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem p (mem_ringPiece_of_parabola hz).2
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨(1 - t ^ 2) / 4, t⟩, ⟨by simp only; ring, abs_le.2 ht⟩, rfl⟩

end Surface.IdealRealization
