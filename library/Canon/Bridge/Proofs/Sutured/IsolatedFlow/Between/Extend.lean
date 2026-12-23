/-
The flow of a thin cut extended over the slab of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Assembly
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.BandConvex
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.CutCongr
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.GluedNoTurn
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Outer
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Reading
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabBand
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabDiscs
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.SlabZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Step.Slab
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Twisted.Transverse

/-!
# Extension over the slab

For a thin cut along a sheet with a flow along it whose sign is exact next to the rim, every flow
of the cut extends over the slab of the sheet to a flow of the side that reads as a middle band
about the sheet.

## Main results

* `Canon.Sutured.BetweenData.IsProduct.exists_slabExtension`
* `Canon.Sutured.Piece.exists_slabExtension`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

namespace BetweenData.IsProduct

variable {h s : N → ℝ} {φ : N → ℂ} {B : BetweenData h s φ} {T : SheetTube h φ}
  {G : SheetFlow o h s φ}

omit [T2Space N] [CompactSpace N] in
/-- The band of the slab, in angles. -/
theorem band_iff (B : BetweenData h s φ) {r : ℝ} (hr : 0 < r) {x : N}
    (hx : 0 ≤ h x) :
    Real.cos (slabAngle r 4) ≤ (φ x).re ↔ |(φ x).arg| ≤ slabAngle r 4 := by
  refine (abs_arg_le_iff (B.norm_eq_one x hx).self_of_nhds ⟨?_, ?_⟩).symm
  · have : (0 : ℝ) ≤ Real.arctan (r * 4 / 2) := Real.arctan_nonneg.2 (by positivity)
    rw [slabAngle]; linarith
  · have := Real.arctan_lt_pi_div_two (r * 4 / 2)
    rw [slabAngle]; linarith

/-- **The slab extension exists.** -/
theorem exists_slabExtension (hB : B.IsProduct T G.field) (hh : Chartwise.IsCompactSide h)
    (hsut : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (hzone : B.zone = Real.cos T.width)
    (hheightS : ∀ y, 0 ≤ h y → |(φ y).arg| ≤ T.width → B.sheetHeight y = G.height (T.foot y))
    (hG : G.HasVanishingPattern)
    (hgated : ∀ r : ℝ, 0 < r → 4 * r ≤ 1 → slabAngle r 4 ≤ T.width →
      B.zone ≤ Real.cos (slabAngle r 4) → ∃ a a' : Fin G.size → ℝ → N,
      IsGatedBand h s {x | 0 ≤ h x ∧ Real.cos (slabAngle r 4) ≤ (φ x).re} (B.field r)
        (Sum.elim (fun z => T.flow (slabAngle r (-1)) (G.saddle z))
          fun z => T.flow (slabAngle r 3) (G.saddle z))
        (Sum.elim (fun z => T.flow (slabAngle r 1) (G.saddle z))
          fun z => T.flow (slabAngle r (-3)) (G.saddle z)) a a'
        Sum.inr Sum.inr (Icc 0 1)) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e,
      (Chartwise.IsCompactSide fun x => Complex.normSq (φ x - 1) * h x - δ) →
      ∀ F₀ : SideFlow o (fun x => Complex.normSq (φ x - 1) * h x - δ)
          fun x => Complex.normSq (φ x - 1) * s x - h x * (φ x).im,
        ∃ (F : SideFlow o h s) (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (c : ℝ),
          F.IsSlabExtension F₀ {x | 0 ≤ h x ∧ φ x = 1} lo hi ∧
            F.IsSlabReading G lo hi c := by
  classical
  have hK := hh.isCompact
  obtain ⟨ε₁, hε₁, hheight⟩ := B.exists_height hK
  obtain ⟨ε₂, hε₂, hlevel⟩ := B.exists_isLevelBetween hK hsut
  obtain ⟨ε₃, hε₃, hturn⟩ := B.exists_noTurn_glued hK
  obtain ⟨C₀, hC₀⟩ := hK.bddAbove_image hh.contMDiff.continuous.continuousOn
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun δ hδ hh₀ F₀ => ?_⟩
  obtain ⟨hδ₁, hδ₂₃⟩ := le_min_iff.1 hδ.2
  obtain ⟨hδ₂, hδ₃⟩ := le_min_iff.1 hδ₂₃
  obtain ⟨r₁, hr₁, hf⟩ := hheight δ ⟨hδ.1, hδ₁⟩
  obtain ⟨r₂, hr₂, hL⟩ := hlevel δ ⟨hδ.1, hδ₂⟩
  set C := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  set r := min (min r₁ r₂) (min (min (1 / 8) (T.width / 5)) (δ / (17 * C))) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min (lt_min (by norm_num) (by
    linarith [T.width_pos])) (div_pos hδ.1 (by positivity)))
  have hr8 : r ≤ 1 / 8 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrC : 16 * r * C < δ := by
    have := (le_div_iff₀ (show 0 < 17 * C by positivity)).1
      (((min_le_right _ _).trans (min_le_right _ _)) : r ≤ δ / (17 * C))
    nlinarith [mul_pos hr hC]
  have hw4 : slabAngle r 4 < T.width := by
    have h1 : r ≤ T.width / 5 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : Real.arctan (r * 4 / 2) ≤ r * 4 / 2 := by
      conv_rhs => rw [← Real.tan_arctan (r * 4 / 2)]
      exact Real.le_tan (Real.arctan_nonneg.2 (by positivity)) (Real.arctan_lt_pi_div_two _)
    rw [slabAngle]; linarith
  have hmono := strictMono_slabAngle hr
  have hw3 : slabAngle r 3 < T.width := (hmono (by norm_num)).trans hw4
  obtain ⟨f, hb⟩ := hf r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩
  have hband : ∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re →
      Complex.normSq (φ x - 1) * h x - δ < 0 := fun x hx ha =>
    B.band_outside hr hr8 hrC hx ((hC₀ (mem_image_of_mem h hx)).trans (le_max_left _ _)) ha
  have hband3 : ∀ x, 0 ≤ h x → (φ x).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
      Real.cos (slabAngle r 4) ≤ (φ x).re := fun x hx ha => (band_iff B hr hx).2 <| by
    have h43 := hmono (show (3 : ℝ) < 4 by norm_num)
    have hn : slabAngle r (-3) = -slabAngle r 3 := slabAngle_neg r 3
    exact abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  -- the zeros over the saddles
  set p : Fin G.size → ℝ → N := fun z τ => T.flow (slabAngle r τ) (G.saddle z)
  set pl : Fin G.size ⊕ Fin G.size → N := Sum.elim (fun z => p z (-1)) fun z => p z 3
  set ph : Fin G.size ⊕ Fin G.size → N := Sum.elim (fun z => p z 1) fun z => p z (-3)
  obtain ⟨hlow, hhigh, hinj, hzeros, hslab⟩ :
      (∀ k, Complex.normSq (φ (pl k) - 1) * h (pl k) - δ < 0 ∧ 0 < h (pl k) ∧
        IsLinearZero (B.field r) (pl k) 1 ∧ f (pl k) < 0) ∧
      (∀ k, Complex.normSq (φ (ph k) - 1) * h (ph k) - δ < 0 ∧ 0 < h (ph k) ∧
        IsLinearZero (B.field r) (ph k) 2 ∧ 0 < f (ph k)) ∧
      Injective (Sum.elim pl ph) ∧
      (∀ x ∈ B.between δ, B.field r x = 0 → x ∈ range pl ∪ range ph) ∧
      ∀ x ∈ B.between δ, x ∈ B.slabZeros r → B.field r x = 0 :=
    hB.slab_lists hr (by linarith) hw3 hb hzone hheightS hband rfl rfl
  obtain ⟨U₀, hU₀, hhU₀, hnoturn⟩ := hturn δ ⟨hδ.1, hδ₃⟩ r hr.ne' f hb F₀.field
    F₀.contMDiff_field F₀.rate_edge F₀.rate_sign
  obtain ⟨Z, H, ψ, d, hGl, hE, hE₀, hseg, hlev, hZband, hd, hdU, hZW, hconv⟩ :=
    B.exists_outerFlow hh hδ.1 hr.ne' hb hh₀ F₀ hband hlow hhigh hinj hzeros hslab hU₀ hhU₀
  have hzone4 : B.zone ≤ Real.cos (slabAngle r 4) := hzone ▸
    Real.cos_le_cos_of_nonneg_of_le_pi
      (by rw [slabAngle]; linarith [Real.arctan_nonneg.2 (show (0 : ℝ) ≤ r * 4 / 2 by positivity)])
      (by linarith [T.width_lt_one, Real.two_le_pi]) hw4.le
  obtain ⟨up, dn, hgate⟩ := hgated r hr (by linarith) hw4.le hzone4
  -- no orbit between the edges turns round
  set X : N → EuclideanSpace ℝ (Fin 3) := fun x => if 0 ≤ h x then Z x else B.field r x
  have hnt : ∀ (c : ℝ → N) (a b : ℝ), (∀ t ∈ Icc a b, c t ∈ B.between δ) →
      IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) (Icc a b) →
      ∀ u ∈ Icc a b, B.zone ≤ (φ (c u)).re → ∀ t ∈ Icc a b, 0 < (φ (c t)).re := by
    intro c a b hin hc
    refine hnoturn X (fun x hx hxU => ?_) (fun x => ?_) c a b hin fun t ht => ?_
    · simp only [X, if_pos hx.1]
      refine hZW x hx.1 (not_lt.1 fun hlt => hxU (hdU x ?_))
      exact abs_le.2 ⟨hlt.le, by linarith [(hx.2 : Complex.normSq (φ x - 1) * h x ≤ δ)]⟩
    · by_cases hx : 0 ≤ h x
      · simpa only [X, if_pos hx] using hconv x hx
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [X, if_neg hx]⟩
    · have hX : X (c t) = Z (c t) := if_pos (hin t ht).1
      show HasMFDerivWithinAt _ _ c _ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c t)))
      rw [hX]
      exact hc t ht
  -- twisted before and after the cut
  obtain ⟨Z', ψ', hK', -, hGl', -, hE₀', -, hlev', hll, hhh, htr⟩ :=
    hGl.exists_transverse hE hE₀ hseg (B.contMDiff_level hr.ne')
      (fun y hy => ⟨(B.level_cut hb hr.ne' hδ.1 hy).1, (B.level_cut hb hr.ne' hδ.1 hy).2.1⟩)
      (fun y hy hy₀ => hlev y ⟨hy, sub_nonpos.1 hy₀⟩)
      (K := {x | 0 ≤ h x ∧ Real.cos (slabAngle r 4) ≤ (φ x).re})
      { hgate with discs := fun Z' φ' hs' hφ' hK => hgate.discs Z' φ' hs' hφ' fun x hx =>
          (hK x hx).trans (hZband x hx.1 hx.2) }
      (fun x hx => hband x hx.1 hx.2)
      (fun x a b hin ha hb' t ht => ⟨(hin t ht).1, B.segment_mem_band hr hzone4 hZband hnt
        (c := fun t => ψ t x) (fun t ht => ⟨(hin t ht).1, sub_nonpos.1 (hin t ht).2⟩)
        ((hE.isFlow.isIntegralCurve x).isMIntegralCurveOn _) ha.2 hb'.2 t ht⟩)
      isOpen_univ fun _ _ _ => mem_univ _
  have hZband' : ∀ x, 0 ≤ h x → Real.cos (slabAngle r 4) ≤ (φ x).re → Z' x = B.field r x :=
    fun x hx ha => (hK' x ⟨hx, ha⟩).trans (hZband x hx ha)
  have hlev'' : ∀ x ∈ B.between δ, B.level r x = 0 → 0 < rateAlong Z' (B.level r) x :=
    fun x hx => hlev' x hx.1 (sub_nonpos.2 hx.2)
  set F := hGl'.toSideFlow hll hhh htr with hF
  set e : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size := Fintype.equivFin _
  have hlo : ∀ k, F.low (e k) = Sum.elim F₀.low pl k := fun k => by
    show Sum.elim F₀.low pl ((Fintype.equivFin _).symm (Fintype.equivFin _ k)) = _
    rw [Equiv.symm_apply_apply]
  have hhi : ∀ k, F.high (e k) = Sum.elim F₀.high ph k := fun k => by
    show Sum.elim F₀.high ph ((Fintype.equivFin _).symm (Fintype.equivFin _ k)) = _
    rw [Equiv.symm_apply_apply]
  have hZ3 : ∀ y, 0 ≤ h y → (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
      F.field y = B.field r y := fun y hy ha => hZband' y hy (hband3 y hy ha)
  obtain ⟨hdiscs, hmidlow, hmidhigh, hlm, hhm, hmiddle, hbelow, habove⟩ :
      (∀ z : Fin G.size, ∀ x,
        x ∈ unstableIn h F.field (F.low (e (SideFlow.mid z))) ∪
            stableIn h F.field (F.high (e (SideFlow.mid z))) ∪
            stableIn h F.field (F.low (e (SideFlow.mid z))) ∪
            unstableIn h F.field (F.high (e (SideFlow.mid z))) ∪
            stableIn h F.field (F.low (e (SideFlow.outer z))) ∪
            unstableIn h F.field (F.high (e (SideFlow.outer z))) →
          0 ≤ h x ∧ (φ x).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3)) ∧
      (∀ z, unstableIn h F.field (F.low (e (SideFlow.mid z))) ⊆ B.middle r) ∧
      (∀ z, stableIn h F.field (F.high (e (SideFlow.mid z))) ⊆ B.middle r) ∧
      (∀ z j, (F.connection (e (SideFlow.mid z)) (e j)).Nonempty →
        j = SideFlow.mid z ∨ j = SideFlow.outer z) ∧
      (∀ z i, (F.connection (e i) (e (SideFlow.mid z))).Nonempty →
        i = SideFlow.mid z ∨ i = SideFlow.outer z) ∧
      (∀ z, IsConnected (F.connection (e (SideFlow.mid z)) (e (SideFlow.mid z)))) ∧
      (∀ z, IsConnected (F.connection (e (SideFlow.mid z)) (e (SideFlow.outer z)))) ∧
      ∀ z, IsConnected (F.connection (e (SideFlow.outer z)) (e (SideFlow.mid z))) :=
    hB.slab_discs hr hr8 hw4.le (fun y hy ha => hZband' y hy ((band_iff B hr hy).2 ha))
      (fun z => hlo (.inr (.inl z))) (fun z => hlo (.inr (.inr z)))
      (fun z => hhi (.inr (.inl z))) (fun z => hhi (.inr (.inr z)))
  have hfar : ∀ x, 0 ≤ Complex.normSq (φ x - 1) * h x - δ → slabAngle r 4 < |(φ x).arg| :=
    fun x hx => by
      have hhx : 0 ≤ h x := (hGl'.side x hx).le
      exact not_le.1 fun hle => (hband x hhx ((band_iff B hr hhx).2 hle)).not_ge hx
  have hR : F.IsSlabReading G e e (slabAngle r 1) :=
    hB.isSlabReading hr (by linarith) (hmono (show (3 : ℝ) < 4 by norm_num)) hw4.le
      (fun y hy ha => hZband' y hy ((band_iff B hr hy).2 ha))
      (fun z => hlo (.inr (.inl z))) (fun z => hlo (.inr (.inr z)))
      (fun i => by rw [hlo]; exact hfar _ (F₀.low_zero i).1.le)
      (fun z => hhi (.inr (.inl z))) (fun z => hhi (.inr (.inr z)))
      (fun j => by rw [hhi]; exact hfar _ (F₀.high_zero j).1.le)
  have hlevelF : SideFlow.IsLevelBetween F (fun y => Complex.normSq (φ y - 1) * h y - δ)
      (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) (B.level r) (B.middle r) e e :=
    hL r ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩ hb hlev''
      (fun i => by rw [hlo]; exact (F₀.low_zero i).1)
      (fun j => by rw [hhi]; exact (F₀.high_zero j).1)
      (fun k => by
        rw [hlo]
        exact ⟨⟨(hlow k).2.1.le, (sub_neg.1 (hlow k).1).le⟩, (hlow k).2.2.2⟩)
      (fun k => by
        rw [hhi]
        exact ⟨⟨(hhigh k).2.1.le, (sub_neg.1 (hhigh k).1).le⟩, (hhigh k).2.2.2⟩)
      hmidlow hmidhigh
  refine ⟨F, e, e, slabAngle r 1, hB.isSlabExtension hr (by linarith) hw3 hZ3
    (fun y hy ha => hband y hy (hband3 y hy ha)) hh hE₀' hlevelF hR hG hGl'.field_eq hGl'.height_cut
    (fun i => hlo (.inl i)) (fun j => hhi (.inl j)) hdiscs hlm hhm hmiddle hbelow habove
    (fun x hx => ⟨fun h1 => ⟨hx.le, h1⟩, And.right⟩), hR⟩

end BetweenData.IsProduct

variable {Q : Piece N} {φ : N → ℂ} {S : ℝ → N → ℝ}

/-- **The flows of thin cuts extend.**  This is the extension that a slab flow needs. -/
theorem Piece.exists_slabExtension (T : SheetTube Q.height φ) (hφ : Q.IsSheet φ)
    (hS : Q.IsFingerFamily φ S)
    (hinv : ∀ᶠ y in 𝓝ˢ (Q.rim φ), rateAlong T.field (S 1) y = 0)
    (G : SheetFlow o Q.height (S 1) φ)
    (hexact : ∀ᶠ y in 𝓝ˢ (Q.rim φ), φ y = 1 → rateAlong G.field Q.height y = -(S 1 y))
    (hG : G.HasVanishingPattern) :
    ∃ e > 0, ∀ δ ∈ Ioc 0 e, Q.IsAdmissibleWidth φ δ →
      HasIsolatedFlow o (Q.cutHeight φ δ)
        (fun x => cutGauge φ x * S 1 x - Q.height x * (φ x).im) →
      ∃ (F : SideFlow o Q.height (S 1))
        (F₀ : SideFlow o (Q.cutHeight φ δ)
          fun x => cutGauge φ x * S 1 x - Q.height x * (φ x).im)
        (lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size) (x₀ : Set N) (c : ℝ),
        F.IsSlabExtension F₀ (Q.sheet φ) lo hi ∧ F₀.IsIsolated x₀ ∧
          F.IsSlabReading G lo hi c := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S 1) :=
    hS.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨χ, hside, him, T', B, -, -, -, -, hB, hzone, hheight⟩ :=
    G.exists_betweenData hs Q.isCompactSide.regular (hS.transverse 1) T hinv hexact
  obtain ⟨e, he, hext⟩ := hB.exists_slabExtension Q.isCompactSide (hS.transverse 1)
    hzone hheight (hG.ofMap hside him) fun r hr hr4 hw hz => by
      obtain ⟨up, dn, -, hgate⟩ := hB.exists_gatedBand G hφ hs hside him hr hr4 hw hz
      exact ⟨up, dn, hgate⟩
  refine ⟨e, he, fun δ hδ hadm ⟨F₀, x₀, hx₀⟩ => ?_⟩
  have hh₀ : Chartwise.IsCompactSide fun x => Complex.normSq (φ x - 1) * Q.height x - δ :=
    (hadm.2 δ ⟨hadm.1, le_rfl⟩).1
  obtain ⟨hχ₀, hpos, hzero, hsign, hedge, hrate⟩ :=
    SideFlow.cut_congr_map Q.isCompactSide.contMDiff hside hδ.1 F₀ hh₀ B.contMDiff_map
  obtain ⟨F, lo, hi, c, hE, hR⟩ := hext δ hδ hχ₀ (F₀.ofEdge hpos hzero hsign hedge hrate)
  have hsheet : {x | 0 ≤ Q.height x ∧ χ x = 1} = Q.sheet φ := ext fun x =>
    and_congr_right fun hx => by rw [hside x hx]
  exact ⟨F, F₀, lo, hi, x₀, c, hsheet ▸ hE.of_ofEdge, hx₀, hR.of_ofMap⟩

end Canon.Sutured

end
