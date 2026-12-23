/-
Lemmas only: combinations of thin domains that are not negative near the falling zeros vanish.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinGraphs
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests

/-!
# The thin domains near the falling zeros

Near the falling zero of a thin circle its domain takes both signs, where the others vanish except
that the domain of the slid circle meets that of the kept one at the zero of the latter.  So a
combination of the thin domains that is not negative near the falling zeros is trivial.  Small
regions at the rising zeros keep clear of these, which makes the small triangles unique.

## Main results

* `FarFloer.Signs.exists_roundForm_signs`: two round circles cross off their diameter.
* `FarFloer.Signs.eventually_eq_zero_of_nonneg_near_bottom`: the combinations are trivial.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

/-- Near a common point off the diameter two round forms with centres apart take opposite signs,
either way. -/
theorem exists_roundForm_signs {a b a' b' : ℝ} (hm : a + b < a' + b') {z : ℂ} (hy : z.im ≠ 0)
    (h : roundForm a b z = 0) (h' : roundForm a' b' z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    (∃ w ∈ U, 0 < roundForm a b w ∧ roundForm a' b' w < 0) ∧
      ∃ w ∈ U, roundForm a b w < 0 ∧ 0 < roundForm a' b' w := by
  set β := a' + b' - (a + b) with hβ
  have hβ0 : 0 < β := sub_pos.2 hm
  set v := (β / 2 - (2 * z.re - (a + b))) / (2 * z.im) with hv
  set w : ℝ → ℂ := fun s => ⟨z.re + s, z.im + s * v⟩ with hw
  have hv' : 2 * z.im * v = β / 2 - (2 * z.re - (a + b)) := by
    rw [hv]; field_simp
  have h1 : ∀ s, roundForm a b (w s) = s * (β / 2) + s ^ 2 * (1 + v ^ 2) := fun s => by
    rw [roundForm_eq] at h
    simp only [roundForm_eq, hw]
    linear_combination h + s * hv'
  have h2 : ∀ s, roundForm a' b' (w s) = s * -(β / 2) + s ^ 2 * (1 + v ^ 2) := fun s => by
    rw [roundForm_eq] at h'
    simp only [roundForm_eq, hw]
    linear_combination h' + s * hv' + s * hβ
  have hw0 : w 0 = z := Complex.ext (by simp [hw]) (by simp [hw])
  have hwc : ContinuousAt w 0 := by
    have : w = fun s : ℝ => ((z.re + s : ℝ) : ℂ) + ((z.im + s * v : ℝ) : ℂ) * Complex.I :=
      funext fun s => Complex.ext (by simp [hw]) (by simp [hw])
    rw [this]
    fun_prop
  have hev : ∀ᶠ s : ℝ in 𝓝 0, w s ∈ U ∧ |s| * (1 + v ^ 2) < β / 2 :=
    (hwc.tendsto.eventually (hw0.symm ▸ hU)).and
      ((continuous_abs.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using half_pos hβ0))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hs : ∀ s, 0 < |s| → |s| < r → w s ∈ U ∧
      (0 < s → 0 < roundForm a b (w s) ∧ roundForm a' b' (w s) < 0) ∧
      (s < 0 → roundForm a b (w s) < 0 ∧ 0 < roundForm a' b' (w s)) := fun s h0 hsr => by
    obtain ⟨hU', hlt⟩ := hball (y := s) (by simpa [dist_eq_norm] using hsr)
    refine ⟨hU', fun hp => ?_, fun hn => ?_⟩
    · rw [abs_of_pos hp] at hlt
      rw [h1, h2]
      constructor <;> nlinarith
    · rw [abs_of_neg hn] at hlt
      rw [h1, h2]
      constructor <;> nlinarith
  have hr2 : |r / 2| = r / 2 := abs_of_pos (half_pos hr)
  obtain ⟨hU1, hpos, -⟩ := hs (r / 2) (by rw [hr2]; linarith) (by rw [hr2]; linarith)
  obtain ⟨hU2, -, hneg⟩ :=
    hs (-(r / 2)) (by rw [abs_neg, hr2]; linarith) (by rw [abs_neg, hr2]; linarith)
  exact ⟨⟨_, hU1, hpos (half_pos hr)⟩, ⟨_, hU2, hneg (by linarith)⟩⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- Between the middle line and a wave of a band off the pants the domain of the band is one sign
and the others vanish. -/
theorem eventually_thinDomain_band {ν η : ℝ} (P : IsThinParam B ν η) {l : Fin d}
    (hl : ¬(l = B.slid ∨ l = B.kept)) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∀ᶠ y in 𝓝 (B.shell l (θ, η * Real.sin θ / 2)), ∀ u, thinDomain B ν η u y =
      (Pi.single l (if 0 < Real.sin θ then 1 else -1) : Fin d → ℤ) u := by
  have hη := P.η_pos
  obtain ⟨hls, hlk⟩ := not_or.1 hl
  have hG := B.isBandFamily_shell.isBandSystem
  obtain ⟨-, hdis⟩ := (range_subset_pants P (l := l)).2 hl
  set t := η * Real.sin θ / 2
  set v : ℤ := if 0 < Real.sin θ then 1 else -1
  have hw : ∀ θ', wave (0 : ℝ × ℝ) θ' = 0 ∧ wave (η, 0) θ' = η * Real.sin θ' := fun θ' => by
    simp [wave]
  have ht : |t| < 1 := by
    simp only [t, abs_div, abs_mul, abs_of_pos hη, Nat.abs_ofNat]
    nlinarith [Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ), P.η_lt]
  have hne : t ≠ 0 ∧ t ≠ η * Real.sin θ := by
    have := mul_ne_zero hη.ne' hθ
    constructor <;> intro e <;> exact this (by simp only [t] at e; linarith)
  have hcw : ∀ w, Continuous fun p : ℝ × ℝ => wave w p.1 := fun w =>
    (contDiff_wave w).continuous.comp continuous_fst
  set O : Set (ℝ × ℝ) := {p | p ∈ bandStrip ∧
    ((if p.2 < wave (η, 0) p.1 then (1 : ℤ) else 0) - if p.2 < wave 0 p.1 then 1 else 0) = v}
  have hO : O ∈ 𝓝 (θ, t) := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show (θ, t) ∈ bandStrip from ⟨mem_univ _, abs_lt.1 ht⟩),
      eventually_neg_iff (continuous_snd.sub (hcw 0)) (x := (θ, t))
        (sub_ne_zero.2 (by simpa only [(hw θ).1] using hne.1)),
      eventually_neg_iff (continuous_snd.sub (hcw (η, 0))) (x := (θ, t))
        (sub_ne_zero.2 (by simpa only [(hw θ).2] using hne.2))] with p hp e0 e1
    simp only [Pi.sub_apply, sub_neg] at e0 e1
    refine ⟨hp, ?_⟩
    rw [if_congr e1 rfl rfl, if_congr e0 rfl rfl, (hw θ).1, (hw θ).2]
    simp only [t, v]
    rcases hθ.lt_or_gt with hs | hs
    · rw [if_neg (by nlinarith), if_pos (by nlinarith), if_neg hs.not_gt]; rfl
    · rw [if_pos (by nlinarith), if_neg (by nlinarith), if_pos hs]; rfl
  obtain ⟨V, hVO, hV, hpV⟩ := mem_nhds_iff.1 hO
  filter_upwards [(hG.isOpen_image l V hV fun p hp => (hVO hp).1).mem_nhds
    (mem_image_of_mem _ hpV)]
  rintro _ ⟨p, hp, rfl⟩ u
  obtain ⟨hps, hpv⟩ := hVO hp
  by_cases hu : u = l
  · subst hu
    rw [Pi.single_eq_same]
    simp only [thinDomain, coreSide, thinSide, hls, hlk, if_false, sub_zero,
      belowGraph_apply hG (periodic_wave _) hps]
    exact hpv
  · rw [Pi.single_eq_of_ne hu]
    by_cases hup : u = B.slid ∨ u = B.kept
    · exact (thinDomain_eq_zero u).1 hup (disjoint_left.1 hdis (mem_image_of_mem _ hps))
    · refine (thinDomain_eq_zero u).2 hup fun ⟨q, hq, he⟩ => hu ?_
      exact (hG.eq_of_apply_eq u l q p hq hps he).1

/-- Off the circles of the pants the thin domains are combinations of the insides. -/
theorem eventually_thinDomain_pants {ν η : ℝ} (P : IsThinParam B ν η) {w : ℂ} (hw : w ∈ B.window)
    (nT : thinForm B ν η w ≠ 0) (nO : roundForm B.shape.oldLeft B.shape.oldRight w ≠ 0)
    (n0 : roundForm B.shape.keptLeft B.shape.keptRight w ≠ 0)
    (n1 : roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w ≠ 0) :
    ∀ᶠ y in 𝓝 (B.chart w), ∀ u, thinDomain B ν η u y =
      if u = B.slid then (if thinForm B ν η w < 0 then 1 else 0) -
          (if roundForm B.shape.oldLeft B.shape.oldRight w < 0 then 1 else 0) -
          (if roundForm B.shape.keptLeft B.shape.keptRight w < 0 then 1 else 0)
      else if u = B.kept then
          (if roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w < 0 then 1 else 0)
            - (if roundForm B.shape.keptLeft B.shape.keptRight w < 0 then 1 else 0)
      else 0 := by
  have hTc : Continuous fun z : ℂ => thinForm B ν η z := by
    unfold thinForm
    exact (((Complex.continuous_re.sub continuous_const).mul
      (Complex.continuous_re.sub continuous_const)).mul
      (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
        (Complex.continuous_im.pow 2)
  have hrc : ∀ a b : ℝ, Continuous fun z : ℂ => roundForm a b z := fun a b => by
    unfold roundForm; fun_prop
  obtain ⟨O, hOW, hO, hwO⟩ := _root_.eventually_nhds_iff.1
    ((B.isOpen_window.eventually_mem hw).and
      (((eventually_neg_iff hTc nT).and (eventually_neg_iff (hrc _ _) nO)).and
        ((eventually_neg_iff (hrc _ _) n0).and (eventually_neg_iff (hrc _ _) n1))))
  filter_upwards [(B.isDisc.isOpen_image hO fun z hz => B.window_subset (hOW z hz).1).mem_nhds
    (mem_image_of_mem _ hwO)]
  rintro _ ⟨z, hz, rfl⟩ u
  obtain ⟨hzW, ⟨eT, eO⟩, e0, e1⟩ := hOW z hz
  have hval : ∀ a b, insideIndicator B.chart B.window a b (B.chart z) =
      if roundForm a b z < 0 then 1 else 0 := fun a b =>
    insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hzW
  by_cases hus : u = B.slid
  · subst hus
    simp only [thinDomain, ↓reduceIte, thinSide_slid_apply P hzW, coreSide, B.kept_ne, hval,
      if_congr eT rfl rfl, if_congr eO rfl rfl, if_congr e0 rfl rfl]
  by_cases huk : u = B.kept
  · subst huk
    simp only [thinDomain, thinSide, coreSide, B.kept_ne, ↓reduceIte, hval, sub_zero,
      if_congr e1 rfl rfl, if_congr e0 rfl rfl]
  simp only [hus, huk, if_false]
  exact (thinDomain_eq_zero u).2 (not_or.2 ⟨hus, huk⟩) fun h' => disjoint_left.1
    ((range_subset_pants P (l := u)).2 (not_or.2 ⟨hus, huk⟩)).2 h' (mem_image_of_mem _ hzW)

/-- **Combinations of thin domains that are not negative near the falling zeros are trivial.** -/
theorem eventually_eq_zero_of_nonneg_near_bottom {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ (n : Fin d → ℤ) (E : Set S), Dense E →
        (∀ l, ∀ᶠ y in 𝓝 (thinBottom B ν η l), y ∈ E → 0 ≤ ∑ u, n u * thinDomain B ν η u y) →
        n = 0 := by
  classical
  filter_upwards [eventually_thinGraphs ha haA, self_mem_nhdsWithin] with ν hgr hν0
  filter_upwards [hgr.2 1 one_pos] with η ⟨P, hall⟩
  have hν1 := hgr.1
  refine ⟨P, fun n E hE h => ?_⟩
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hη := P.η_pos; have := P.η_le
  -- the values on an open set near a falling zero
  have hat : ∀ (v : Fin d → ℤ) (y₀ : S) (U : Set S), IsOpen U →
      (∀ y ∈ U, y ∈ E → 0 ≤ ∑ u, n u * thinDomain B ν η u y) → y₀ ∈ U →
      (∀ᶠ y in 𝓝 y₀, ∀ u, thinDomain B ν η u y = v u) → 0 ≤ ∑ u, n u * v u := by
    intro v y₀ U hU hnn hy₀ hv
    obtain ⟨y, ⟨hyU, hyv⟩, hyE⟩ :=
      mem_closure_iff_nhds.1 (hE y₀) _ ((hU.eventually_mem hy₀).and hv)
    simpa [hyv] using hnn y hyU hyE
  have hU : ∀ l, ∃ U : Set S, IsOpen U ∧ thinBottom B ν η l ∈ U ∧
      ∀ y ∈ U, y ∈ E → 0 ≤ ∑ u, n u * thinDomain B ν η u y := fun l => by
    obtain ⟨U, hUP, hU, hb⟩ := _root_.eventually_nhds_iff.1 (h l)
    exact ⟨U, hU, hb, hUP⟩
  choose U hUo hbU hUnn using hU
  -- the bands
  have hband : ∀ l, ¬(l = B.slid ∨ l = B.kept) → n l = 0 := fun l hl => by
    obtain ⟨hls, hlk⟩ := not_or.1 hl
    obtain ⟨α, e, hcase, hval⟩ := exists_orientedBand_eq (B.shell l)
    set θ₀ := -(π / 2) - π / 2 + α
    have hbot : thinBottom B ν η l = B.shell l (θ₀, 0) := by
      simp [thinBottom, posBand, topPhase, topCos, hls, hlk, hval, θ₀]
    have hs0 : Real.sin θ₀ = 0 := by
      rcases hcase with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;>
        simp [θ₀, show -(π / 2) - π / 2 = -π by ring]
    have hc0 : Real.cos θ₀ ≠ 0 := fun h0 => by
      nlinarith [Real.sin_sq_add_cos_sq θ₀]
    have hcont : ContinuousAt (fun ε => B.shell l (θ₀ + ε, η * Real.sin (θ₀ + ε) / 2)) (0 : ℝ) :=
      ((B.isBandFamily_shell.isBandSystem.continuous l).comp (by fun_prop)).continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
      (hcont.tendsto.eventually ((hUo l).mem_nhds (by simpa [hs0, ← hbot] using hbU l)))
    set ε := min (r / 2) (π / 2)
    have hε : 0 < ε := lt_min (half_pos hr) (by positivity)
    have hεr : ε < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have hsinε : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε
      ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
    have hkey : ∀ σ : ℝ, |σ| = 1 → 0 ≤ n l * if 0 < σ * Real.cos θ₀ then 1 else -1 := fun σ hσ => by
      have hsin : Real.sin (θ₀ + σ * ε) = σ * Real.cos θ₀ * Real.sin ε := by
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> simp [Real.sin_add, hs0]
      have hne : Real.sin (θ₀ + σ * ε) ≠ 0 := hsin ▸ mul_ne_zero
        (mul_ne_zero (fun h0 => by simp [h0] at hσ) hc0) hsinε.ne'
      have hmem := hball (y := σ * ε) (by simp [hσ, abs_of_pos hε, hεr])
      have h3 := hat _ _ (U l) (hUo l) (hUnn l) hmem
        (eventually_thinDomain_band P hl (θ := θ₀ + σ * ε) hne)
      rw [Finset.sum_eq_single l (fun u _ hu => by simp [Pi.single_eq_of_ne hu]) (by simp),
        Pi.single_eq_same] at h3
      convert h3 using 3
      rw [hsin, mul_pos_iff_of_pos_right hsinε]
    have e1 := hkey 1 abs_one
    have e2 := hkey (-1) (by simp)
    rcases hc0.lt_or_gt with hc | hc <;>
      simp [hc, hc.not_gt] at e1 e2 <;> omega
  -- the falling zeros on the pants
  have hz : ∀ l, (l = B.slid ∨ l = B.kept) → ∃ z : ℂ, z ∈ B.window ∧
      B.chart z = thinBottom B ν η l ∧ z.im ≠ 0 ∧
      (l = B.slid → roundForm B.shape.oldLeft B.shape.oldRight z = 0 ∧
        thinForm B ν η z = 0 ∧ z.re < B.shape.oldRight + ν * η - 2 * thinSigma B ν) ∧
      (l = B.kept → roundForm B.shape.keptLeft B.shape.keptRight z = 0 ∧
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z = 0 ∧
        thinForm B ν η z < 0) := fun l hl => by
    obtain ⟨-, ⟨hcI, hccut, hsign, -⟩, hgthin, -⟩ := hall l
    set c := if l = B.slid then (B.shape.oldLeft + B.shape.oldRight) / 2
      else (B.shape.keptLeft + B.shape.keptRight) / 2 with hc
    set R := coreRadius B l with hRdef
    have hR : 0 < R := coreRadius_pos B l
    set t := Real.arccos (topCos B ν η l) with ht
    set z := roundPoint c R B.δ (-t, 0) with hzdef
    have hrad : roundRadius R B.δ 0 = R := by simp [roundRadius, Real.sqrt_sq hR.le]
    have hre : z.re = c + R * topCos B ν η l := by
      simp [hzdef, roundPoint, hrad, Complex.exp_re, ht, Real.cos_arccos hcI.1.le hcI.2.le]
    have him : z.im = -(R * Real.sin t) := by
      simp [hzdef, roundPoint, hrad, Complex.exp_im]
    have hst : 0 < Real.sin t := by
      rw [ht, Real.sin_arccos]
      exact Real.sqrt_pos.2 (by nlinarith [hcI.1, hcI.2])
    have hzW : z ∈ B.window := roundPoint_mem_window B hl (-t) (y := 0) (by simp)
    have hbot : B.chart z = thinBottom B ν η l := by
      simp only [thinBottom, posBand, topPhase, if_pos hl, flipBand, neg_zero,
        shell_eq_roundBand B hl, roundBand, heightClamp_of_abs_le (y := (0 : ℝ)) (by simp)]
      rw [show -π - Real.arccos (topCos B ν η l) + π = -t by rw [ht]; ring]
    refine ⟨z, hzW, hbot, by rw [him]; exact neg_ne_zero.2 (mul_ne_zero hR.ne' hst.ne'), ?_⟩
    have hcos : Real.cos (topPhase B l - t - topPhase B l) = topCos B ν η l := by
      rw [sub_sub_cancel_left, Real.cos_neg, ht, Real.cos_arccos hcI.1.le hcI.2.le]
    have h0 : posHeight B ν η l (topPhase B l - t) = 0 := le_antisymm
      (not_lt.1 fun h' => ((hsign _).1.1 h').ne hcos)
      (not_lt.1 fun h' => ((hsign _).2.1 h').ne hcos.symm)
    have hthin : B.chart z ∈ range (thinFamily B ν η l) := by
      have := hgthin (topPhase B l - t) fun hl' => hcos.le.trans (hccut hl').le
      rwa [h0, ← show thinBottom B ν η l = posBand B l (topPhase B l - t, 0) from rfl, ← hbot]
        at this
    have hsq := Real.sin_sq_add_cos_sq t
    rw [show Real.cos t = topCos B ν η l from Real.cos_arccos hcI.1.le hcI.2.le] at hsq
    constructor
    · rintro rfl
      simp only [↓reduceIte, coreRadius, R, c] at hc hRdef hre him
      refine ⟨?_, ?_, ?_⟩
      · rw [roundForm_eq, hre, him]
        linear_combination ((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 * hsq
      · rw [thinFamily_slid, range_comp] at hthin
        obtain ⟨z', hz', he⟩ := hthin
        have hzW' : z' ∈ B.window := P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
          (by obtain ⟨u, rfl⟩ := hz'; exact ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩)
        obtain rfl := B.isDisc.injOn (B.window_subset hzW') (B.window_subset hzW) he
        obtain ⟨-, hzero⟩ := (mem_range_profileCurve_iff (by linarith)
          (fun x _ => P.slidProfile_pos x) _).1 hz'
        rw [thinForm, hzero]
        ring
      · have hcut := (lt_cutCos (P.ν_pos) (by linarith)).2
        have h1 := (hccut rfl).trans hcut
        have : 0 ≤ ν * η := mul_nonneg P.ν_pos.le hη.le
        simp only [thinSigma, oldWidth]
        nlinarith
    · rintro rfl
      simp only [B.kept_ne, ↓reduceIte, coreRadius, R, c] at hc hRdef hre him
      refine ⟨?_, ?_, ?_⟩
      · rw [roundForm_eq, hre, him]
        linear_combination ((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 * hsq
      · rw [thinFamily_kept, range_comp, range_roundCurve (by linarith)] at hthin
        obtain ⟨z', hz', he⟩ := hthin
        have hzW' : z' ∈ B.window := by
          have hs := B.range_roundCurve_subset_window
            (a := B.shape.keptLeft + η / 2) (b := B.shape.keptRight + η / 2) (by linarith)
            (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
          rw [range_roundCurve (by linarith)] at hs
          exact hs hz'
        obtain rfl := B.isDisc.injOn (B.window_subset hzW') (B.window_subset hzW) he
        exact hz'
      · have := thinForm_neg_of_between P (u := -t) left_mem_uIcc
        rwa [show z = roundPoint ((B.shape.keptLeft + B.shape.keptRight) / 2)
          ((B.shape.keptRight - B.shape.keptLeft) / 2) B.δ (-t, 0) by
            simp [hzdef, c, R, coreRadius, B.kept_ne]]
  -- the two tests on the pants
  have htest : ∀ l z, (l = B.slid ∨ l = B.kept) → B.chart z = thinBottom B ν η l →
      z ∈ B.window → ∀ᶠ w in 𝓝 z, w ∈ B.window ∧
        (thinForm B ν η w ≠ 0 → roundForm B.shape.oldLeft B.shape.oldRight w ≠ 0 →
          roundForm B.shape.keptLeft B.shape.keptRight w ≠ 0 →
          roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w ≠ 0 →
          0 ≤ n B.slid * ((if thinForm B ν η w < 0 then 1 else 0) -
              (if roundForm B.shape.oldLeft B.shape.oldRight w < 0 then 1 else 0) -
              (if roundForm B.shape.keptLeft B.shape.keptRight w < 0 then 1 else 0)) +
            n B.kept *
              ((if roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w < 0
                then 1 else 0) -
              (if roundForm B.shape.keptLeft B.shape.keptRight w < 0 then 1 else 0))) := by
    intro l z _ hbot hzW
    have hcz : ContinuousAt B.chart z :=
      (B.isDisc.contMDiffOn.continuousOn.mono B.window_subset).continuousAt
        (B.isOpen_window.mem_nhds hzW)
    filter_upwards [B.isOpen_window.eventually_mem hzW,
      hcz.tendsto.eventually ((hUo l).mem_nhds (hbot ▸ hbU l))] with w hwW hwU
    refine ⟨hwW, fun nT nO n0 n1 => ?_⟩
    have := hat _ _ (U l) (hUo l) (hUnn l) hwU (eventually_thinDomain_pants P hwW nT nO n0 n1)
    rw [Fintype.sum_eq_add B.slid B.kept B.kept_ne.symm (fun u hu => by simp [hu.1, hu.2])] at this
    simpa [B.kept_ne] using this
  have hrc : ∀ a b : ℝ, Continuous fun z : ℂ => roundForm a b z := fun a b => by
    unfold roundForm; fun_prop
  -- the slid circle
  have hs1 : n B.slid = 0 := by
    obtain ⟨z, hzW, hbot, hyz, hsl, -⟩ := hz B.slid (Or.inl rfl)
    obtain ⟨hO, hT, hcut⟩ := hsl rfl
    have hTev : ∀ᶠ w in 𝓝 z, thinForm B ν η w =
        roundForm (B.shape.oldLeft + η) (B.shape.oldRight + ν * η) w := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const hcut]
        with w hw
      have := P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hw.le
      rw [thinForm, roundForm_eq]
      unfold slidProfile
      linarith
    have hk : ∀ᶠ w in 𝓝 z, 0 < roundForm B.shape.keptLeft B.shape.keptRight w ∧
        0 < roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) w := by
      rw [roundForm_eq] at hO
      have hx := mem_Icc_of_form_nonpos B.shape.old_lt.le hO.le
      have hpos : ∀ p q : ℝ, B.shape.oldRight < p → B.shape.oldRight < q →
          0 < roundForm p q z := fun p q hp hq => by
        rw [roundForm_eq]
        nlinarith [mul_pos (show 0 < p - z.re by linarith [hx.2])
          (show 0 < q - z.re by linarith [hx.2]), sq_nonneg z.im]
      exact (continuousAt_const.eventually_lt (hrc _ _).continuousAt
          (hpos _ _ B.shape.oldRight_lt (B.shape.oldRight_lt.trans B.shape.kept_lt))).and
        (continuousAt_const.eventually_lt (hrc _ _).continuousAt
          (hpos _ _ (by linarith [B.shape.oldRight_lt])
            (by linarith [B.shape.oldRight_lt, B.shape.kept_lt])))
    obtain ⟨⟨w, ⟨⟨⟨hwW, hw⟩, eT⟩, k0, k1⟩, p1, p2⟩, w', ⟨⟨⟨hwW', hw'⟩, eT'⟩, k0', k1'⟩, q1, q2⟩ :=
      exists_roundForm_signs (a := B.shape.oldLeft) (b := B.shape.oldRight)
        (a' := B.shape.oldLeft + η) (b' := B.shape.oldRight + ν * η)
        (by nlinarith [mul_nonneg P.ν_pos.le hη.le]) hyz hO (hTev.self_of_nhds ▸ hT)
        (((htest B.slid z (Or.inl rfl) hbot hzW).and hTev).and hk)
    have e1 := hw (by rw [eT]; exact p2.ne) p1.ne' k0.ne' k1.ne'
    have e2 := hw' (by rw [eT']; exact q2.ne') q1.ne k0'.ne' k1'.ne'
    rw [eT] at e1
    rw [eT'] at e2
    simp [p2, p1.not_gt, q1, q2.not_gt, k0.not_gt, k1.not_gt, k0'.not_gt, k1'.not_gt] at e1 e2
    omega
  -- the kept circle
  have hk1 : n B.kept = 0 := by
    obtain ⟨z, hzW, hbot, hyz, -, hkp⟩ := hz B.kept (Or.inr rfl)
    obtain ⟨h0, h1, hT⟩ := hkp rfl
    have hTc : Continuous fun z : ℂ => thinForm B ν η z := by
      unfold thinForm
      exact (((Complex.continuous_re.sub continuous_const).mul
        (Complex.continuous_re.sub continuous_const)).mul
        (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
          (Complex.continuous_im.pow 2)
    have hO : 0 < roundForm B.shape.oldLeft B.shape.oldRight z :=
      roundForm_pos_of_lt B.shape.old_lt.le B.shape.oldRight_lt B.shape.kept_lt.le h0.le
    obtain ⟨⟨w, ⟨⟨hwW, hw⟩, eT, eO⟩, p1, p2⟩, w', ⟨⟨hwW', hw'⟩, eT', eO'⟩, q1, q2⟩ :=
      exists_roundForm_signs (a := B.shape.keptLeft) (b := B.shape.keptRight)
        (a' := B.shape.keptLeft + η / 2) (b' := B.shape.keptRight + η / 2) (by linarith) hyz h0 h1
        ((htest B.kept z (Or.inr rfl) hbot hzW).and
          ((hTc.continuousAt.eventually_lt continuousAt_const hT).and
            (continuousAt_const.eventually_lt (hrc _ _).continuousAt hO)))
    have e1 := hw eT.ne eO.ne' p1.ne' p2.ne
    have e2 := hw' eT'.ne eO'.ne' q1.ne q2.ne'
    simp [eT, eT', eO.not_gt, eO'.not_gt, p2, p1.not_gt, q1, q2.not_gt, hs1] at e1 e2
    omega
  funext l
  by_cases hl : l = B.slid ∨ l = B.kept
  · rcases hl with rfl | rfl
    exacts [hs1, hk1]
  · exact hband l hl

end FarFloer.Signs

end
