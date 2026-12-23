/-
Periodic domains of the circles before a slide and the thin family.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates
import Canon.Lemmas.FloerAnalysis.HS.SlideBandClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideModelFiltering

/-!
# The periodic domains of a thin slide

Each thin circle bounds with the circles before the slide: in a band the two graphs bound two
lenses, the two kept circles likewise, and the slid circle bounds the band and the margins with
the old and the kept circle.  The differences of the indicators of the insides are periodic
domains in the window or the band, with coefficient one for their thin circle alone.

## Main results

* `FarFloer.Signs.thinDomain`: the domains.
* `FarFloer.Signs.isSideSum_thinDomain`: at the crossings they are sums of sides.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- The indicator of the inside of a circle before the slide, or of the part below it. -/
def coreSide (l : Fin d) : S → ℤ :=
  if l = B.slid then insideIndicator B.chart B.window B.shape.oldLeft B.shape.oldRight
  else if l = B.kept then insideIndicator B.chart B.window B.shape.keptLeft B.shape.keptRight
  else belowGraph B.shell l (wave 0)

/-- The indicator of the inside of a thin circle, or of the part below it. -/
def thinSide (ν η : ℝ) (l : Fin d) : S → ℤ :=
  if l = B.slid then insideIndicator (B.chart ∘ profileMap (slidProfile B ν η))
    (profileMap (slidProfile B ν η) ⁻¹' B.window) (B.shape.oldLeft + η) (B.shape.keptRight + η)
  else if l = B.kept then insideIndicator B.chart B.window (B.shape.keptLeft + η / 2)
    (B.shape.keptRight + η / 2)
  else belowGraph B.shell l (wave (η, 0))

/-- The domain of the thin circle `l`. -/
def thinDomain (ν η : ℝ) (l : Fin d) (y : S) : ℤ :=
  thinSide B ν η l y - coreSide B l y - if l = B.slid then coreSide B B.kept y else 0

/-- The sign of the thin slid circle at a point of the plane. -/
def thinForm (ν η : ℝ) (z : ℂ) : ℝ :=
  (z.re - (B.shape.oldLeft + η)) * (z.re - (B.shape.keptRight + η)) * slidProfile B ν η z.re +
    z.im ^ 2

variable {B}

omit [CompactSpace S] in
/-- A core has the range of the middle of its band. -/
theorem range_bandCurve_shell_zero (l : Fin d) :
    range (bandCurve B.shell 0 l) = range (B.coreCurve l) :=
  (B.isBandFamily_shell.range_bandCurve_zero l).trans (B.range_coreCurve l).symm

variable {ν η : ℝ} (P : IsThinParam B ν η)
include P

/-- The scaled chart of the thin slid circle is a disc. -/
theorem isDisc_thinChart : BP.IsDisc (B.chart ∘ profileMap (slidProfile B ν η))
    (profileMap (slidProfile B ν η) ⁻¹' B.window) := by
  have h := isDisc_comp_profileMap (B.isDisc.mono B.isOpen_window B.window_subset)
    P.contDiff_slidProfile
  rwa [inter_eq_right.2 fun z _ => P.slidProfile_pos z.re] at h

/-- The value of the indicator of the thin slid circle in the window. -/
theorem thinSide_slid_apply {z : ℂ} (hz : z ∈ B.window) :
    thinSide B ν η B.slid (B.chart z) = if thinForm B ν η z < 0 then 1 else 0 := by
  set k := slidProfile B ν η
  have hs : 0 < √(k z.re) := Real.sqrt_pos.2 (P.slidProfile_pos z.re)
  set w : ℂ := ⟨z.re, z.im / √(k z.re)⟩
  have hw : profileMap k w = z := Complex.ext (by simp [w]) (by simp [w, hs.ne'])
  have hwO : w ∈ profileMap k ⁻¹' B.window := by rwa [mem_preimage, hw]
  rw [thinSide, if_pos rfl]
  have h := insideIndicator_apply (a := B.shape.oldLeft + η) (b := B.shape.keptRight + η)
    (isDisc_thinChart P).injOn hwO
  rw [comp_apply, hw] at h
  refine h.trans (if_congr ?_ rfl rfl)
  have e : thinForm B ν η z =
      k z.re * roundForm (B.shape.oldLeft + η) (B.shape.keptRight + η) w := by
    have hk2 : √(k z.re) ^ 2 = k z.re := Real.sq_sqrt (P.slidProfile_pos z.re).le
    have hk0 : k z.re ≠ 0 := (P.slidProfile_pos z.re).ne'
    rw [roundForm_eq]
    simp only [w, div_pow, hk2]
    rw [mul_add, mul_div_cancel₀ _ hk0]
    simp only [thinForm, k]
    ring
  rw [e]
  exact ⟨fun h => mul_neg_of_pos_of_neg (P.slidProfile_pos z.re) h,
    fun h => neg_of_mul_neg_right h (P.slidProfile_pos z.re).le⟩

/-- Inside the thin slid circle or on it is inside the round circle on the same diameter. -/
theorem roundForm_le_of_thinForm {z : ℂ} (h : thinForm B ν η z ≤ 0) :
    roundForm (B.shape.oldLeft + η) (B.shape.keptRight + η) z ≤ 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le
  rw [thinForm] at h
  have hk := P.slidProfile_pos z.re
  have hI : z.re ∈ Icc (B.shape.oldLeft + η) (B.shape.keptRight + η) := by
    constructor <;> by_contra! hc
    · nlinarith [mul_pos (mul_pos (show 0 < B.shape.oldLeft + η - z.re by linarith)
        (show 0 < B.shape.keptRight + η - z.re by linarith)) hk]
    · nlinarith [mul_pos (mul_pos (show 0 < z.re - (B.shape.oldLeft + η) by linarith)
        (show 0 < z.re - (B.shape.keptRight + η) by linarith)) hk]
  have := P.mul_slidProfile_le hI
  rw [roundForm_eq]
  linarith

omit P in
/-- A point strictly inside a round circle has its abscissa between the ends. -/
theorem re_mem_Icc_of_roundForm_neg {a b : ℝ} (hab : a ≤ b) {z : ℂ} (h : roundForm a b z < 0) :
    z.re ∈ Icc a b ∧ z.im ^ 2 < (z.re - a) * (b - z.re) := by
  rw [roundForm_eq] at h
  exact ⟨mem_Icc_of_form_nonpos hab h.le, by linarith⟩

/-- Inside the kept circle is inside the thin slid circle and outside the old one. -/
theorem thinForm_neg_of_kept {z : ℂ}
    (h : roundForm B.shape.keptLeft B.shape.keptRight z < 0) :
    thinForm B ν η z < 0 ∧ 0 < roundForm B.shape.oldLeft B.shape.oldRight z := by
  obtain ⟨hI, him⟩ := re_mem_Icc_of_roundForm_neg B.shape.kept_lt.le h
  have := P.η_pos
  have hlt := P.lt_slid_of_kept (p := B.shape.keptLeft) (q := B.shape.keptRight) (by linarith)
    le_rfl (by linarith) hI
  refine ⟨by rw [thinForm]; linarith, ?_⟩
  exact roundForm_pos_of_lt B.shape.old_lt.le B.shape.oldRight_lt B.shape.kept_lt.le h.le

/-- Well inside the old circle is inside the thin slid circle. -/
theorem thinForm_neg_of_old {z : ℂ}
    (h : roundForm (B.shape.oldLeft + 8 * B.δ) (B.shape.oldRight - 8 * B.δ) z < 0) :
    thinForm B ν η z < 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth] at b1
  obtain ⟨hI, him⟩ := re_mem_Icc_of_roundForm_neg (by linarith) h
  have := P.lt_slid_of_old hI
  rw [thinForm]
  linarith

/-- In the window the indicators of the circles on the pants are sides. -/
theorem isSideIndicator_pants {l : Fin d} (hl : l = B.slid ∨ l = B.kept) :
    IsSideIndicator (B.chart '' B.window) (range (B.coreCurve l)) (coreSide B l) ∧
      IsSideIndicator (B.chart '' B.window) (range (thinFamily B ν η l)) (thinSide B ν η l) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hdisc := B.isDisc.mono B.isOpen_window B.window_subset
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      IsSideIndicator (B.chart '' B.window) (B.chart '' roundCircle a b)
        (insideIndicator B.chart B.window a b) := fun {a b} hab ha hb => by
    have h := isSideIndicator_insideIndicator hdisc B.isOpen_window subset_rfl hab
    rwa [inter_eq_left.2 (range_roundCurve hab ▸ B.range_roundCurve_subset_window hab ha hb)] at h
  rcases hl with rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [range_coreCurve_round.1, coreSide, if_pos rfl]
      exact hround B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
        (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    · have h := isSideIndicator_insideIndicator (isDisc_thinChart P)
        (isDisc_thinChart P).isOpen subset_rfl
        (show B.shape.oldLeft + η < B.shape.keptRight + η by linarith)
      rw [thinSide, if_pos rfl, thinFamily_slid, thinCurve, ← comp_assoc, range_comp,
        range_roundCurve (by linarith)]
      have hsub : roundCircle (B.shape.oldLeft + η) (B.shape.keptRight + η) ⊆
          profileMap (slidProfile B ν η) ⁻¹' B.window := fun w hw => by
        refine P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩ ?_
        rw [← range_roundCurve (by linarith)] at hw
        obtain ⟨u, rfl⟩ := hw
        exact ⟨u, by simp [movingProfile, profileMap]⟩
      rw [inter_eq_left.2 hsub] at h
      convert h using 1
      rw [image_comp, image_preimage_eq_of_subset]
      intro z _
      exact ⟨⟨z.re, z.im / √(slidProfile B ν η z.re)⟩, Complex.ext (by simp) (by
        simp [(Real.sqrt_pos.2 (P.slidProfile_pos z.re)).ne'])⟩
  · refine ⟨?_, ?_⟩
    · rw [range_coreCurve_round.2, coreSide, if_neg B.kept_ne, if_pos rfl]
      exact hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)
    · rw [thinFamily_kept, thinSide, if_neg B.kept_ne, if_pos rfl, range_comp,
        range_roundCurve (by linarith)]
      exact hround (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)

/-- In a band off the pants the parts below are sides. -/
theorem isSideIndicator_band {l : Fin d} (hs : l ≠ B.slid) (hk : l ≠ B.kept) :
    IsSideIndicator (B.shell l '' bandStrip) (range (B.coreCurve l)) (coreSide B l) ∧
      IsSideIndicator (B.shell l '' bandStrip) (range (thinFamily B ν η l)) (thinSide B ν η l) := by
  have hside : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 → IsSideIndicator (B.shell l '' bandStrip)
      (range (bandCurve B.shell v l)) (belowGraph B.shell l (wave v)) := fun v hv => by
    rw [B.isBandFamily_shell.range_bandCurve]
    exact isSideIndicator_belowGraph B.isBandFamily_shell.isBandSystem (periodic_wave v)
      (contDiff_wave v).continuous fun θ => abs_lt.1 ((abs_wave_le v θ).trans_lt hv)
  rw [thinFamily_other B ν η hs hk, coreSide, thinSide, if_neg hs, if_neg hk, if_neg hs, if_neg hk]
  refine ⟨?_, hside (η, 0) (by simp [abs_of_pos P.η_pos, P.η_lt])⟩
  rw [← range_bandCurve_shell_zero]
  exact hside 0 (by simp)

omit P [CompactSpace S] in
/-- Where a band or the window is left, the indicators of its circles are zero. -/
theorem side_eq_zero {y : S} (l : Fin d) :
    ((l = B.slid ∨ l = B.kept) → y ∉ B.chart '' B.window →
      coreSide B l y = 0 ∧ thinSide B ν η l y = 0) ∧
    (¬(l = B.slid ∨ l = B.kept) → y ∉ B.shell l '' bandStrip →
      coreSide B l y = 0 ∧ thinSide B ν η l y = 0) := by
  constructor
  · intro hl hy
    have hins : ∀ a b, insideIndicator B.chart B.window a b y = 0 := fun a b =>
      indicator_of_notMem (fun hm => hy (image_mono (fun z hz => hz.1) hm)) _
    rcases hl with rfl | rfl
    · simp only [coreSide, thinSide, ↓reduceIte, hins, true_and]
      refine indicator_of_notMem (fun hm => hy ?_) _
      obtain ⟨w, hw, rfl⟩ := hm
      exact mem_image_of_mem _ hw.1
    · simp [coreSide, thinSide, B.kept_ne, hins]
  · intro hl hy
    have hbel : ∀ f, belowGraph B.shell l f y = 0 := fun f =>
      indicator_of_notMem (fun hm => hy (image_mono (fun q hq => hq.1) hm)) _
    simp [coreSide, thinSide, (not_or.1 hl).1, (not_or.1 hl).2, hbel]

omit P [CompactSpace S] in
/-- A thin domain is zero off its band or off the window. -/
theorem thinDomain_eq_zero {y : S} (l : Fin d) :
    ((l = B.slid ∨ l = B.kept) → y ∉ B.chart '' B.window → thinDomain B ν η l y = 0) ∧
    (¬(l = B.slid ∨ l = B.kept) → y ∉ B.shell l '' bandStrip → thinDomain B ν η l y = 0) := by
  refine ⟨fun hl hy => ?_, fun hl hy => ?_⟩
  · simp [thinDomain, ((side_eq_zero (ν := ν) (η := η) l).1 hl hy).1,
      ((side_eq_zero (ν := ν) (η := η) l).1 hl hy).2,
      ((side_eq_zero (ν := ν) (η := η) B.kept).1 (Or.inr rfl) hy).1]
  · simp [thinDomain, ((side_eq_zero (ν := ν) (η := η) l).2 hl hy).1,
      ((side_eq_zero (ν := ν) (η := η) l).2 hl hy).2, (not_or.1 hl).1]

/-- The pants and the bands hold their circles. -/
theorem range_subset_pants {l : Fin d} :
    ((l = B.slid ∨ l = B.kept) → range (B.coreCurve l) ⊆ B.chart '' B.window ∧
      range (thinFamily B ν η l) ⊆ B.chart '' B.window) ∧
    (¬(l = B.slid ∨ l = B.kept) → (range (B.coreCurve l) ⊆ B.shell l '' bandStrip ∧
      range (thinFamily B ν η l) ⊆ B.shell l '' bandStrip) ∧
        Disjoint (B.shell l '' bandStrip) (B.chart '' B.window)) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hround : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) → b ∈ B.shape.axis (8 * B.δ) →
      B.chart '' roundCircle a b ⊆ B.chart '' B.window := fun {a b} hab ha hb =>
    image_mono (range_roundCurve hab ▸ B.range_roundCurve_subset_window hab ha hb)
  constructor
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [range_coreCurve_round.1]
        exact hround B.shape.old_lt (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      · rw [thinFamily_slid, range_comp]
        refine image_mono ?_
        rintro _ ⟨u, rfl⟩
        exact P.range_thinCurve_subset (s := 1) ⟨zero_le_one, le_rfl⟩
          ⟨u, by simp [thinCurve, movingProfile, profileMap]⟩
    · refine ⟨?_, ?_⟩
      · rw [range_coreCurve_round.2]
        exact hround B.shape.kept_lt (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          (Or.inr ⟨by linarith, by linarith⟩)
      · rw [thinFamily_kept, range_comp, range_roundCurve (by linarith)]
        exact hround (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          (Or.inr ⟨by linarith, by linarith⟩)
  · intro hl
    have hgr : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 →
        range (bandCurve B.shell v l) ⊆ B.shell l '' bandStrip := fun v hv => by
      rw [B.isBandFamily_shell.range_bandCurve]
      rintro _ ⟨θ, rfl⟩
      exact mem_image_of_mem _ ⟨mem_univ _, abs_lt.1 ((abs_wave_le v θ).trans_lt hv)⟩
    refine ⟨⟨?_, ?_⟩, disjoint_left.2 ?_⟩
    · rw [← range_bandCurve_shell_zero]
      exact hgr 0 (by simp)
    · rw [thinFamily_other B ν η (not_or.1 hl).1 (not_or.1 hl).2]
      exact hgr (η, 0) (by simp [abs_of_pos P.η_pos, P.η_lt])
    · rintro _ ⟨q, hq, rfl⟩
      exact B.shell_window l (not_or.1 hl).2 (not_or.1 hl).1 q (abs_lt.2 hq.2)

/-- **A thin domain vanishes outside a closed part** of the window or of its band. -/
theorem exists_support_thinDomain (l : Fin d) :
    ∃ T K' : Set S, IsOpen T ∧ IsClosed K' ∧ K' ⊆ T ∧
      (T = B.chart '' B.window ∧ (l = B.slid ∨ l = B.kept) ∨
        T = B.shell l '' bandStrip ∧ ¬(l = B.slid ∨ l = B.kept)) ∧
      ∀ y ∉ K', y ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) →
        thinDomain B ν η l y = 0 := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have := P.η_le; have := P.η_pos
  have hcore : ∀ {a b : ℝ} {z : ℂ}, a ≤ b → B.shape.outLeft - 8 * B.δ ≤ a →
      b ≤ B.shape.outRight + 8 * B.δ → roundForm a b z ≤ 0 →
      roundForm (B.shape.outLeft - 8 * B.δ) (B.shape.outRight + 8 * B.δ) z ≤ 0 :=
    fun {a b z} hab ha hb h => by
      rw [roundForm_eq] at h ⊢
      have hI := mem_Icc_of_form_nonpos hab h
      nlinarith [hI.1, hI.2, sq_nonneg z.im]
  by_cases hl : l = B.slid ∨ l = B.kept
  swap
  · refine ⟨B.shell l '' bandStrip, B.shell l '' (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-η) η),
      B.isBandFamily_shell.isBandSystem.isOpen_image l bandStrip (isOpen_univ.prod isOpen_Ioo)
        subset_rfl,
      ((isCompact_Icc.prod isCompact_Icc).image
        (B.isBandFamily_shell.isBandSystem.continuous l)).isClosed,
      image_mono fun q hq => ⟨mem_univ _, by linarith [hq.2.1, P.η_lt],
        by linarith [hq.2.2, P.η_lt]⟩, Or.inr ⟨rfl, hl⟩, fun y hy _ => ?_⟩
    by_cases hyT : y ∈ B.shell l '' bandStrip
    swap
    · exact (thinDomain_eq_zero l).2 hl hyT
    obtain ⟨⟨t, s⟩, hq, rfl⟩ := hyT
    have hs : ¬|s| ≤ η := fun hs => hy ⟨(toIcoMod Real.two_pi_pos 0 t, s),
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), abs_le.1 hs⟩, by
        have hper := (B.isBandFamily_shell.isBandSystem.periodic l s).sub_zsmul_eq (x := t)
          (toIcoDiv Real.two_pi_pos 0 t)
        simpa only [toIcoMod] using hper⟩
    simp only [thinDomain, coreSide, thinSide, (not_or.1 hl).1, (not_or.1 hl).2, if_false,
      belowGraph_apply B.isBandFamily_shell.isBandSystem (periodic_wave _) hq, sub_zero]
    have hw : |wave (η, 0) t| ≤ η := by
      simpa [abs_of_pos P.η_pos] using abs_wave_le (η, 0) t
    have h0 : wave 0 t = 0 := by simp [wave]
    rw [h0]
    obtain ⟨hw1, hw2⟩ := abs_le.1 hw
    rcases lt_abs.1 (not_le.1 hs) with h | h
    · rw [if_neg (by linarith), if_neg (by linarith), sub_self]
    · rw [if_pos (by linarith), if_pos (by linarith), sub_self]
  -- where the domains of the pants may be non-zero
  set O : ℂ → ℝ := roundForm B.shape.oldLeft B.shape.oldRight
  set k₀ : ℂ → ℝ := roundForm B.shape.keptLeft B.shape.keptRight
  set k₁ : ℂ → ℝ := roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2)
  set T : ℂ → ℝ := thinForm B ν η
  set fill : Set ℂ := {z | (T z ≤ 0 ∨ O z ≤ 0) ∧ (0 ≤ O z ∨ 0 ≤ T z) ∧ 0 ≤ k₀ z} ∪
    {z | (k₀ z ≤ 0 ∨ k₁ z ≤ 0) ∧ (0 ≤ k₀ z ∨ 0 ≤ k₁ z)}
  have hsub : fill ⊆ (B.shape.enlarge B.small).pants := by
    rintro z (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) <;>
      refine ⟨?_, le_of_not_gt fun hn => ?_, le_of_not_gt fun hn => ?_⟩ <;>
        simp only [PantsShape.enlarge] at *
    · rcases h1 with h | h
      · exact hcore (by linarith) (by linarith) (by linarith) (roundForm_le_of_thinForm P h)
      · exact hcore B.shape.old_lt.le (by linarith) (by linarith) h
    · exact (h2.elim (fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith)
        (by linarith) hn)) fun h => not_lt.2 h (thinForm_neg_of_old P hn))
    · exact not_lt.2 h3 (roundForm_neg_of_subset (by linarith) (by linarith) (by linarith) hn)
    · rcases h1 with h | h
      · exact hcore B.shape.kept_lt.le (by linarith) (by linarith) h
      · exact hcore (by linarith) (by linarith) (by linarith) h
    · obtain ⟨hI, -⟩ := re_mem_Icc_of_roundForm_neg (by linarith) hn
      rcases h1 with h | h
      · simp only [k₀, roundForm_eq] at h
        linarith [(mem_Icc_of_form_nonpos B.shape.kept_lt.le h).1, hI.2]
      · simp only [k₁, roundForm_eq] at h
        linarith [(mem_Icc_of_form_nonpos (by linarith) h).1, hI.2]
    · exact h2.elim
        (fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith) (by linarith) hn))
        fun h => not_lt.2 h (roundForm_neg_of_subset (by linarith) (by linarith) (by linarith) hn)
  have hTc : Continuous T := by
    unfold T thinForm
    exact (((Complex.continuous_re.sub continuous_const).mul
      (Complex.continuous_re.sub continuous_const)).mul
      (P.contDiff_slidProfile.continuous.comp Complex.continuous_re)).add
        (Complex.continuous_im.pow 2)
  have hOc : Continuous O := by unfold O roundForm; fun_prop
  have hk₀ : Continuous k₀ := by unfold k₀ roundForm; fun_prop
  have hk₁ : Continuous k₁ := by unfold k₁ roundForm; fun_prop
  have hfill : IsCompact fill := by
    refine (PantsShape.isCompact_pants _).of_isClosed_subset ?_ hsub
    simp only [fill, ofPred_and, ofPred_or]
    exact ((((isClosed_le hTc continuous_const).union (isClosed_le hOc continuous_const)).inter
      (((isClosed_le continuous_const hOc).union (isClosed_le continuous_const hTc)).inter
        (isClosed_le continuous_const hk₀)))).union
      (((isClosed_le hk₀ continuous_const).union (isClosed_le hk₁ continuous_const)).inter
        ((isClosed_le continuous_const hk₀).union (isClosed_le continuous_const hk₁)))
  have hW : fill ⊆ B.window := hsub.trans B.enlarge_subset
  refine ⟨B.chart '' B.window, B.chart '' fill, B.isDisc.isOpen_image B.isOpen_window
    B.window_subset, (hfill.image_of_continuousOn (B.isDisc.contMDiffOn.continuousOn.mono
      (hW.trans B.window_subset))).isClosed, image_mono hW, Or.inl ⟨rfl, hl⟩, fun y hy hyC => ?_⟩
  by_cases hyT : y ∈ B.chart '' B.window
  swap
  · exact (thinDomain_eq_zero l).1 hl hyT
  obtain ⟨z, hz, rfl⟩ := hyT
  have hzf : z ∉ fill := fun h => hy (mem_image_of_mem _ h)
  obtain ⟨hz1, hz2⟩ := not_or.1 (show ¬(((T z ≤ 0 ∨ O z ≤ 0) ∧ (0 ≤ O z ∨ 0 ≤ T z) ∧ 0 ≤ k₀ z) ∨
    ((k₀ z ≤ 0 ∨ k₁ z ≤ 0) ∧ (0 ≤ k₀ z ∨ 0 ≤ k₁ z))) from hzf)
  have hval : ∀ a b, insideIndicator B.chart B.window a b (B.chart z) =
      if roundForm a b z < 0 then 1 else 0 := fun a b =>
    insideIndicator_apply (B.isDisc.injOn.mono B.window_subset) hz
  rcases hl with rfl | rfl
  · simp only [thinDomain, ↓reduceIte, thinSide_slid_apply P hz, coreSide, B.kept_ne, hval]
    change (if T z < 0 then (1 : ℤ) else 0) - (if O z < 0 then 1 else 0) -
      (if k₀ z < 0 then 1 else 0) = 0
    by_cases hk : k₀ z < 0
    · obtain ⟨hT, hO⟩ := thinForm_neg_of_kept P hk
      rw [if_pos hk, if_pos hT, if_neg hO.not_gt]
      rfl
    rw [if_neg hk, sub_zero, sub_eq_zero]
    by_cases h1 : T z ≤ 0 ∨ O z ≤ 0
    · obtain ⟨hO, hT⟩ : O z < 0 ∧ T z < 0 := by
        by_contra h
        refine hz1 ⟨h1, ?_, not_lt.1 hk⟩
        rcases not_and_or.1 h with h | h
        exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)]
      rw [if_pos hT, if_pos hO]
    · obtain ⟨h, h'⟩ := not_or.1 h1
      rw [if_neg (fun e => h e.le), if_neg (fun e => h' e.le)]
  · simp only [thinDomain, thinSide, coreSide, B.kept_ne, ↓reduceIte, hval, sub_zero]
    change (if k₁ z < 0 then (1 : ℤ) else 0) - (if k₀ z < 0 then 1 else 0) = 0
    rw [sub_eq_zero]
    by_cases h1 : k₀ z ≤ 0 ∨ k₁ z ≤ 0
    · obtain ⟨h, h'⟩ : k₀ z < 0 ∧ k₁ z < 0 := by
        by_contra h
        refine hz2 ⟨h1, ?_⟩
        rcases not_and_or.1 h with h | h
        exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)]
      rw [if_pos h', if_pos h]
    · obtain ⟨h, h'⟩ := not_or.1 h1
      rw [if_neg (fun e => h' e.le), if_neg (fun e => h e.le)]

omit P [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- In the window and the bands the indicators are locally constant off their circles. -/
theorem eventually_side_eq {T C : Set S} {g : S → ℤ} (hT : IsOpen T)
    (hg : IsSideIndicator T C g) (hC : IsClosed C) {y : S} (hy : y ∈ T) (hy' : y ∉ C) :
    ∀ᶠ y' in 𝓝 y, g y' = g y :=
  (hg.continuousOn.continuousAt ((hT.sdiff hC).mem_nhds ⟨hy, hy'⟩)).eventually_mem
    ((isOpen_discrete {g y}).mem_nhds rfl)

omit P [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- An indicator of a side stays one on a smaller open set. -/
theorem isSideIndicator_inter {T C U : Set S} {g : S → ℤ}
    (hg : IsSideIndicator T C g) (hU : IsOpen U) : IsSideIndicator (T ∩ U) C g := by
  refine ⟨hg.continuousOn.mono fun y hy => ⟨hy.1.1, hy.2⟩,
    fun y hy => hg.eq_zero_or_one y ⟨hy.1.1, hy.2⟩, fun q hq => ?_, fun q hq => ?_⟩ <;>
    rw [mem_closure_iff_nhds] <;> intro V hV
  · obtain ⟨y, ⟨hyV, hyU⟩, hy, hy'⟩ := mem_closure_iff_nhds.1
      (hg.mem_closure_one q ⟨hq.1, hq.2.1⟩) _ (inter_mem hV (hU.mem_nhds hq.2.2))
    exact ⟨y, hyV, ⟨⟨hy.1, hyU⟩, hy.2⟩, hy'⟩
  · obtain ⟨y, ⟨hyV, hyU⟩, hy, hy'⟩ := mem_closure_iff_nhds.1
      (hg.mem_closure_zero q ⟨hq.1, hq.2.1⟩) _ (inter_mem hV (hU.mem_nhds hq.2.2))
    exact ⟨y, hyV, ⟨⟨hy.1, hyU⟩, hy.2⟩, hy'⟩

variable (hc : CurveFamily.IsCurveFamily (thinFamily B ν η))
  (hb : CurveFamily.IsCurveFamily B.coreCurve)
include hc hb

/-- **The thin domains are locally constant off the circles.** -/
theorem eventually_thinDomain_eq (l : Fin d) {y : S}
    (hy : y ∈ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η)) :
    ∀ᶠ y' in 𝓝 y, thinDomain B ν η l y' = thinDomain B ν η l y := by
  obtain ⟨T, K', hT, hK, hKT, hcase, hzero⟩ := exists_support_thinDomain P l
  have hC : IsClosed (circleSet B.coreCurve ∪ circleSet (thinFamily B ν η)) :=
    (isClosed_iUnion_of_finite fun k => hb.isClosed_range k).union
      (isClosed_iUnion_of_finite fun k => hc.isClosed_range k)
  refine eventually_eq_of_support hC hT hK hKT (fun x hx => ?_) hzero hy
  have hoff : ∀ u, x ∉ range (B.coreCurve u) ∧ x ∉ range (thinFamily B ν η u) := fun u =>
    ⟨fun h => hx.2 (Or.inl (mem_iUnion.2 ⟨u, h⟩)), fun h => hx.2 (Or.inr (mem_iUnion.2 ⟨u, h⟩))⟩
  refine (continuousAt_const (y := thinDomain B ν η l x)).congr ?_ |>.continuousWithinAt
  have hev : ∀ u, (u = B.slid ∨ u = B.kept) → l = B.slid ∨ l = B.kept →
      ∀ᶠ x' in 𝓝 x, coreSide B u x' = coreSide B u x ∧
        thinSide B ν η u x' = thinSide B ν η u x := fun u hu hl => by
    obtain ⟨rfl, -⟩ := hcase.resolve_right fun h => h.2 hl
    exact (eventually_side_eq hT (isSideIndicator_pants P hu).1 (hb.isClosed_range u) hx.1
      (hoff u).1).and (eventually_side_eq hT (isSideIndicator_pants P hu).2 (hc.isClosed_range u)
      hx.1 (hoff u).2)
  rcases hcase with ⟨hTe, hl⟩ | ⟨hTe, hl⟩
  · filter_upwards [hev l hl hl, hev B.kept (Or.inr rfl) hl] with x' h h'
    simp only [thinDomain, h.1, h.2, h'.1]
  · subst hTe
    obtain ⟨hls, hlk⟩ := not_or.1 hl
    filter_upwards [eventually_side_eq hT (isSideIndicator_band P hls hlk).1 (hb.isClosed_range l)
      hx.1 (hoff l).1, eventually_side_eq hT (isSideIndicator_band P hls hlk).2
      (hc.isClosed_range l) hx.1 (hoff l).2] with x' h h'
    simp only [thinDomain, h, h', hls, if_false]

/-- **At a crossing a thin domain is a sum of sides**, with coefficient one for its thin circle
alone. -/
theorem isSideSum_thinDomain (l i j : Fin d) {p : S} (hi : p ∈ range (B.coreCurve i))
    (hj : p ∈ range (thinFamily B ν η j)) :
    ∃ e n, IsSideSum B.coreCurve (thinFamily B ν η) (thinDomain B ν η l) i j p e n
      ((Pi.single l 1 : Fin d → ℤ) j) := by
  have hopen : IsOpen (B.chart '' B.window) :=
    B.isDisc.isOpen_image B.isOpen_window B.window_subset
  by_cases hip : i = B.slid ∨ i = B.kept
  · have hpW := ((range_subset_pants P).1 hip).1 hi
    have hjp : j = B.slid ∨ j = B.kept := by_contra fun h => disjoint_left.1
      ((range_subset_pants P (l := j)).2 h).2 (((range_subset_pants P).2 h).1.2 hj) hpW
    obtain ⟨hgi, -⟩ := isSideIndicator_pants P hip
    obtain ⟨-, hhj⟩ := isSideIndicator_pants P hjp
    by_cases hl : l = B.slid ∨ l = B.kept
    swap
    · refine ⟨0, 0, _, _, _, hopen, hpW, hi, hj, hgi, hhj, fun y hy _ _ => ?_⟩
      rw [(thinDomain_eq_zero l).2 hl
          (fun h => disjoint_left.1 ((range_subset_pants P (l := l)).2 hl).2 h hy),
        Pi.single_eq_of_ne (fun e : j = l => hl (by rw [← e]; exact hjp))]
      ring
    -- the circles that are not at the crossing
    set g : S → ℤ := fun y =>
      thinSide B ν η l y - (Pi.single l 1 : Fin d → ℤ) j * thinSide B ν η j y -
        (coreSide B l y - (if l = i then 1 else 0) * coreSide B i y) -
        if l = B.slid then coreSide B B.kept y - (if B.kept = i then 1 else 0) * coreSide B i y
        else 0
    have hcore : ∀ u, (u = B.slid ∨ u = B.kept) → ∀ᶠ y in 𝓝 p,
        coreSide B u y - (if u = i then 1 else 0) * coreSide B i y =
          coreSide B u p - (if u = i then 1 else 0) * coreSide B i p := fun u hu => by
      by_cases he : u = i
      · subst he
        exact Eventually.of_forall fun y => by simp
      filter_upwards [eventually_side_eq hopen (isSideIndicator_pants P hu).1 (hb.isClosed_range u)
        hpW fun h => disjoint_left.1 (hb.disjoint he) h hi] with y hy
      simp [he, hy]
    have hg : ∀ᶠ y in 𝓝 p, g y = g p := by
      have hthin : ∀ᶠ y in 𝓝 p,
          thinSide B ν η l y - (Pi.single l 1 : Fin d → ℤ) j * thinSide B ν η j y =
            thinSide B ν η l p - (Pi.single l 1 : Fin d → ℤ) j * thinSide B ν η j p := by
        by_cases he : j = l
        · subst he
          exact Eventually.of_forall fun y => by simp
        filter_upwards [eventually_side_eq hopen (isSideIndicator_pants P hl).2
          (hc.isClosed_range l) hpW fun h => disjoint_left.1 (hc.disjoint he) hj h] with y hy
        simp [Pi.single_eq_of_ne he, hy]
      filter_upwards [hthin, hcore l hl, hcore B.kept (Or.inr rfl)] with y h h' h''
      simp only [g, h, h', h'']
    obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hg
    refine ⟨g p, -(if l = i then 1 else 0) - (if l = B.slid ∧ B.kept = i then 1 else 0),
      B.chart '' B.window ∩ U, coreSide B i, thinSide B ν η j,
      hopen.inter hUo, ⟨hpW, hpU⟩, hi, hj, isSideIndicator_inter hgi hUo,
      isSideIndicator_inter hhj hUo, fun y hy _ _ => ?_⟩
    rw [← hU y hy.2]
    simp only [g, thinDomain]
    by_cases hs : l = B.slid
    · subst hs; simp only [↓reduceIte, true_and]; ring
    · simp only [hs, ↓reduceIte, false_and]; ring
  · have hband := (range_subset_pants P (l := i)).2 hip
    have hpT := hband.1.1 hi
    have hjp : ¬(j = B.slid ∨ j = B.kept) := fun h =>
      disjoint_left.1 hband.2 hpT (((range_subset_pants P).1 h).2 hj)
    obtain rfl : i = j := by
      obtain ⟨q, hq, he⟩ := hpT
      obtain ⟨q', hq', he'⟩ := ((range_subset_pants P (l := j)).2 hjp).1.2 hj
      exact (B.isBandFamily_shell.isBandSystem.eq_of_apply_eq i j q q' hq hq' (he.trans he'.symm)).1
    obtain ⟨hgi, hhi⟩ := isSideIndicator_band P (not_or.1 hip).1 (not_or.1 hip).2
    have hopenB : IsOpen (B.shell i '' bandStrip) :=
      B.isBandFamily_shell.isBandSystem.isOpen_image i bandStrip (isOpen_univ.prod isOpen_Ioo)
        subset_rfl
    by_cases hl : l = i
    · subst hl
      refine ⟨0, -1, _, _, _, hopenB, hpT, hi, hj, hgi, hhi, fun y _ _ _ => ?_⟩
      simp only [thinDomain, (not_or.1 hip).1, if_false, Pi.single_eq_same]
      ring
    · refine ⟨0, 0, _, _, _, hopenB, hpT, hi, hj, hgi, hhi, fun y hy _ _ => ?_⟩
      have hzero : thinDomain B ν η l y = 0 := by
        by_cases hlp : l = B.slid ∨ l = B.kept
        · exact (thinDomain_eq_zero l).1 hlp (disjoint_left.1 hband.2 hy)
        · refine (thinDomain_eq_zero l).2 hlp fun h => hl ?_
          obtain ⟨q, hq, he⟩ := h
          obtain ⟨q', hq', he'⟩ := hy
          exact (B.isBandFamily_shell.isBandSystem.eq_of_apply_eq l i q q' hq hq'
            (he.trans he'.symm)).1
      rw [hzero, Pi.single_eq_of_ne (Ne.symm hl)]
      ring

end FarFloer.Signs

end
