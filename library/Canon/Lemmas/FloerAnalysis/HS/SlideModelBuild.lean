/-
The families built from a base are in the position of a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.SlideCore
import Canon.Lemmas.FloerAnalysis.HS.SlideModel

/-!
# The model of a base

With any first family the cores, the slid family and small translates of a base are in the
position of a handleslide: the ends of the round circles, the heights of the graphs, the marks
on the axis and the core are explicit.

## Main results

* `FloerAnalysis.HS.SlideBase.slideModel`: the position.
-/

noncomputable section

open Set Function Filter Topology
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- The ends of a translate of a circle, with the distance `x` of the centres; it crosses the
circle at the distance `a` left of the centre. -/
theorem translate_ends_offset {l r x a : ℝ} (hlr : l < r) (ha : 0 ≤ a) (ha' : a < (r - l) / 2)
    (hx : 0 < x) :
    (l < (l + r) / 2 + x - Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) ∧
      (l + r) / 2 + x - Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) ≤ l + x) ∧
      r + x ≤ (l + r) / 2 + x + Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) ∧
        (l + r) / 2 + x + Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) < r + 2 * x := by
  have hR : 0 < (r - l) / 2 := div_pos (sub_pos.2 hlr) zero_lt_two
  have h1 : (r - l) / 2 ≤ Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : Real.sqrt (((r - l) / 2) ^ 2 + 2 * a * x + x ^ 2) < (r - l) / 2 + x := by
    rw [Real.sqrt_lt (by nlinarith) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right ha' hx]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The ends of a translate that crosses the circle at its top. -/
theorem translate_ends {l r x : ℝ} (hlr : l < r) (hx : 0 < x) :
    (l < (l + r) / 2 + x - Real.sqrt (((r - l) / 2) ^ 2 + x ^ 2) ∧
      (l + r) / 2 + x - Real.sqrt (((r - l) / 2) ^ 2 + x ^ 2) ≤ l + x) ∧
      r + x ≤ (l + r) / 2 + x + Real.sqrt (((r - l) / 2) ^ 2 + x ^ 2) ∧
        (l + r) / 2 + x + Real.sqrt (((r - l) / 2) ^ 2 + x ^ 2) < r + 2 * x := by
  simpa using translate_ends_offset (a := 0) hlr le_rfl (by linarith) hx

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The coordinates of the band of the old circle are centred left of its centre. -/
theorem offset_nonneg : 0 ≤ B.offset := by
  obtain ⟨h0, -, h2, -⟩ := B.small
  rw [offset]
  linarith

/-- The heights of the three families in a band off the pants. -/
def modelHeight (η : ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun _ => 0, wave (1 / 8, 0), wave (0, η)]

/-- The left ends of the diameters of the model. -/
def modelLeft (η : ℝ) (a : Fin 4) (l : Fin D.d) : ℝ :=
  if l = B.kept then
    ![0, B.shape.keptLeft, B.shape.keptLeft + B.δ / 8,
      (B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ -
        Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2)] a
  else
    ![0, B.shape.oldLeft, B.shape.oldLeft + B.δ / 8,
      (B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ -
        Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
          2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2)] a

/-- The right ends of the diameters of the model. -/
def modelRight (η : ℝ) (a : Fin 4) (l : Fin D.d) : ℝ :=
  if l = B.kept then
    ![0, B.shape.keptRight, B.shape.keptRight + B.δ / 8,
      (B.shape.keptLeft + B.shape.keptRight) / 2 + η * B.δ +
        Real.sqrt (((B.shape.keptRight - B.shape.keptLeft) / 2) ^ 2 + (η * B.δ) ^ 2)] a
  else
    ![0, B.shape.oldRight, B.shape.outRight - B.δ / 8,
      (B.shape.oldLeft + B.shape.oldRight) / 2 + η * B.δ +
        Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 +
          2 * B.offset * (η * B.δ) + (η * B.δ) ^ 2)] a

/-- The marks on the axis. -/
def modelMark : Fin 7 → ℝ :=
  ![B.shape.outLeft - 2 * B.δ, B.shape.oldLeft + 3 * B.δ / 32, B.shape.oldRight - 3 * B.δ / 4,
    (B.shape.oldRight + B.shape.keptLeft) / 2, B.shape.keptLeft + 3 * B.δ / 4,
    B.shape.keptRight - 3 * B.δ / 4, B.shape.keptRight + B.δ / 2]

/-- The slid family on the pants. -/
theorem slidFamily_eq {l : Fin D.d} (hl : l = B.kept ∨ l = B.slid) :
    range (B.slidFamily l) =
      B.chart '' roundCircle (B.movingLeft 1 l) (B.movingRight 1 l) := by
  rw [slidFamily, movingFamily, if_pos hl, range_comp,
    range_roundCurve (B.movingLeft_spec 1 l).1]

/-- The slid family off the pants. -/
theorem range_slidFamily_of_ne {l : Fin D.d} (h1 : l ≠ B.kept) (h2 : l ≠ B.slid) :
    range (B.slidFamily l) = range fun θ => B.band l (θ, wave (1 / 8, 0) θ) := by
  rw [slidFamily, movingFamily, if_neg (not_or.2 ⟨h1, h2⟩), B.isBandFamily.range_bandCurve]
  simp [Real.smoothTransition.one_of_one_le le_rfl]

/-- A point of a centred band of a quarter of the width is in the skeleton. -/
theorem shell_mem_skeleton {l : Fin D.d} {θ t : ℝ} (ht : |t| ≤ 1 / 4) :
    B.shell l (θ, t) ∈ B.skeleton :=
  Or.inr (mem_iUnion.2 ⟨l, (θ, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩)

/-- A point of a band of a sixteenth of the width is in the skeleton. -/
theorem band_mem_skeleton {l : Fin D.d} {θ t : ℝ} (ht : |t| ≤ 1 / 16) :
    B.band l (θ, t) ∈ B.skeleton := by
  by_cases hl : l = B.slid
  swap
  · rw [B.band_of_ne hl]
    exact B.shell_mem_skeleton (ht.trans (by norm_num))
  subst hl
  have hδ := B.δ_pos
  obtain ⟨-, -, h2, -⟩ := B.small
  rw [B.band_slid, offsetBand, heightClamp_of_abs_le (ht.trans (by norm_num))]
  have hn := abs_norm_offsetPoint_sub_le (k := (B.shape.oldLeft + B.shape.oldRight) / 2)
    B.abs_offset_lt hδ θ t
  generalize roundPoint _ _ B.δ (θ, t + B.offset / B.δ * Real.cos θ) = z at hn ⊢
  set R := (B.shape.oldRight - B.shape.oldLeft) / 2 with hR
  obtain ⟨n1, n2⟩ := abs_le.1 (hn.trans (show 2 * B.δ * |t| ≤ B.δ / 8 by nlinarith))
  have hzk : z ≠ (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ) := by
    rintro rfl
    rw [sub_self, norm_zero] at n1
    linarith
  obtain ⟨θ', y, rfl, hy⟩ := exists_roundPoint_eq (R := R) (by linarith) hδ hzk
  set ρ := ‖roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2) R B.δ (θ', y) -
    (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)‖
  have hρ : 0 < ρ := by linarith
  have hy' : |y| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hδ hρ]
  rw [show B.chart (roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2) R B.δ (θ', y)) =
    B.shell B.slid (θ', y) by rw [B.shell_slid, roundBand, heightClamp_of_abs_le
        (hy'.trans (by norm_num))]]
  exact B.shell_mem_skeleton hy'

/-- The cores and the small translates lie in the skeleton. -/
theorem range_bandCurve_subset_skeleton {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 16) (l : Fin D.d) :
    range (bandCurve B.band v l) ⊆ B.skeleton := by
  rw [B.isBandFamily.range_bandCurve]
  exact range_subset_iff.2 fun θ => B.band_mem_skeleton ((abs_wave_le v θ).trans hv)

/-- A circle on the pants that goes into one hole only by an eighth of a unit lies in the
skeleton. -/
theorem mem_skeleton_of_circle {l r : ℝ} {c : Fin D.d} (hlr : l < r)
    (hband : B.shell c = roundBand B.chart ((l + r) / 2) ((r - l) / 2) B.δ)
    (hlen : B.δ < r - l) {z : ℂ}
    (hin : roundForm l r z < 0 ∨ z ∈ B.shape.pants)
    (hshell : 0 ≤ roundForm (l + B.δ / 8) (r - B.δ / 8) z) : B.chart z ∈ B.skeleton := by
  have hδ := B.δ_pos
  rcases hin with hin | hin
  swap
  · exact Or.inl (mem_image_of_mem _ hin)
  have hR : 0 < (r - l) / 2 := by linarith
  have hk : z ≠ ((l + r) / 2 : ℝ) := by
    rintro rfl
    rw [roundForm_eq_norm, show (l + B.δ / 8 + (r - B.δ / 8)) / 2 = (l + r) / 2 by ring,
      sub_self, norm_zero] at hshell
    nlinarith
  obtain ⟨θ, y, rfl, hy⟩ := exists_roundPoint_eq (R := (r - l) / 2) hR hδ hk
  set ρ := ‖roundPoint ((l + r) / 2) ((r - l) / 2) B.δ (θ, y) - (((l + r) / 2 : ℝ) : ℂ)‖
  rw [roundForm_eq_norm] at hin hshell
  rw [show (l + B.δ / 8 + (r - B.δ / 8)) / 2 = (l + r) / 2 by ring,
    show (r - B.δ / 8 - (l + B.δ / 8)) / 2 = (r - l) / 2 - B.δ / 8 by ring] at hshell
  change ρ ^ 2 - _ < 0 at hin
  change 0 ≤ ρ ^ 2 - _ at hshell
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have h1 : (r - l) / 2 - B.δ / 8 ≤ ρ := by nlinarith
  have h2 : ρ < (r - l) / 2 := by nlinarith
  have hyb : |y| ≤ 1 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [mul_pos hδ (show 0 < ρ by linarith)]
  rw [show B.chart (roundPoint ((l + r) / 2) ((r - l) / 2) B.δ (θ, y)) = B.shell c (θ, y) by
    rw [hband, roundBand, heightClamp_of_abs_le (by linarith)]]
  exact B.shell_mem_skeleton hyb

/-- The slid family lies in the skeleton. -/
theorem range_slidFamily_subset_skeleton (l : Fin D.d) :
    range (B.slidFamily l) ⊆ B.skeleton := by
  by_cases hl : l = B.kept ∨ l = B.slid
  swap
  · rw [B.range_slidFamily_of_ne (not_or.1 hl).1 (not_or.1 hl).2]
    rw [B.band_of_ne (not_or.1 hl).2]
    exact range_subset_iff.2 fun θ => B.shell_mem_skeleton
      ((abs_wave_le _ θ).trans (by norm_num))
  rw [B.slidFamily_eq hl]
  rintro _ ⟨z, hz, rfl⟩
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hm := fun p q => roundForm_mem_uIcc (p := p) (q := q) (B.movingLeft_spec 1 l).1.le hz
  simp only [movingLeft, movingRight, h1T] at hm
  rcases hl with rfl | rfl
  · simp only [↓reduceIte] at hm
    have hout : roundForm B.shape.outLeft B.shape.outRight z ≤ 0 :=
      (hm _ _).2.trans
        (max_le (by simp [roundForm_eq]; nlinarith) (by simp [roundForm_eq]; nlinarith))
    have hold : 0 ≤ roundForm B.shape.oldLeft B.shape.oldRight z :=
      (le_min (by simp [roundForm_eq]; nlinarith) (by simp [roundForm_eq]; nlinarith)).trans
        (hm _ _).1
    refine B.mem_skeleton_of_circle B.shape.kept_lt B.shell_kept (by linarith) ?_
      ((le_min (by simp [roundForm_eq]) (by simp [roundForm_eq]; nlinarith)).trans (hm _ _).1)
    rcases lt_or_ge (roundForm B.shape.keptLeft B.shape.keptRight z) 0 with h | h
    exacts [Or.inl h, Or.inr ⟨hout, hold, h⟩]
  · simp only [if_neg B.kept_ne.symm] at hm
    have hout : roundForm B.shape.outLeft B.shape.outRight z ≤ 0 :=
      (hm _ _).2.trans
        (max_le (by simp [roundForm_eq]; nlinarith) (by simp [roundForm_eq]; nlinarith))
    have hkept : 0 ≤ roundForm B.shape.keptLeft B.shape.keptRight z :=
      (le_min (by simp [roundForm_eq]; nlinarith) (by simp [roundForm_eq]; nlinarith)).trans
        (hm _ _).1
    refine B.mem_skeleton_of_circle B.shape.old_lt B.shell_slid (by linarith) ?_
      ((le_min (by simp [roundForm_eq]) (by simp [roundForm_eq]; nlinarith)).trans (hm _ _).1)
    rcases lt_or_ge (roundForm B.shape.oldLeft B.shape.oldRight z) 0 with h | h
    exacts [Or.inl h, Or.inr ⟨hout, h, hkept⟩]

/-- The marks at the rims are outside the core. -/
theorem rim_notMem_slideCore (hw : range D.w ⊆ K) (hb : IsDiagramFamily D B.coreCurve) {x : ℝ}
    (hx : x ∈ ({B.modelMark 0, B.modelMark 2, B.modelMark 4} : Set ℝ)) :
    B.chart x ∉ B.slideCore := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
  have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
  have hxW : (x : ℂ) ∈ B.window := by
    refine B.enlarge_subset (B.shape.ofReal_mem_enlarge B.small ?_)
    rcases hx with rfl | rfl | rfl <;> simp only [modelMark, PantsShape.axis]
    · exact Or.inl (Or.inl ⟨by simp; linarith, by simp; linarith⟩)
    · exact Or.inl (Or.inr ⟨by simp; linarith, by simp; linarith⟩)
    · exact Or.inl (Or.inr ⟨by simp; linarith, by simp; linarith⟩)
  refine B.notMem_slideCore hw hb ?_ fun l θ t ht he => ?_
  · rintro ⟨z, hz, he⟩
    obtain rfl := B.isDisc.injOn (B.window_subset (B.outerPants_subset_window
      ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)) (B.window_subset hxW) he
    obtain ⟨z1, z2, z3⟩ := hz
    simp only [roundForm_eq, Complex.ofReal_re, Complex.ofReal_im] at z1 z2 z3
    rcases hx with rfl | rfl | rfl <;> simp [modelMark] at z1 z2 z3 <;> nlinarith
  · by_cases hl : l = B.kept ∨ l = B.slid
    swap
    · exact B.shell_window l (not_or.1 hl).1 (not_or.1 hl).2 (θ, t)
        (ht.trans (show (1 / 2 : ℝ) < 1 by norm_num)) ⟨(x : ℂ), hxW, he.symm⟩
    obtain ⟨a, b⟩ := abs_lt.1 ht
    have key : ∀ p q : ℝ, p < q → 16 * B.δ < q - p →
        B.shell l = roundBand B.chart ((p + q) / 2) ((q - p) / 2) B.δ →
        ((p + q) / 2 - ((q - p) / 2) + 3 * B.δ / 4 ≤ x ∧
            x ≤ (p + q) / 2 + ((q - p) / 2) - 3 * B.δ / 4 ∨
          x ≤ p - B.δ ∨ q + B.δ ≤ x) →
        (∀ y : ℝ, |y| ≤ 2 → roundPoint ((p + q) / 2) ((q - p) / 2) B.δ (θ, y) ∈ B.window) →
        False := by
      intro p q hpq hlen hband hpos hin
      have hR : 0 < (q - p) / 2 := div_pos ((mul_nonneg (by norm_num) hδ.le).trans_lt hlen)
          zero_lt_two
      rw [hband, roundBand, heightClamp_of_abs_le (by linarith)] at he
      have hzx := B.isDisc.injOn (B.window_subset (hin t (ht.le.trans (by norm_num))))
        (B.window_subset hxW) he
      have hn := norm_roundPoint_sub (k := (p + q) / 2) (δ := B.δ) hR (θ, t)
      rw [hzx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hn
      have hlo : (q - p) / 2 + B.δ * t ≤ roundRadius ((q - p) / 2) B.δ t := by
        unfold roundRadius
        linarith [Real.le_sqrt_of_sq_le (show ((q - p) / 2) ^ 2 ≤ ((q - p) / 2) ^ 2 + (B.δ * t) ^ 2
          from le_add_of_nonneg_right (sq_nonneg _))]
      have hhi : roundRadius ((q - p) / 2) B.δ t < (q - p) / 2 + B.δ := by
        have hu : |B.δ * t| < B.δ / 2 := by rw [abs_mul, abs_of_pos hδ]; nlinarith
        have hs : Real.sqrt (((q - p) / 2) ^ 2 + (B.δ * t) ^ 2) ≤ (q - p) / 2 + |B.δ * t| := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [sq_abs (B.δ * t), abs_nonneg (B.δ * t)]
        unfold roundRadius
        linarith [(abs_lt.1 hu).2]
      rcases hpos with ⟨h, h'⟩ | h | h
      · have : |x - (p + q) / 2| ≤ (q - p) / 2 - 3 * B.δ / 4 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      · linarith [neg_le_abs (x - (p + q) / 2)]
      · linarith [le_abs_self (x - (p + q) / 2)]
    rcases hl with rfl | rfl
    · refine key _ _ B.shape.kept_lt (by linarith) B.shell_kept ?_ fun y hy => ?_
      · rcases hx with rfl | rfl | rfl <;> simp only [modelMark]
        · exact Or.inr (Or.inl (by simp; linarith))
        · exact Or.inr (Or.inl (by simp; linarith))
        · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
      · obtain ⟨c, d⟩ := abs_le.1 (abs_roundRadius_sub_le
          (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith) hδ hy)
        exact roundPoint_mem (B.range_roundCurve_subset_window (by linarith)
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩))
    · refine key _ _ B.shape.old_lt (by linarith) B.shell_slid ?_ fun y hy => ?_
      · rcases hx with rfl | rfl | rfl <;> simp only [modelMark]
        · exact Or.inr (Or.inl (by simp; linarith))
        · exact Or.inl ⟨by simp; linarith, by simp; linarith⟩
        · exact Or.inr (Or.inr (by simp; linarith))
      · obtain ⟨c, d⟩ := abs_le.1 (abs_roundRadius_sub_le
          (show 0 < (B.shape.oldRight - B.shape.oldLeft) / 2 by linarith) hδ hy)
        exact roundPoint_mem (B.range_roundCurve_subset_window (by linarith)
          (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))

/-- The four families: any first one, the cores, the slid family and the translates. -/
def families (a : Fin D.d → Circle → D.Surface) (η : ℝ) : Fin 4 → Fin D.d → Circle → D.Surface :=
  ![a, B.coreCurve, B.slidFamily, B.translateCurve η]

/-- **The position of the families.** -/
def slideModel {a : Fin D.d → Circle → D.Surface} {η : ℝ} (hη : η ∈ Ioc 0 (1 / 16))
    (hw : range D.w ⊆ K) (hc : ∀ i, IsDiagramFamily D (B.families a η i))
    (hx : ∀ i j, i ≠ j →
      HeegaardFloer.CurveFamily.Crosses (B.families a η i) (B.families a η j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (B.families a η i m) ∩ range (B.families a η j m') ∩
        range (B.families a η l m'') = ∅) :
    SlideModel (familiesQuadruple D (B.families a η) hc hx h3) where
  kept := B.kept
  slid := B.slid
  kept_ne := B.kept_ne
  chart := B.chart
  domain := B.domain
  window := B.window
  isDisc := B.isDisc
  isOpen_window := B.isOpen_window
  isPreconnected_window := B.isPreconnected_window
  window_subset := B.window_subset
  band l := B.band l.1
  isBandSystem := ⟨fun l => B.isBandFamily.isBandSystem.continuous l.1,
    fun l => B.isBandFamily.isBandSystem.periodic l.1,
    fun l => B.isBandFamily.isBandSystem.isOpen_image l.1,
    fun l l' p q hp hq h => by
      obtain ⟨h1, h2⟩ := B.isBandFamily.isBandSystem.eq_of_apply_eq l.1 l'.1 p q hp hq h
      exact ⟨Subtype.ext h1, h2⟩⟩
  disjoint l := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact B.band_window l.1 l.2.1 l.2.2 p (abs_lt.2 hp.2)
  height _ := modelHeight η
  continuous_height _ c := by
    fin_cases c
    exacts [continuous_const, (contDiff_wave _).continuous, (contDiff_wave _).continuous]
  periodic_height _ c := by
    fin_cases c
    exacts [fun _ => rfl, periodic_wave _, periodic_wave _]
  abs_height _ c θ := by
    fin_cases c
    · simp [modelHeight]
    · exact (abs_wave_le _ θ).trans_lt (by norm_num)
    · refine (abs_wave_le _ θ).trans_lt ?_
      simp only [abs_zero, zero_add, abs_of_pos hη.1]
      linarith [hη.2]
  range_graph l c := by
    fin_cases c
    · show range (B.coreCurve l.1) = _
      rw [B.range_coreCurve, ← B.range_band_core]
      rfl
    · exact B.range_slidFamily_of_ne l.2.1 l.2.2
    · exact B.isBandFamily.range_bandCurve _ _
  angle₀ _ := Real.pi / 4
  angle₁ _ := Real.pi / 4 + Real.pi
  injective_height _ := by
    have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    have h0 := hη.1
    have h1 := hη.2
    intro c c' h
    fin_cases c <;> fin_cases c' <;>
      simp [modelHeight, wave, Real.sin_pi_div_four, Real.cos_pi_div_four] at h ⊢ <;> nlinarith
  reversed_height _ c c' h := by
    fin_cases c <;> fin_cases c' <;> simp [modelHeight, wave] at h ⊢ <;> linarith
  leftEnd := B.modelLeft η
  rightEnd := B.modelRight η
  left_lt_right c := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 hδ)
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 hδ)
    have := mul_le_mul_of_nonneg_right hη.2 hδ.le
    rcases c with k | k | ⟨⟩
    · fin_cases k <;> simp [pantsIndex, modelLeft, modelRight] <;> linarith
    · fin_cases k <;> simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm] <;> linarith
    · simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm]; linarith
  range_circle c := by
    have hη' : |η| ≤ 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
    have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    rcases c with k | k | ⟨⟩
    · fin_cases k
      · show range (B.coreCurve B.kept) = _
        rw [B.range_coreCurve, B.shell_kept, range_roundBand_core _ B.shape.kept_lt B.δ_pos]
        simp [pantsIndex, modelLeft, modelRight]
      · show range (B.slidFamily B.kept) = _
        rw [B.slidFamily_eq (Or.inl rfl)]
        simp [pantsIndex, modelLeft, modelRight, movingLeft, movingRight, h1T]
      · show range (B.translateCurve η B.kept) = _
        rw [B.range_translateCurve_kept hη']
        simp [pantsIndex, modelLeft, modelRight]
    · fin_cases k
      · show range (B.coreCurve B.slid) = _
        rw [B.range_coreCurve, B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
        simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm]
      · show range (B.translateCurve η B.slid) = _
        rw [B.range_translateCurve_slid hη']
        simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm]
    · show range (B.slidFamily B.slid) = _
      rw [B.slidFamily_eq (Or.inr rfl)]
      simp [pantsIndex, modelLeft, modelRight, movingLeft, movingRight, h1T, B.kept_ne.symm]
  circle_subset c := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt; have := B.shape.old_lt; have := B.shape.oldRight_lt
    have := B.shape.kept_lt; have := B.shape.keptRight_lt; have hδ := B.δ_pos
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 hδ)
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 hδ)
    have := mul_le_mul_of_nonneg_right hη.2 hδ.le
    have hsub : ∀ {a b : ℝ}, a < b → a ∈ B.shape.axis (8 * B.δ) →
        b ∈ B.shape.axis (8 * B.δ) → roundCircle a b ⊆ B.window := fun hab ha hb => by
      rw [← range_roundCurve hab]
      exact B.range_roundCurve_subset_window hab ha hb
    rcases c with k | k | ⟨⟩
    · fin_cases k <;> simp [pantsIndex, modelLeft, modelRight] <;>
        exact hsub (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          (Or.inr ⟨by linarith, by linarith⟩)
    · fin_cases k <;> simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm] <;>
        exact hsub (by linarith) (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
    · simp [pantsIndex, modelLeft, modelRight, B.kept_ne.symm]
      exact hsub (by linarith) (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
        (Or.inr ⟨by linarith, by linarith⟩)
  mark := B.modelMark
  left_kept a ha := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    obtain ⟨⟨k1, k2⟩, -, -⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    fin_cases a
    · exact absurd rfl ha
    all_goals simp [modelMark, modelLeft]
    all_goals first | linarith [B.δ_pos] | exact ⟨by linarith [B.δ_pos], by linarith [B.δ_pos]⟩
  right_kept a ha := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    obtain ⟨-, k3, k4⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    have := mul_pos hη.1 B.δ_pos
    fin_cases a
    · exact absurd rfl ha
    all_goals simp [modelMark, modelRight]
    all_goals first | linarith [B.δ_pos] | exact ⟨by linarith [B.δ_pos], by linarith [B.δ_pos]⟩
  left_old a ha := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    obtain ⟨⟨o1, o2⟩, -, -⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    rcases ha with rfl | rfl <;> simp [modelMark, modelLeft, B.kept_ne.symm] <;>
      constructor <;> linarith [B.δ_pos]
  right_old a ha := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    obtain ⟨-, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    have := mul_pos hη.1 B.δ_pos
    rcases ha with rfl | rfl <;> simp [modelMark, modelRight, B.kept_ne.symm] <;>
      constructor <;> linarith [B.δ_pos]
  injective_kept := by
    obtain ⟨⟨k1, k2⟩, -, -⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    intro k k' h
    fin_cases k <;> fin_cases k' <;> simp [modelLeft] at h ⊢ <;> linarith [B.δ_pos]
  order_kept k k' h := by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := translate_ends B.shape.kept_lt (mul_pos hη.1 B.δ_pos)
    have := mul_le_mul_of_nonneg_right hη.2 B.δ_pos.le
    have := mul_pos hη.1 B.δ_pos
    fin_cases k <;> fin_cases k' <;> simp [modelLeft, modelRight] at h ⊢ <;> linarith [B.δ_pos]
  left_old_ne := by
    obtain ⟨⟨o1, o2⟩, -, -⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 B.δ_pos)
    simp [modelLeft, B.kept_ne.symm]
    linarith
  order_old a b ha hb h := by
    obtain ⟨⟨o1, o2⟩, o3, o4⟩ := translate_ends_offset B.shape.old_lt B.offset_nonneg
      ((le_abs_self _).trans_lt B.abs_offset_lt) (mul_pos hη.1 B.δ_pos)
    have := mul_pos hη.1 B.δ_pos
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [modelLeft, modelRight, B.kept_ne.symm] at h ⊢ <;> linarith
  mark_slid := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    simp [modelMark, modelLeft, modelRight, B.kept_ne.symm]
    refine ⟨by linarith [B.δ_pos], by linarith [B.δ_pos], by linarith [B.δ_pos]⟩
  mark_lt := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.outLeft_lt
    simp [modelMark]
    refine ⟨by linarith [B.δ_pos], by linarith [B.δ_pos], by linarith [B.δ_pos],
      by linarith [B.δ_pos],
      by linarith [B.δ_pos]⟩
  axis_subset x hx := by
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have := B.shape.keptRight_lt
    have hδ := B.δ_pos
    refine B.enlarge_subset (B.shape.ofReal_mem_enlarge B.small ?_)
    simp [modelMark] at hx
    rcases hx with (⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
  core := B.slideCore
  isClosed_core := B.isClosed_slideCore
  curve_subset i hi c := by
    refine Subset.trans ?_ B.skeleton_subset_slideCore
    fin_cases i
    · exact absurd rfl hi
    · exact B.range_bandCurve_subset_skeleton (by norm_num) c
    · exact B.range_slidFamily_subset_skeleton c
    · exact B.range_bandCurve_subset_skeleton (by
        simp only [abs_zero, zero_add, abs_of_pos hη.1]; linarith [hη.2]) c
  rim_notMem x hx := B.rim_notMem_slideCore hw (hc 1) hx
  edge_notMem l := by
    have key : ∀ y : ℝ, |y| = 3 / 4 → B.band l.1 (0, y) ∉ B.slideCore := fun y hy => by
      rw [B.band_of_ne l.2.2]
      have hy1 : |y| < 1 := by rw [hy]; norm_num
      refine B.notMem_slideCore hw (hc 1) (fun hm => ?_) fun l' θ t ht he => ?_
      · obtain ⟨z, hz, he⟩ := hm
        exact B.shell_window l.1 l.2.1 l.2.2 (0, y) hy1
          ⟨z, B.outerPants_subset_window ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩, he⟩
      · obtain rfl := B.isBandFamily_shell.eq_of_apply_eq l' l.1 (θ, t) (0, y)
          (ht.trans (by norm_num)) hy1 he
        have h2 : t = y := ((B.isBandFamily_shell.isBand l.1).injective (θ, t) (0, y)
          (ht.trans (by norm_num)) hy1 he).1
        rw [h2, hy] at ht
        norm_num at ht
    exact ⟨key _ (by norm_num), key _ (by norm_num)⟩
  exists_w _ hp := B.exists_w_of_notMem hp

end SlideBase

end FloerAnalysis.HS
