/-
The bands in which the translates of a slide are waves.
-/
import Canon.Lemmas.FloerAnalysis.HS.OffsetBand
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseExists

/-!
# The bands of a base

The translates of the old circle are to cross it on the cap that the slid circle cuts off.  So
its band has its coordinates about the point of the axis a sixteenth of a unit inside the left
end; the other bands are those about the circles.

## Main results

* `FloerAnalysis.HS.SlideBase.band`, `isBandFamily`: the bands.
* `FloerAnalysis.HS.SlideBase.range_band_core`: their cores are the circles before the slide.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- How far left of the centre of the old circle the coordinates of its band are centred. -/
def offset : ℝ :=
  (B.shape.oldRight - B.shape.oldLeft) / 2 - B.δ / 16

/-- The bands. -/
def band (l : Fin D.d) : ℝ × ℝ → D.Surface :=
  if l = B.slid then offsetBand B.chart ((B.shape.oldLeft + B.shape.oldRight) / 2)
    ((B.shape.oldRight - B.shape.oldLeft) / 2) B.δ B.offset
  else B.shell l

/-- The band of the kept circle. -/
theorem band_kept : B.band B.kept = roundBand B.chart
    ((B.shape.keptLeft + B.shape.keptRight) / 2) ((B.shape.keptRight - B.shape.keptLeft) / 2)
    B.δ := by
  rw [band, if_neg B.kept_ne, B.shell_kept]

/-- The band of the old circle. -/
theorem band_slid : B.band B.slid = offsetBand B.chart
    ((B.shape.oldLeft + B.shape.oldRight) / 2) ((B.shape.oldRight - B.shape.oldLeft) / 2)
    B.δ B.offset :=
  if_pos rfl

/-- The bands of the other circles are unchanged. -/
theorem band_of_ne {l : Fin D.d} (h : l ≠ B.slid) : B.band l = B.shell l :=
  if_neg h

/-- The centre of the coordinates is inside the old circle. -/
theorem abs_offset_lt : |B.offset| < (B.shape.oldRight - B.shape.oldLeft) / 2 := by
  obtain ⟨h0, -, h2, -⟩ := B.small
  rw [offset, abs_lt]
  constructor <;> linarith

/-- The bands off the pants miss the window. -/
theorem band_window (l : Fin D.d) (h : l ≠ B.kept) (h' : l ≠ B.slid) (p : ℝ × ℝ)
    (hp : |p.2| < 1) : B.band l p ∉ B.chart '' B.window := by
  rw [B.band_of_ne h']
  exact B.shell_window l h h' p hp

/-- The centred coordinates of a hole stay near its circle. -/
theorem exists_shell_point {k R : ℝ} (hR : 0 < R) (p : ℝ × ℝ) :
    ∃ z : ℂ, roundBand B.chart k R B.δ p = B.chart z ∧ |‖z - (k : ℂ)‖ - R| ≤ 4 * B.δ :=
  ⟨roundPoint k R B.δ (p.1, heightClamp p.2), rfl, by
    rw [norm_roundPoint_sub hR]
    exact abs_roundRadius_sub_le hR B.δ_pos (abs_heightClamp_le _)⟩

/-- The offset coordinates stay near the old circle. -/
theorem abs_norm_band_slid_sub_le (θ : ℝ) {y : ℝ} (hy : |y| ≤ 2) :
    |‖roundPoint ((B.shape.oldLeft + B.shape.oldRight) / 2 - B.offset)
        (Real.sqrt (((B.shape.oldRight - B.shape.oldLeft) / 2) ^ 2 - B.offset ^ 2)) B.δ
        (θ, y + B.offset / B.δ * Real.cos θ) -
          (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)‖ -
      (B.shape.oldRight - B.shape.oldLeft) / 2| ≤ 4 * B.δ := by
  refine (abs_norm_offsetPoint_sub_le B.abs_offset_lt B.δ_pos θ y).trans ?_
  nlinarith [B.δ_pos]

/-- A point within four units of the kept or the old circle is in the window. -/
theorem mem_window_of_near {z : ℂ} {l r : ℝ}
    (hlr : l = B.shape.keptLeft ∧ r = B.shape.keptRight ∨
      l = B.shape.oldLeft ∧ r = B.shape.oldRight)
    (h : |‖z - (((l + r) / 2 : ℝ) : ℂ)‖ - (r - l) / 2| ≤ 4 * B.δ) : z ∈ B.window := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
  have hδ := B.δ_pos
  obtain ⟨a, b⟩ := abs_le.1 h
  set ρ := ‖z - (((l + r) / 2 : ℝ) : ℂ)‖ with hρ
  have hρ0 : 0 < ρ := by rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  refine B.range_roundCurve_subset_window (a := (l + r) / 2 - ρ) (b := (l + r) / 2 + ρ)
    (by linarith) ?_ ?_ ?_
  · rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
  · rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  · rw [range_roundCurve (by linarith)]
    simp only [roundCircle, mem_ofPred_eq, roundForm_eq_norm]
    rw [show ((l + r) / 2 - ρ + ((l + r) / 2 + ρ)) / 2 = (l + r) / 2 by ring, ← hρ]
    ring

/-- **The bands form a family of bands.** -/
theorem isBandFamily : Isotopy.IsBandFamily K B.band := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have hnear : ∀ q, ∃ z, B.band B.slid q = B.chart z ∧ z ∈ B.window ∧
      |‖z - (((B.shape.oldLeft + B.shape.oldRight) / 2 : ℝ) : ℂ)‖ -
        (B.shape.oldRight - B.shape.oldLeft) / 2| ≤ 4 * B.δ := fun q => by
    have h := B.abs_norm_band_slid_sub_le q.1 (abs_heightClamp_le q.2)
    exact ⟨_, by rw [B.band_slid]; rfl, B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩) h, h⟩
  have hdisj : ∀ l, l ≠ B.slid → ∀ p q : ℝ × ℝ, |p.2| < 1 →
      B.band l p ≠ B.band B.slid q := by
    intro l hl p q hp he
    obtain ⟨z, hz, hzW, hzn⟩ := hnear q
    rw [hz, B.band_of_ne hl] at he
    by_cases hk : l = B.kept
    swap
    · exact B.shell_window l hk hl p hp ⟨z, hzW, he.symm⟩
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := B.small
    have hδ := B.δ_pos
    rw [hk, B.shell_kept] at he
    obtain ⟨w, hw, hwn⟩ := B.exists_shell_point
      (show 0 < (B.shape.keptRight - B.shape.keptLeft) / 2 by linarith) p
      (k := (B.shape.keptLeft + B.shape.keptRight) / 2)
    rw [hw] at he
    have hwW := B.mem_window_of_near (Or.inl ⟨rfl, rfl⟩) hwn
    obtain rfl := B.isDisc.injOn (B.window_subset hwW) (B.window_subset hzW) he
    set kk := (B.shape.keptLeft + B.shape.keptRight) / 2 with hkk
    set kj := (B.shape.oldLeft + B.shape.oldRight) / 2 with hkj
    have ht := norm_sub_le_norm_sub_add_norm_sub (kj : ℂ) w (kk : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (kj : ℂ) w] at ht
    linarith [neg_le_abs (kj - kk), (abs_le.1 hzn).2, (abs_le.1 hwn).2]
  refine ⟨fun l => ?_, fun l l' p q hp hq he => ?_, fun l p hp => ?_⟩
  · by_cases hl : l = B.slid
    · rw [hl, B.band_slid]
      exact isBand_offsetBand B.isDisc B.abs_offset_lt B.δ_pos fun θ y hy =>
        B.window_subset (B.mem_window_of_near (Or.inr ⟨rfl, rfl⟩)
          (B.abs_norm_band_slid_sub_le θ hy))
    · rw [B.band_of_ne hl]
      exact B.isBandFamily_shell.isBand l
  · by_cases hl : l = B.slid <;> by_cases hl' : l' = B.slid
    · exact hl.trans hl'.symm
    · exact absurd (by rw [hl] at he; exact he.symm) (hdisj l' hl' q p hq)
    · exact absurd (by rw [hl'] at he; exact he) (hdisj l hl p q hp)
    · rw [B.band_of_ne hl, B.band_of_ne hl'] at he
      exact B.isBandFamily_shell.eq_of_apply_eq l l' p q hp hq he
  · by_cases hl : l = B.slid
    · obtain ⟨z, hz, hzW, -⟩ := hnear p
      rw [hl, hz]
      exact fun hK => disjoint_left.1 B.disjoint_avoid (mem_image_of_mem _ hzW) hK
    · rw [B.band_of_ne hl]
      exact B.isBandFamily_shell.notMem l p hp

/-- The cores of the bands. -/
theorem range_band_core (l : Fin D.d) :
    (range fun θ => B.band l (θ, 0)) = range fun θ => B.shell l (θ, 0) := by
  by_cases hl : l = B.slid
  swap
  · rw [B.band_of_ne hl]
  subst hl
  rw [B.shell_slid, range_roundBand_core _ B.shape.old_lt B.δ_pos]
  have h := range_offsetBand_cos (k := (B.shape.oldLeft + B.shape.oldRight) / 2) B.chart
    B.abs_offset_lt B.δ_pos (η := 0) (by simp)
  rw [← B.band_slid] at h
  simp only [zero_mul, mul_zero, add_zero, zero_pow two_ne_zero] at h
  rw [h, Real.sqrt_sq (by linarith [B.shape.old_lt]),
    show (B.shape.oldLeft + B.shape.oldRight) / 2 - (B.shape.oldRight - B.shape.oldLeft) / 2 =
      B.shape.oldLeft by ring,
    show (B.shape.oldLeft + B.shape.oldRight) / 2 + (B.shape.oldRight - B.shape.oldLeft) / 2 =
      B.shape.oldRight by ring]

/-- The circles of the target other than the slid one. -/
theorem upper_eq (l : Fin D.d) (h : l ≠ B.slid) :
    range (D.upper l) = range fun θ => B.band l (θ, 0) := by
  rw [B.range_band_core, B.range_upper l h]

end FloerAnalysis.HS.SlideBase
