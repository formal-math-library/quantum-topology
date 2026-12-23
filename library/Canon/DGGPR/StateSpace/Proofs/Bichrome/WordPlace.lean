/-
The place of words in the closings of the standard surfaces.
-/
import Canon.DGGPR.StateSpace.Proofs.Bichrome.LinkedWord
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.OffSolid

/-!
# The place of a word

A word stands in the cube of a closing in a thin slab over the segment for rows, and the ribbons of
its row go straight down from it.  When the slab is thin enough it is off the handlebody, with the
column below the last two strands of the word.

## Main results

* `FieldTheoryResults.DGGPR.exists_thickness`: **thin words are off the handlebody**.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB DGGPR.StateSpace
  DGGPR.Spanning
open DefectTQFT.HandlebodyModel (cubePlace closeMap closeMap_cubePlace)

noncomputable section

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (s : Shrink)

theorem continuous_wordPlace : Continuous fun z : ℝ × ℝ × ℝ × ℝ => wordPlace g z.1 z.2 := by
  unfold wordPlace cubePlace DGGPR.StateSpace.Handlebody.xinv
  fun_prop

/-- The middle plane of a word is off the handlebody. -/
theorem wordPlace_zero_mem {p : ℝ × ℝ × ℝ} (hy : p.2.1 ∈ Icc (0 : ℝ) 1)
    (hu : p.2.2 ∈ Icc (0 : ℝ) 1) : wordPlace g 0 p ∈ cofillingNhd g s := by
  have hg := g.cast_nonneg (α := ℝ)
  have hmono := DefectTQFT.HandlebodyModel.strictMono_cubePlace g
  have h0 : 0 < cubePlace g (-(5 / 2)) := by
    have : 1 / (3 * (g : ℝ) + 6) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    rw [cubePlace, DGGPR.StateSpace.Handlebody.xinv, show (-(5 / 2) + 3 / 2 : ℝ) = -1 by norm_num,
      neg_div]
    linarith
  have h1 := (DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 9 / 10) (by norm_num)
    (by linarith)).2
  have hy0 : cubePlace g (-(5 / 2)) ≤ cubePlace g (16 / 5 * p.2.1 - 5 / 2) :=
    hmono.monotone (by linarith [hy.1])
  have hy1 : cubePlace g (16 / 5 * p.2.1 - 5 / 2) ≤ cubePlace g (9 / 10) :=
    hmono.monotone (by linarith [hy.2])
  refine ⟨⟨⟨?_, by simp only [wordPlace]; linarith, by simp only [wordPlace]; linarith⟩, ?_⟩, ?_⟩
  · norm_num [wordPlace]
  · simp only [wordPlace]
    constructor <;> linarith [hu.1, hu.2]
  · have e : wordPlace g 0 p = squeeze true
        (1 / 2, cubePlace g (16 / 5 * p.2.1 - 5 / 2), 1 / 8 + p.2.2 / 16) := by
      simp only [wordPlace, squeeze, level, if_true]
      refine Prod.ext (by ring) (Prod.ext rfl ?_)
      dsimp only
      ring
    rw [mem_preimage, e]
    exact cofillingFrame_squeeze_notMem (isClearAt_of_row rfl hy1 (by dsimp only; linarith [hu.1]))

/-- The middle plane of the column below a word is off the handlebody. -/
theorem wordPlace_zero_mem_of_guide {p : ℝ × ℝ × ℝ} (hy : p.2.1 ∈ Icc (5 / 8 : ℝ) 1)
    (hu : p.2.2 ∈ Ioc (-18 : ℝ) 1) : wordPlace g 0 p ∈ cofillingNhd g s := by
  have hg := g.cast_nonneg (α := ℝ)
  obtain ⟨h0, h1⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 16 / 5 * p.2.1 - 5 / 2)
    (by linarith [hy.1]) (by linarith [hy.2])
  have hτ : 0 < 9 / 16 + p.2.2 / 32 := by linarith [hu.1]
  refine ⟨⟨⟨by norm_num [wordPlace], by simp only [wordPlace]; linarith, h1⟩, hτ, ?_⟩, ?_⟩
  · simp only [wordPlace]
    linarith [hu.2]
  · have e : wordPlace g 0 p =
        (1 / 2, cubePlace g (16 / 5 * p.2.1 - 5 / 2), 9 / 16 + p.2.2 / 32) := by
      simp [wordPlace]
    rw [mem_preimage, e]
    exact cofillingFrame_notMem_of_abs_lt (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) hτ

/-- **Thin words are off the handlebody**, with the column below their last strands. -/
theorem exists_thickness : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ p ∈ wordCube, wordPlace g δ p ∈ cofillingNhd g s) ∧
    ∀ p ∈ guideBlock 1, wordPlace g δ p ∈ cofillingNhd g s := by
  have hg := g.cast_nonneg (α := ℝ)
  have hc := continuous_wordPlace g
  have hopen := isOpen_cofillingNhd g s
  have key : ∀ {K : Set (ℝ × ℝ × ℝ)} {U : Set (ℝ × ℝ × ℝ)}, IsCompact K → IsOpen U →
      (∀ p ∈ K, wordPlace g 0 p ∈ U) → ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ K, wordPlace g δ p ∈ U :=
    fun hK hU h => hK.eventually_forall_of_forall_eventually fun p hp =>
      (hc.tendsto (0, p)).eventually (hU.mem_nhds (h p hp))
  have h1 := key (K := wordCube) (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hopen
    fun p hp => wordPlace_zero_mem g s hp.2.1 hp.2.2
  have h2 := key (K := Icc (0 : ℝ) 1 ×ˢ Icc (5 / 8 : ℝ) 1 ×ˢ Icc (-14 : ℝ) 1)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hopen
    fun p hp => wordPlace_zero_mem_of_guide g s hp.2.1 ⟨by linarith [hp.2.2.1], hp.2.2.2⟩
  have h3 := key (K := Icc (0 : ℝ) 1 ×ˢ Icc (5 / 8 : ℝ) 1 ×ˢ Icc (-18 : ℝ) (-14))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (isOpen_topRegion.preimage ((contDiff_cofillingFoot g s).continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)))
    fun p hp => by
      have hq : |16 / 5 * p.2.1 - 5 / 2| < 9 / 10 :=
        abs_lt.2 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
      have e : cofillingFoot g s ((wordPlace g 0 p).1, (wordPlace g 0 p).2.1) =
          (s.scale * (16 / 5 * p.2.1 - 5 / 2) + s.shift, 27 / 10) := by
        simp [cofillingFoot, wordPlace, closeMap_cubePlace, s.extend_of_abs_le hq.le]
      rw [mem_preimage, Function.comp_apply, e]
      exact mem_topRegion_of_abs_lt hq
  obtain ⟨δ, ⟨h1, h2, h3, hδ'⟩, hδ⟩ := (((h1.and (h2.and (h3.and
    (gt_mem_nhds one_pos)))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨δ, hδ, hδ'.le, h1, fun p hp => ?_⟩
  rcases le_or_gt (-14) p.2.2 with h | h
  · exact h2 p ⟨hp.1, hp.2.1, h, hp.2.2.2⟩
  have hfoot := h3 p ⟨hp.1, hp.2.1, hp.2.2.1.le, h.le⟩
  obtain ⟨h0, h1⟩ := DefectTQFT.HandlebodyModel.half_lt_cubePlace g (q := 16 / 5 * p.2.1 - 5 / 2)
    (by linarith [hp.2.1.1]) (by linarith [hp.2.1.2])
  have hx : |(wordPlace g δ p).1 - 1 / 2| < 1 / 2 := by
    have : (wordPlace g δ p).1 - 1 / 2 = δ * (p.1 - 1 / 2) := by simp [wordPlace]
    rw [this, abs_mul, abs_of_pos hδ]
    have : |p.1 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    nlinarith [show δ < 1 from hδ']
  have hτ : (wordPlace g δ p).2.2 ∈ Ioc (0 : ℝ) (1 / 8) := by
    simp only [wordPlace]
    constructor <;> linarith [hp.2.2.1]
  obtain ⟨k1, k2⟩ := abs_lt.1 hx
  refine ⟨⟨⟨⟨by linarith, by linarith⟩, by simp only [wordPlace]; linarith, h1⟩, hτ.1, by
    linarith [hτ.2]⟩, ?_⟩
  have hq : (closeMap g (wordPlace g δ p)).1 ≤ 1 := by
    simp only [wordPlace, closeMap_cubePlace]
    linarith [hp.2.1.2]
  rw [mem_preimage, cofillingFrame_of_low g s ⟨hτ.1.le, hτ.2⟩ hx.le hq]
  exact notMem_solid_of_above g hfoot (by linarith [hτ.1])

end FieldTheoryResults.DGGPR
