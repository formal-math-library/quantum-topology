/-
What a finger leaves of the regions it passes.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerPlane
import Canon.Lemmas.FloerAnalysis.BP.RegionCompress
import Canon.Lemmas.FloerAnalysis.BP.SidedFingerStart

/-!
# The old regions outside a finger

Let a sided finger pass a cell between two of its verticals.  Pushing the strip of the cell up
above the upper arc of the finger shows that the old region is homeomorphic to its part above the
finger.  In the last cell, pushing to the right past the round end shows that the old region is
homeomorphic to what is left of it outside the finger.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.nonempty_homeomorph_above`: a cell between two verticals.
* `FloerAnalysis.BP.IsSidedFinger.nonempty_homeomorph_beyond`: the last cell.
-/

open Set Metric Manifold3

noncomputable section

namespace FloerAnalysis.BP

/-- The height of the upper half of the right round circle of a finger over `x`, zero off it. -/
def arcHeight (x : ℝ) : ℝ :=
  √(1 - (x - 1 / 2) ^ 2)

/-- The abscissa of the right end of the finger at height `y`, not left of `c`. -/
def endAbscissa (c y : ℝ) : ℝ :=
  max c (1 / 2 + √(1 - y ^ 2))

theorem continuous_arcHeight : Continuous arcHeight := by
  unfold arcHeight; fun_prop

theorem arcHeight_le_one (x : ℝ) : arcHeight x ≤ 1 :=
  Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (x - 1 / 2)])

theorem continuous_endAbscissa (c : ℝ) : Continuous (endAbscissa c) := by
  unfold endAbscissa; fun_prop

theorem endAbscissa_lt_two {c : ℝ} (hc : c < 3 / 2) (y : ℝ) : endAbscissa c y < 2 :=
  max_lt (by linarith) (by linarith [Real.sqrt_le_one.2 (show 1 - y ^ 2 ≤ 1 by nlinarith)])

theorem endAbscissa_of_one_le {c y : ℝ} (hc : 1 / 2 ≤ c) (hy : 1 ≤ |y|) : endAbscissa c y = c := by
  rw [endAbscissa, Real.sqrt_eq_zero_of_nonpos, add_zero, max_eq_left hc]
  nlinarith [sq_abs y]

variable {D : PointedDiagram} {R : Set D.Surface} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}

namespace IsSidedFinger

variable (h : IsSidedFinger D R φ C j)

include h in
/-- A compact part of the rectangle meets a region of the diagram only off the verticals and the
line. -/
theorem image_inter_region_subset {K W : Set ℂ} (hK : K ⊆ sidedBox) {x : ℝ}
    (hbd : ∀ z ∈ K, z ∈ W ∨ z.re ∈ C ∨ (C.Nonempty ∧ z.im = -4)) :
    φ '' K ∩ cellRegion D φ x ⊆ φ '' W := by
  rintro _ ⟨⟨z, hz, rfl⟩, hR⟩
  rcases hbd z hz with hW | hC | ⟨hne, him⟩
  · exact mem_image_of_mem φ hW
  · exact absurd (Or.inl ((h.mem_lower z (hK hz)).2 hC)) (connectedComponentIn_subset _ _ hR)
  · exact absurd (Or.inr (h.line hne z (hK hz) him)) (connectedComponentIn_subset _ _ hR)

include h in
/-- **Above the finger.**  The region of a cell between two verticals is homeomorphic to its part
above the finger. -/
theorem nonempty_homeomorph_above {c c' x : ℝ} (hc : c ∈ C) (hc' : c' ∈ C) (hx : x ∈ Ioo c c')
    (hgap : ∀ y ∈ C, y ∉ Ioo c c') :
    Nonempty (cellRegion D φ x ≃ₜ ↥(cellRegion D φ x \
      φ '' {z | z ∈ Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 ∧ z.im ≤ arcHeight z.re})) := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c' hc'
  set W := Ioo c c' ×ℂ Ioo (-4 : ℝ) 3 with hW
  have hbox : Ioo c c' ⊆ Ioo (-(11 / 5) : ℝ) 3 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hWbox : W ⊆ sidedBox := fun z hz => ⟨hbox hz.1, by linarith [hz.2.1], hz.2.2⟩
  set V := {z | z ∈ W ∧ arcHeight z.re < z.im} with hV
  have hset : {z | z ∈ W ∧ z.im ≤ arcHeight z.re} = W \ V := by
    ext z
    simp only [hV, mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
    exact ⟨fun hz => ⟨hz.1, fun _ => hz.2⟩, fun hz => ⟨hz.1, hz.2 hz.1⟩⟩
  rw [hset]
  have hlow : ∀ y : ℝ, (-4 : ℝ) ≤ arcHeight y := fun y =>
    le_trans (by norm_num) (Real.sqrt_nonneg _)
  have hspec := fun z : ℂ => compressCoord_spec (hlow z.re)
    (lt_of_le_of_lt (arcHeight_le_one z.re) one_lt_two)
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hK : Icc c c' ×ℂ Icc (-4 : ℝ) 2 ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine nonempty_homeomorph_compress (P := Ioo c c' ×ℂ Ioc (-4 : ℝ) 2)
    (θ := fun z => ⟨z.re, compressCoord (-4) 2 (arcHeight z.re) z.im⟩)
    (η := fun z => ⟨z.re, expandCoord (-4) 2 (arcHeight z.re) z.im⟩)
    (isOpen_Ioo.reProdIm isOpen_Ioo) (h.isDisc.contMDiffOn.continuousOn.mono hWbox)
    (h.isDisc.injOn.mono hWbox) (fun U hU hUo => h.isDisc.isOpen_image hUo (hU.trans hWbox))
    (h.slab_subset (convex_Ioo c c') hbox hgap hx) (fun z hz => hz.1) ?_
    (hmk.comp (Complex.continuous_re.prodMk ?_)).continuousOn ?_ ?_ ?_ ?_ ?_ ?_
  · refine (inter_subset_inter_left _ ?_).trans (h.image_inter_region_subset hK (x := x) ?_)
    · exact closure_minimal (image_mono fun z hz =>
        ⟨Ioo_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩)
        ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
          (h.isDisc.contMDiffOn.continuousOn.mono hK)).isClosed
    · intro z hz
      rcases hz.1.1.eq_or_lt with e | e
      · exact Or.inr (Or.inl (e ▸ hc))
      rcases hz.1.2.eq_or_lt with e' | e'
      · exact Or.inr (Or.inl (e'.symm ▸ hc'))
      rcases hz.2.1.eq_or_lt with e'' | e''
      · exact Or.inr (Or.inr ⟨⟨c, hc⟩, e''.symm⟩)
      · exact Or.inl ⟨⟨e, e'⟩, e'', by linarith [hz.2.2]⟩
  · have := continuous_arcHeight
    fun_prop
  · refine (hmk.comp_continuousOn (Complex.continuous_re.continuousOn.prodMk ?_))
    have hne : ∀ z ∈ V, 2 - arcHeight z.re ≠ 0 := fun z _ =>
      (by linarith [arcHeight_le_one z.re] : (0 : ℝ) < 2 - arcHeight z.re).ne'
    have := continuous_arcHeight
    fun_prop (disch := assumption)
  · intro z hz
    obtain ⟨h1, -, h3, -⟩ := (hspec z).1 z.im hz.2.1
    exact ⟨⟨hz.1, (hlow z.re).trans_lt h1, h3.trans_lt (max_lt hz.2.2 (by norm_num))⟩, h1⟩
  · intro z hz
    obtain ⟨h1, h2, -⟩ := (hspec z).2.1 z.im hz.2
    exact ⟨hz.1.1, h1, h2.trans_lt hz.1.2.2⟩
  · exact fun z hz => Complex.ext rfl ((hspec z).1 z.im hz.2.1).2.2.2
  · exact fun z hz => Complex.ext rfl ((hspec z).2.1 z.im hz.2).2.2
  · intro z hz hzP
    refine Complex.ext rfl ((hspec z).2.2 z.im (Or.inl ?_))
    by_contra hlt
    exact hzP ⟨hz.1, hz.2.1, (not_le.1 hlt).le⟩

include h in
/-- **Beyond the finger.**  The region of the last cell is homeomorphic to what is left of it
outside the finger. -/
theorem nonempty_homeomorph_beyond {c x : ℝ} (hc : c ∈ C) (hmax : ∀ y ∈ C, y ≤ c)
    (hx : x ∈ Ioo c 3) :
    Nonempty (cellRegion D φ x ≃ₜ ↥(cellRegion D φ x \
      φ '' (Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 ∩ closedBall (1 / 2) 1))) := by
  have hc0 := h.lt c hc
  have hc2 := h.lt_three_halves c hc
  set W := Ioo c 3 ×ℂ Ioo (-4 : ℝ) 3 with hW
  have hbox : Ioo c 3 ⊆ Ioo (-(11 / 5) : ℝ) 3 := Ioo_subset_Ioo_left (by linarith)
  have hWbox : W ⊆ sidedBox := fun z hz => ⟨hbox hz.1, by linarith [hz.2.1], hz.2.2⟩
  set V := {z | z ∈ W ∧ endAbscissa c z.im < z.re} with hV
  have hset : W ∩ closedBall (1 / 2) 1 = W \ V := by
    ext z
    simp only [hV, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, not_and, not_lt]
    refine and_congr_right fun hz => ?_
    have hre : 0 ≤ z.re - 1 / 2 := by linarith [hz.1.1]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mem_balls_real.2.1, endAbscissa,
      le_max_iff]
    constructor
    · intro hle _
      refine Or.inr ?_
      have := Real.le_sqrt hre (show (0 : ℝ) ≤ 1 - z.im ^ 2 by nlinarith)
      linarith [this.2 (by linarith)]
    · intro hle
      rcases hle hz with hle | hle
      · linarith [hz.1.1]
      · rcases le_or_gt 0 (1 - z.im ^ 2) with hy | hy
        · nlinarith [(Real.le_sqrt hre hy).1 (by linarith)]
        · rw [Real.sqrt_eq_zero_of_nonpos hy.le] at hle
          linarith [hz.1.1]
  rw [hset]
  have hlow : ∀ y : ℝ, c ≤ endAbscissa c y := fun y => le_max_left _ _
  have hspec := fun z : ℂ => compressCoord_spec (hlow z.im) (endAbscissa_lt_two hc2 z.im)
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hK : Icc c 2 ×ℂ Icc (-1 : ℝ) 1 ⊆ sidedBox := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  refine nonempty_homeomorph_compress (P := Ioc c 2 ×ℂ Icc (-1 : ℝ) 1)
    (θ := fun z => ⟨compressCoord c 2 (endAbscissa c z.im) z.re, z.im⟩)
    (η := fun z => ⟨expandCoord c 2 (endAbscissa c z.im) z.re, z.im⟩)
    (isOpen_Ioo.reProdIm isOpen_Ioo) (h.isDisc.contMDiffOn.continuousOn.mono hWbox)
    (h.isDisc.injOn.mono hWbox) (fun U hU hUo => h.isDisc.isOpen_image hUo (hU.trans hWbox))
    (h.slab_subset (convex_Ioo c 3) hbox (fun y hy hy' => (hmax y hy).not_gt hy'.1) hx)
    (fun z hz => hz.1) ?_
    (hmk.comp (Continuous.prodMk ?_ Complex.continuous_im)).continuousOn ?_ ?_ ?_ ?_ ?_ ?_
  · refine (inter_subset_inter_left _ ?_).trans (h.image_inter_region_subset hK (x := x) ?_)
    · exact closure_minimal (image_mono fun z hz => ⟨Ioc_subset_Icc_self hz.1, hz.2⟩)
        ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
          (h.isDisc.contMDiffOn.continuousOn.mono hK)).isClosed
    · intro z hz
      rcases hz.1.1.eq_or_lt with e | e
      · exact Or.inr (Or.inl (e ▸ hc))
      · exact Or.inl ⟨⟨e, by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  · have := continuous_endAbscissa c
    fun_prop
  · refine (hmk.comp_continuousOn (ContinuousOn.prodMk ?_ Complex.continuous_im.continuousOn))
    have hne : ∀ z ∈ V, 2 - endAbscissa c z.im ≠ 0 := fun z _ =>
      (sub_pos.2 (endAbscissa_lt_two hc2 z.im)).ne'
    have := continuous_endAbscissa c
    fun_prop (disch := assumption)
  · intro z hz
    obtain ⟨h1, -, h3, -⟩ := (hspec z).1 z.re hz.1.1
    exact ⟨⟨⟨(hlow z.im).trans_lt h1, h3.trans_lt (max_lt hz.1.2 (by norm_num))⟩, hz.2⟩, h1⟩
  · intro z hz
    obtain ⟨h1, h2, -⟩ := (hspec z).2.1 z.re hz.2
    exact ⟨⟨h1, h2.trans_lt hz.1.1.2⟩, hz.1.2⟩
  · exact fun z hz => Complex.ext ((hspec z).1 z.re hz.1.1).2.2.2 rfl
  · exact fun z hz => Complex.ext ((hspec z).2.1 z.re hz.2).2.2 rfl
  · intro z hz hzP
    refine Complex.ext ((hspec z).2.2 z.re ?_) rfl
    by_cases hy : z.im ∈ Icc (-1 : ℝ) 1
    · refine Or.inl ?_
      by_contra hlt
      exact hzP ⟨⟨hz.1.1, (not_le.1 hlt).le⟩, hy⟩
    · refine Or.inr (endAbscissa_of_one_le (by linarith) ?_)
      by_contra hlt
      exact hy ⟨(abs_lt.1 (not_le.1 hlt)).1.le, (abs_lt.1 (not_le.1 hlt)).2.le⟩

end IsSidedFinger

end FloerAnalysis.BP

end
