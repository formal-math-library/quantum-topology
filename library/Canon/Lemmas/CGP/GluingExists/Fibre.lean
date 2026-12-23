/-
The figure of a joined drawing at one point.
-/
import Canon.Lemmas.CGP.GluingExists.Cover

/-!
# The figure of a joined drawing at one point

Away from the seam the joined drawing carries into the glued bordism what the two drawings carry
there, and on the segment of a joint the figure over the marked point.

## Main results

* `CGP.GluingExists.Seams.image_low`, `CGP.GluingExists.Seams.image_high`: away from the seam.
* `CGP.GluingExists.Seams.image_core`: on a segment.
* `CGP.GluingExists.Seams.image_lowGerm`, `CGP.GluingExists.Seams.image_highGerm`: the two
  drawings near the seam.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} [NeZero r]

theorem quarter_eq_retract (p : ℝ × ℝ × ℝ) : quarter p = retract (1 / 4) 0 p := by
  simp [quarter, retract]
  ring

theorem squeeze_eq_retract (p : ℝ × ℝ × ℝ) : squeeze true p = retract (1 / 2) (1 / 2) p := by
  simp [squeeze, retract, level]
  ring

theorem squeezeL_eq_retract (p : ℝ × ℝ × ℝ) : squeezeL p = retract (1 / 2) 0 p := by
  simp [squeezeL_apply, retract]
  ring

theorem lowCoord_eq_retract (p : ℝ × ℝ × ℝ) :
    lowCoord p = retract (1 / 4 : ℝ)⁻¹ (-(0 / (1 / 4 : ℝ))) p := by
  simp [lowCoord, retract]

theorem highCoord_eq_retract (p : ℝ × ℝ × ℝ) :
    highCoord p = retract (1 / 2 : ℝ)⁻¹ (-((1 / 2 : ℝ) / (1 / 2))) p := by
  simp [highCoord, retract]
  ring

variable {R S T : DecoratedSurface r}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

namespace Seams

variable (A : Seams j₁ j₂ P Q)

/-- Below the seam the joined drawing is the first drawing retracted to the lowest quarter. -/
theorem figure_at_low {y : ℝ × ℝ × ℝ} (hy : y.2.2 < 1) :
    {z ∈ A.drawing.figure.1 | z.1 = quarter y} =
      retractPoint (1 / 4) 0 '' {w ∈ P.diagram.figure.1 | w.1 = y} := by
  ext z
  constructor
  · rintro ⟨hz, e⟩
    rw [A.figure_fst] at hz
    rcases hz with (⟨w, hw, rfl⟩ | ⟨i, t, ht, a, -, b, -, c, rfl⟩) | ⟨w, hw, rfl⟩
    · refine ⟨w, ⟨hw, ?_⟩, by simp [retractPoint, quarter_eq_retract]⟩
      rw [← lowCoord_quarter w.1, show quarter w.1 = quarter y from e, lowCoord_quarter]
    · have h : t = y.2.2 / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [ht.1]
    · have h : (1 + w.1.2.2) / 2 = y.2.2 / 4 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      rcases mem_openCube_or_face Q.diagram (Q.diagram.mem_support_of_mem_figure_fst hw) with
        hc | ⟨top, a, -, hv⟩
      · linarith [hc.2.1]
      · rw [hv] at h
        cases top <;> simp [level] at h <;> linarith
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨?_, by simp [retractPoint, quarter_eq_retract]⟩
    rw [A.figure_fst]
    exact Or.inl (Or.inl ⟨w, hw, by simp [retractPoint, quarter_eq_retract]⟩)

/-- Above the seam the joined drawing is the second drawing retracted to the upper half. -/
theorem figure_at_high {y : ℝ × ℝ × ℝ} (hy : 0 < y.2.2) :
    {z ∈ A.drawing.figure.1 | z.1 = squeeze true y} =
      retractPoint (1 / 2) (1 / 2) '' {w ∈ Q.diagram.figure.1 | w.1 = y} := by
  ext z
  constructor
  · rintro ⟨hz, e⟩
    rw [A.figure_fst] at hz
    rcases hz with (⟨w, hw, rfl⟩ | ⟨i, t, ht, a, -, b, -, c, rfl⟩) | ⟨w, hw, rfl⟩
    · have h : w.1.2.2 / 4 = (1 + y.2.2) / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      rcases mem_openCube_or_face P.diagram (P.diagram.mem_support_of_mem_figure_fst hw) with
        hc | ⟨top, a, -, hv⟩
      · linarith [hc.2.2]
      · rw [hv] at h
        cases top <;> simp [level] at h <;> linarith
    · have h : t = (1 + y.2.2) / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      linarith [ht.2]
    · refine ⟨w, ⟨hw, squeeze_injective true e⟩, ?_⟩
      simp [retractPoint, squeeze_eq_retract, squeezeL_eq_retract]
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    refine ⟨?_, by simp [retractPoint, squeeze_eq_retract]⟩
    rw [A.figure_fst]
    exact Or.inr ⟨w, hw, by simp [retractPoint, squeeze_eq_retract, squeezeL_eq_retract]⟩

/-- The first embedding followed into the glued bordism is differentiable. -/
theorem mdifferentiableAt_left (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) (h : P.nhd.Nonempty)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ P.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j₁ ∘ P.chart h) y := by
  refine ((hg.isLocalDiffeomorphAt_left _ ?_).mdifferentiableAt (by simp)).comp y
    (((P.contMDiffOn_chart h).contMDiffAt (P.isOpen_nhd.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [BordismB.IsGluing.mem_outSeam_iff]
  rintro ⟨v, hv⟩
  exact P.chart_ne_outEnd h hy v hv

/-- The second embedding followed into the glued bordism is differentiable. -/
theorem mdifferentiableAt_right (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂) (h : Q.nhd.Nonempty)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ Q.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j₂ ∘ Q.chart h) y := by
  refine ((hg.isLocalDiffeomorphAt_right _ ?_).mdifferentiableAt (by simp)).comp y
    (((Q.contMDiffOn_chart h).contMDiffAt (Q.isOpen_nhd.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [BordismB.IsGluing.mem_inSeam_iff]
  rintro ⟨v, hv⟩
  exact Q.chart_ne_inEnd h hy v hv

variable (hg : BordismB.IsGluing W₁ W₂ X j₁ j₂)
include hg

/-- **Away from the seam below.** -/
theorem image_low (h : A.nhd.Nonempty) (h' : P.nhd.Nonempty) {y : ℝ × ℝ × ℝ}
    (hy : quarter y ∈ A.lowDom) :
    pushPoint (A.chart h) '' {z ∈ A.drawing.figure.1 | z.1 = quarter y} =
      pushPoint (j₁ ∘ P.chart h') '' {w ∈ P.diagram.figure.1 | w.1 = y} := by
  have h1 := hy.1
  rw [lowCoord_quarter] at h1
  rw [A.figure_at_low h1.2.2.2, image_image]
  refine Set.image_congr ?_
  rintro w ⟨-, rfl⟩
  refine pushPoint_retract (by norm_num) w (mdifferentiableAt_left hg h' h1.1) ?_
  rw [← quarter_eq_retract]
  refine eventually_of_mem (A.isOpen_lowDom.mem_nhds hy) fun x hx => ?_
  rw [A.chart_low h h' hx, Function.comp_apply, Function.comp_apply, lowCoord_eq_retract]

/-- **Away from the seam above.** -/
theorem image_high (h : A.nhd.Nonempty) (h' : Q.nhd.Nonempty) {y : ℝ × ℝ × ℝ}
    (hy : squeeze true y ∈ A.highDom) :
    pushPoint (A.chart h) '' {z ∈ A.drawing.figure.1 | z.1 = squeeze true y} =
      pushPoint (j₂ ∘ Q.chart h') '' {w ∈ Q.diagram.figure.1 | w.1 = y} := by
  have h1 := hy.1
  rw [highCoord_squeeze] at h1
  rw [A.figure_at_high h1.2.2.1, image_image]
  refine Set.image_congr ?_
  rintro w ⟨-, rfl⟩
  refine pushPoint_retract (by norm_num) w (mdifferentiableAt_right hg h' h1.1) ?_
  rw [← squeeze_eq_retract]
  refine eventually_of_mem (A.isOpen_highDom.mem_nhds hy) fun x hx => ?_
  rw [A.chart_high h h' hx, Function.comp_apply, Function.comp_apply, highCoord_eq_retract]

/-- **The first drawing near the seam.** -/
theorem image_lowGerm (h : P.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ nearLevel true (A.lowGerm i).width) :
    pushPoint (j₁ ∘ P.chart h) ''
        {w ∈ P.diagram.figure.1 | w.1 = ((A.lowEnd i).1.1, (A.lowEnd i).1.2, z)} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 (-(A.lowGerm i).height z) := by
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j₁ (W₁.outCollar (halfLineMk u, y)) =
      bicollar W₁ W₂ j₁ j₂ (-outward true * u, y) := fun u hu y => by
    rw [show -outward true * u = -u by simp [outward], bicollar_of_nonpos (by linarith), neg_neg]
  have e := (A.lowGerm i).image_eq_coreFigure hjc (A.good_lowGerm i).2.1 (A.good_lowGerm i).2.2.1
    (show A.lowEnd i ∈ P.top.pts from A.range_lowEnd ▸ mem_range_self i)
    (A.lowEnd_spec i).1 (A.lowEnd_spec i).2 hg.isLocalDiffeomorph_bicollar hz
    (mdifferentiableAt_left hg h ((A.lowGerm i).product _ (A.lowGerm i).mem_dom z hz).1)
  rwa [show -outward true * (A.lowGerm i).height z = -(A.lowGerm i).height z by
    simp [outward]] at e

/-- **The second drawing near the seam.** -/
theorem image_highGerm (h : Q.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ nearLevel false (A.highGerm i).width) :
    pushPoint (j₂ ∘ Q.chart h) ''
        {w ∈ Q.diagram.figure.1 | w.1 = ((A.highEnd i).1.1, (A.highEnd i).1.2, z)} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 ((A.highGerm i).height z) := by
  have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j₂ (W₂.inCollar (halfLineMk u, y)) =
      bicollar W₁ W₂ j₁ j₂ (-outward false * u, y) := fun u hu y => by
    rw [show -outward false * u = u by simp [outward], hg.bicollar_of_nonneg hu]
  have e := (A.highGerm i).image_eq_coreFigure hjc (A.good_highGerm i).2.1
    (A.good_highGerm i).2.2.1
    (show A.highEnd i ∈ Q.bottom.pts from A.range_highEnd ▸ mem_range_self i)
    (A.highEnd_spec i).1 (A.highEnd_spec i).2 hg.isLocalDiffeomorph_bicollar hz
    (mdifferentiableAt_right hg h ((A.highGerm i).product _ (A.highGerm i).mem_dom z hz).1)
  rwa [show -outward false * (A.highGerm i).height z = (A.highGerm i).height z by
    simp [outward]] at e

omit hg in
/-- The velocity and framing of a segment are in the joined figure. -/
theorem core_mem_figure (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    ((A.core i z, outward i.1.positive • ((deriv (A.path i) z).1, (deriv (A.path i) z).2, (1 : ℝ)),
      ((A.frame i z).1, (A.frame i z).2, (0 : ℝ)), i.1.colour) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∈ A.drawing.figure.1 := by
  rw [A.figure_fst]
  rcases lt_or_ge z (1 / 4) with h | h
  · obtain ⟨h4, -⟩ := (A.joint i).low _ ((A.joint i).core_mem z hz) h
    have hd : deriv (A.path i) z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h) fun t ht =>
        (A.path_low i t (le_of_lt ht)).1)]
      exact deriv_const _ _
    refine Or.inl (Or.inl ⟨_, (A.lowGerm i).vertical_mem (A.good_lowGerm i).2.1
      (A.good_lowGerm i).2.2.1 (show A.lowEnd i ∈ P.top.pts from A.range_lowEnd ▸ mem_range_self i)
      (A.lowEnd_spec i).1 (A.lowEnd_spec i).2 h4 (t := 4) (by norm_num), ?_⟩)
    simp only [core, hd, (A.path_low i z h.le).1, (A.path_low i z h.le).2, quarter, Prod.smul_mk,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, zero_div, Prod.mk.injEq,
      true_and, and_true]
    constructor <;> ring
  rcases le_or_gt z (1 / 2) with h' | h'
  · refine Or.inl (Or.inr ⟨i, z, ⟨h, h'⟩, 1, one_pos, 1, one_pos, 0, ?_⟩)
    simp [core, (A.lowEnd_spec i).1, (A.lowEnd_spec i).2]
  · obtain ⟨h4, -⟩ := (A.joint i).high _ ((A.joint i).core_mem z hz) h'
    have hd : deriv (A.path i) z = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h') fun t ht =>
        (A.path_high i t (le_of_lt ht)).1)]
      exact deriv_const _ _
    refine Or.inr ⟨_, (A.highGerm i).vertical_mem (A.good_highGerm i).2.1
      (A.good_highGerm i).2.2.1
      (show A.highEnd i ∈ Q.bottom.pts from A.range_highEnd ▸ mem_range_self i)
      (A.highEnd_spec i).1 (A.highEnd_spec i).2 h4 (t := 2) two_pos, ?_⟩
    simp only [core, hd, (A.path_high i z h'.le).1, (A.path_high i z h'.le).2, squeeze,
      squeezeL_apply, level, if_true, Prod.smul_mk, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
      mul_zero, mul_one, zero_div, Prod.mk.injEq, true_and, and_true]
    constructor <;> ring

/-- **On a segment.** -/
theorem image_core (h : A.nhd.Nonempty) (i : ↥S.marks) {z : ℝ}
    (hz : z ∈ Icc (A.joint i).lo (A.joint i).hi) :
    pushPoint (A.chart h) '' {w ∈ A.drawing.figure.1 | w.1 = A.core i z} =
      coreFigure (bicollar W₁ W₂ j₁ j₂) i.1 ((A.joint i).level z) := by
  have hm := (A.joint i).core_mem z hz
  have hs := (A.joint i).smooth _ hm
  have hev : A.chart h =ᶠ[𝓝 (A.core i z)] (A.joint i).map :=
    eventually_of_mem ((A.joint i).isOpen_dom.mem_nhds hm) fun y hy => A.chart_joint h hy
  exact image_at_core (γ' := deriv (A.path i) z) (a := (A.lowEnd i).1) (v := (A.lowEnd i).2.1)
    (ν := A.frame i z) (A := (A.joint i).coord) (g := (A.lowGerm i).map) A.drawing
    (fun y => (hg.isLocalDiffeomorph_bicollar y).mdifferentiableAt (by simp))
    ((A.smooth_chart hg h (Or.inr (mem_iUnion.2 ⟨i, hm⟩))).1.mdifferentiableAt (by simp)) hev
    (((A.joint i).contDiffOn_coord.contDiffAt ((A.joint i).isOpen_dom.mem_nhds hm)).differentiableAt
      (by simp))
    (((A.lowGerm i).contMDiffOn_map.contMDiffAt ((A.lowGerm i).isOpen_dom.mem_nhds
      (A.lowGerm i).mem_dom)).mdifferentiableAt (by simp))
    ((A.joint i).contDiff_level.differentiable (by simp) z) ((A.joint i).level_deriv z)
    ((A.path_smooth i).1.differentiable (by simp) z).hasDerivAt
    (Eventually.of_forall fun t => ((A.joint i).coord_core t).1) ((A.joint i).coord_core z).2
    (A.lowGerm i).map_eq (A.lowGerm i).mfderiv_map (A.core_mem_figure i hz)

end Seams

end CGP.GluingExists
