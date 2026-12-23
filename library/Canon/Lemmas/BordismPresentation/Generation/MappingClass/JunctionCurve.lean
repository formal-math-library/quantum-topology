/-
The curve between two neighbouring handles in the planar model of the pants.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisCurves

/-!
# The curve in a junction

Let `W` be a pair of pants with a standard planar model.  A junction of two handles is `W`
followed by the reverse of `W`.  The imaginary axis runs in `W` from waist to waist between the
legs; its two copies make a closed curve of the junction, which crosses each copy of the arc
between the legs once and misses the levels of the legs.

## Main definitions

* `BordismPresentation.Generation.imagArc ι`: the part of the imaginary axis in the pants.
* `BordismPresentation.Generation.junctionCurve W ι`: its double.

## Main results

* `BordismPresentation.Generation.isSimpleClosedCurve_junctionCurve`,
  `BordismPresentation.Generation.isInteriorPoint_junctionCurve`: a curve inside the junction.
* `BordismPresentation.Generation.crossOnce_glueL_junctionCurve`,
  `BordismPresentation.Generation.crossOnce_junctionCurve_glueR`: the crossings.
* `BordismPresentation.Generation.disjoint_junctionCurve_legLevel`: it misses the levels.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

/-- The part of the imaginary axis. -/
def imagArc {X : Type*} (ι : X → ℂ) : Set X :=
  {p | (ι p).re = 0}

variable (W : BordismB (circle.sum circle) circle)

/-- The curve of the junction: the two copies of the imaginary axis. -/
def junctionCurve (ι : W.carrier → ℂ) : Set (glue W W.reverse).carrier :=
  glueL W W.reverse '' imagArc ι ∪ glueR W W.reverse '' imagArc ι

variable {W} {ι : W.carrier → ℂ}

/-- No collar line of a leg meets the imaginary axis. -/
theorem inCollar_notMem_imagArc (hW : IsStandardPants W ι) (t : ℝ)
    (y : (circle.sum circle).carrier) : W.inCollar (halfLineMk t, y) ∉ imagArc ι := by
  obtain ⟨r, ⟨hr, hr'⟩, -, hl, hl'⟩ := exists_legRadius hW t
  intro h
  have key : ∀ w : Circle, |r * (w : ℂ).re| < 1 / 4 := fun w => by
    have h1 : |(w : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe w).le
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
    nlinarith [abs_nonneg (w : ℂ).re]
  rcases y with w | w
  · rw [imagArc, mem_ofPred_eq, (hl w).1] at h
    linarith [(abs_lt.1 (key w)).2]
  · rw [imagArc, mem_ofPred_eq, (hl' w).1] at h
    linarith [(abs_lt.1 (key w)).1]

/-- The curve of the junction lies inside it. -/
theorem isInteriorPoint_junctionCurve (hW : IsStandardPants W ι) :
    ∀ w ∈ junctionCurve W ι, (𝓡∂ 2).IsInteriorPoint w := by
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact isInteriorPoint_glueL _ _ fun y e => inCollar_notMem_imagArc hW 0 y (e ▸ hp)
  · exact isInteriorPoint_glueR _ _ fun y e => inCollar_notMem_imagArc hW 0 y
      ((show p = W.inCollar (halfLineMk 0, y) from e) ▸ hp)

/-- The half of the curve in the pants. -/
theorem preimage_glueL_junctionCurve :
    glueL W W.reverse ⁻¹' junctionCurve W ι = imagArc ι := by
  refine subset_antisymm ?_ fun p hp => Or.inl ⟨p, hp, rfl⟩
  rintro p (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · exact (isGluing_glueL_glueR W W.reverse).injective_left e ▸ hq
  · obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e.symm
    exact hy.trans hy'.symm ▸ hq

/-- The half of the curve in the reversed pants. -/
theorem preimage_glueR_junctionCurve :
    glueR W W.reverse ⁻¹' junctionCurve W ι = imagArc ι := by
  refine subset_antisymm ?_ fun p hp => Or.inr ⟨p, hp, rfl⟩
  rintro p (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e
    exact hy'.trans hy.symm ▸ hq
  · exact (isGluing_glueL_glueR W W.reverse).injective_right e ▸ hq

/-- The curve misses every level of the first leg in the reversed pants. -/
theorem disjoint_junctionCurve_legLevel (hW : IsStandardPants W ι) (t : ℝ) :
    Disjoint (junctionCurve W ι) (glueR W W.reverse '' legLevel W t) := by
  refine Set.disjoint_left.2 ?_
  rintro _ hx ⟨p, ⟨w, rfl⟩, rfl⟩
  have h : W.inCollar (halfLineMk t, Sum.inl w) ∈ glueR W W.reverse ⁻¹' junctionCurve W ι := hx
  rw [preimage_glueR_junctionCurve] at h
  exact inCollar_notMem_imagArc hW t _ h

/-- The curve of the junction is a simple closed curve. -/
theorem isSimpleClosedCurve_junctionCurve (hW : IsStandardPants W ι) :
    IsSimpleClosedCurve (junctionCurve W ι) := by
  have hpt : ∀ s : Icc (0 : ℝ) 1, ∃ p : W.carrier, ι p = ⟨0, 2 * (s : ℝ) - 1⟩ := by
    rintro ⟨s, hs⟩
    rw [← Set.mem_range, hW.2.1]
    have hn : ∀ c : ℝ, ‖(⟨c, 2 * s - 1⟩ : ℂ)‖ ^ 2 = c ^ 2 + (2 * s - 1) ^ 2 := fun c => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hn]; nlinarith [hs.1, hs.2]), ?_, ?_⟩
    · rw [show (⟨0, 2 * s - 1⟩ : ℂ) + 1 / 4 = ⟨1 / 4, 2 * s - 1⟩ from
        Complex.ext (by simp) (by simp)]
      refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn]
      nlinarith [sq_nonneg (2 * s - 1)]
    · rw [show (⟨0, 2 * s - 1⟩ : ℂ) - 1 / 4 = ⟨-1 / 4, 2 * s - 1⟩ from
        Complex.ext (by norm_num) (by simp)]
      refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn]
      nlinarith [sq_nonneg (2 * s - 1)]
  choose pt hpt using hpt
  let f : ℝ → W.carrier := fun s => pt (projIcc 0 1 zero_le_one s)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, ι (f s) = ⟨0, 2 * s - 1⟩ := fun s hs => by
    simp only [f, hpt, projIcc_of_mem _ hs]
  have hfi : InjOn f (Icc 0 1) := fun s hs s' hs' e => by
    have h := congrArg (fun p => (ι p).im) e
    simp only [hf s hs, hf s' hs'] at h
    linarith
  have hfc : ContinuousOn f (Icc 0 1) := by
    rw [((hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding).isInducing.continuousOn_iff]
    refine (Continuous.continuousOn ?_).congr hf
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk ((continuous_const.mul continuous_id).sub continuous_const))
  have himg : f '' Icc 0 1 = imagArc ι := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨s, hs, rfl⟩
      show (ι (f s)).re = 0
      rw [hf s hs]
    · have hr : ι p ∈ range ι := ⟨p, rfl⟩
      rw [hW.2.1] at hr
      have h := abs_le.1 ((Complex.abs_im_le_norm _).trans hr.1)
      have hs : ((ι p).im + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨_, hs, hW.1.1 ?_⟩
      rw [hf _ hs]
      exact Complex.ext (by simpa using hp.symm) (by ring)
  -- the waist is met at the two ends only
  have hout : ∀ w : Circle, ι (W.outCollar (halfLineMk 0, w)) = w := fun w => by
    refine (hW.2.2.2.2 (halfLineMk 0, w)).trans ?_
    rw [show (halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, (∃ y, f s = W.outCollar (halfLineMk 0, y)) → s = 0 ∨ s = 1 := by
    rintro s hs ⟨y, hy⟩
    obtain ⟨w, rfl⟩ : ∃ w : Circle, w = y := ⟨y, rfl⟩
    have h := Circle.normSq_coe w
    rw [← hout w, ← hy, hf s hs, Complex.normSq_apply] at h
    rcases mul_self_eq_one_iff.1 (show (2 * s - 1) * (2 * s - 1) = 1 by linarith) with e | e
    exacts [Or.inr (by linarith), Or.inl (by linarith)]
  have hj : ∀ s ∈ ({0, 1} : Set ℝ), glueL W W.reverse (f s) = glueR W W.reverse (f s) := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> norm_num
    let w : Circle := ⟨⟨0, 2 * s - 1⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      rcases hs with rfl | rfl <;> norm_num)⟩
    have he : f s = W.outCollar (halfLineMk 0, w) := hW.1.1 ((hf s hs01).trans (hout w).symm)
    exact ((isGluing_glueL_glueR W W.reverse).eq_iff _ _).2 ⟨w, he, he⟩
  have h := isSimpleClosedCurve_of_two_arcs
    ((isGluing_glueL_glueR W W.reverse).continuous_left.comp_continuousOn hfc)
    ((isGluing_glueL_glueR W W.reverse).continuous_right.comp_continuousOn hfc)
    ((isGluing_glueL_glueR W W.reverse).injective_left.injOn.comp hfi (mapsTo_univ _ _))
    ((isGluing_glueL_glueR W W.reverse).injective_right.injOn.comp hfi (mapsTo_univ _ _))
    (hj 0 (by simp)) (hj 1 (by simp)) fun s hs s' hs' e => by
      obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e
      exact ⟨hfi hs hs' (hy.trans hy'.symm), hend s hs ⟨y, hy⟩⟩
  exact (congrArg₂ (fun a b => IsSimpleClosedCurve (a ∪ b))
    ((image_comp _ _ _).trans (congrArg _ himg))
    ((image_comp _ _ _).trans (congrArg _ himg))).mp h

/-- In the pants the arc between the legs crosses the imaginary axis once, at the origin. -/
theorem crossOnce_legArc_imagArc (hW : IsStandardPants W ι) :
    CrossOnce (legArc ι) (imagArc ι) := by
  let σ : ℝ × ℝ → ℂ := fun p => Complex.equivRealProdCLM.symm (planeShrink (1 / 10) p)
  have hσ : IsOpenEmbedding σ := Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_planeShrink (by norm_num))
  have hbd : ∀ p, |(σ p).re| < 1 / 10 ∧ |(σ p).im| < 1 / 10 := fun p => by
    have h := planeShrink_mem_ball (ε := 1 / 10) (by norm_num) p
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs,
      Real.norm_eq_abs] at h
    exact h
  have hmem : ∀ p, σ p ∈ range ι := fun p => by
    obtain ⟨h1, h2⟩ := hbd p
    rw [abs_lt] at h1 h2
    have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hW.2.1]
    refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_, ?_, ?_⟩
    · rw [hn]; nlinarith
    · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn, Complex.add_re, Complex.add_im]
      norm_num
      nlinarith
    · refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 ?_
      rw [hn, Complex.sub_re, Complex.sub_im]
      norm_num
      nlinarith
  choose φ hφ using hmem
  have hι : IsEmbedding ι := (hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding
  have hcomp : ι ∘ φ = σ := funext hφ
  have hrange : range φ = ι ⁻¹' range σ := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨p, (hφ p).symm⟩
    · rintro w ⟨p, hp⟩
      exact ⟨p, hW.1.1 ((hφ p).trans hp)⟩
  have hφo : IsOpenEmbedding φ :=
    ⟨IsEmbedding.of_comp_iff hι |>.1 (hcomp ▸ hσ.isEmbedding),
      hrange ▸ hσ.isOpen_range.preimage hι.continuous⟩
  have hzero : ι (φ (0, 0)) = 0 := by
    rw [hφ]
    simp [σ, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, planeShrink_zero]
  have hl : φ ⁻¹' legArc ι = {p | p.2 = 0} := by
    ext p
    rw [mem_preimage, legArc, mem_ofPred_eq, hφ, mem_ofPred_eq,
      and_iff_left ((hbd p).1.le.trans (by norm_num))]
    exact planeShrink_snd_eq_zero (by norm_num) p
  have hi : φ ⁻¹' imagArc ι = {p | p.1 = 0} := by
    ext p
    rw [mem_preimage, imagArc, mem_ofPred_eq, hφ, mem_ofPred_eq]
    exact planeShrink_fst_eq_zero (by norm_num) p
  refine ⟨φ, hφo, subset_antisymm (fun w hw => hW.1.1 ?_) ?_, hl, hi⟩
  · rw [hzero]
    exact Complex.ext hw.2 hw.1.1
  · rintro _ rfl
    refine ⟨?_, ?_⟩ <;> rw [← mem_preimage]
    exacts [hl ▸ rfl, hi ▸ rfl]

/-- An interior point of the pants is on no end of the junction. -/
theorem isInteriorPoint_of_mem_legArc_imagArc (hW : IsStandardPants W ι) {p : W.carrier}
    (hp : p ∈ legArc ι ∩ imagArc ι) : (𝓡∂ 2).IsInteriorPoint p :=
  (isInteriorPoint_iff_notMem _ _).2
    ⟨fun y e => inCollar_notMem_imagArc hW 0 y (e ▸ hp.2), ne_outEnd_of_mem_legArc hW hp.1⟩

/-- **The curve crosses the arc between the legs of the pants once.** -/
theorem crossOnce_glueL_junctionCurve (hW : IsStandardPants W ι) :
    CrossOnce (glueL W W.reverse '' legArc ι) (junctionCurve W ι) :=
  (isInteriorPiece_glueL W W.reverse).crossOnce (crossOnce_legArc_imagArc hW)
    (fun _ hw => isInteriorPoint_of_mem_legArc_imagArc hW hw)
    ((isGluing_glueL_glueR W W.reverse).injective_left.preimage_image _)
    preimage_glueL_junctionCurve fun _ hz => image_subset_range _ _ hz.1

/-- **The curve crosses the arc between the legs of the reversed pants once.** -/
theorem crossOnce_junctionCurve_glueR (hW : IsStandardPants W ι) :
    CrossOnce (junctionCurve W ι) (glueR W W.reverse '' legArc ι) := by
  refine ((isInteriorPiece_glueR W W.reverse).crossOnce (crossOnce_legArc_imagArc hW)
    (fun w hw => ?_) ((isGluing_glueL_glueR W W.reverse).injective_right.preimage_image _)
    preimage_glueR_junctionCurve fun _ hz => image_subset_range _ _ hz.1).symm
  have h := (isInteriorPoint_iff_notMem _ _).1 (isInteriorPoint_of_mem_legArc_imagArc hW hw)
  exact (isInteriorPoint_iff_notMem _ _).2 ⟨h.2, h.1⟩

end BordismPresentation.Generation
