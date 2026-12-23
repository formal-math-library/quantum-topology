/-
The meridian and the longitude of a handle in the planar model of the pants.
-/
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.InteriorPieces

/-!
# The curves of one handle

Let `W` be a pair of pants with a standard planar model.  A handle is the reverse of `W` followed
by `W`.  The part of the real axis between the legs gives an arc of `W`; its two copies make the
longitude of the handle, and a level of the collar of the first leg in the reversed pants is a
meridian.  They cross once.

## Main definitions

* `BordismPresentation.Generation.legArc ι`: the arc between the legs.
* `BordismPresentation.Generation.legLevel W t`: the level `t` of the collar of the first leg.
* `BordismPresentation.Generation.handleLongitude ι`, `handleMeridian W t`: the two curves.

## Main results

* `BordismPresentation.Generation.crossOnce_handle`: they cross once.
* `BordismPresentation.Generation.preimage_glueL_handleLongitude` and the like: their halves.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

section Glue

variable {M N P : ClosedOrientedManifold 1} (S : BordismB M N) (S' : BordismB N P)

/-- A point of the first piece off its incoming end is inside the gluing. -/
theorem isInteriorPoint_glueL {w : S.carrier}
    (hw : ∀ y, w ≠ S.inCollar (halfLineMk 0, y)) :
    (𝓡∂ 2).IsInteriorPoint (glueL S S' w) := by
  have h := isGluing_glueL_glueR S S'
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hc'⟩ := h.exists_outCollar
  refine (isInteriorPoint_iff_notMem _ _).2 ⟨fun y e => ?_, fun y e => ?_⟩
  · rw [← hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)] at e
    exact hw y (h.injective_left e)
  · rw [← hc' _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε')] at e
    obtain ⟨z, -, hz⟩ := (h.eq_iff _ _).1 e
    exact Set.disjoint_left.1 S'.disjoint_range ⟨_, hz.symm⟩ ⟨_, rfl⟩

/-- A point of the second piece off its outgoing end is inside the gluing. -/
theorem isInteriorPoint_glueR {w : S'.carrier}
    (hw : ∀ y, w ≠ S'.outCollar (halfLineMk 0, y)) :
    (𝓡∂ 2).IsInteriorPoint (glueR S S' w) := by
  have h := isGluing_glueL_glueR S S'
  obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
  obtain ⟨ε', hε', hc'⟩ := h.exists_outCollar
  refine (isInteriorPoint_iff_notMem _ _).2 ⟨fun y e => ?_, fun y e => ?_⟩
  · rw [← hc _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)] at e
    obtain ⟨z, hz, -⟩ := (h.eq_iff _ _).1 e.symm
    exact Set.disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, hz.symm⟩
  · rw [← hc' _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε')] at e
    exact hw y (h.injective_right e)

end Glue

variable (W : BordismB (circle.sum circle) circle)

/-- The part of the real axis between the legs. -/
def legArc {X : Type*} (ι : X → ℂ) : Set X :=
  {p | (ι p).im = 0 ∧ |(ι p).re| ≤ 1 / 6}

/-- The level `t` of the collar of the first leg. -/
def legLevel (t : ℝ) : Set W.carrier :=
  range fun w : Circle => W.inCollar (halfLineMk t, Sum.inl w)

/-- The longitude of the handle: the two copies of the arc between the legs. -/
def handleLongitude (ι : W.carrier → ℂ) : Set (glue W.reverse W).carrier :=
  glueL W.reverse W '' legArc ι ∪ glueR W.reverse W '' legArc ι

/-- The meridian of the handle: the level `t` of the first leg in the reversed pants. -/
def handleMeridian (t : ℝ) : Set (glue W.reverse W).carrier :=
  glueL W.reverse W '' legLevel W t

variable {W} {ι : W.carrier → ℂ}

/-- The arc between the legs misses the waist. -/
theorem ne_outEnd_of_mem_legArc (hW : IsStandardPants W ι) {p : W.carrier} (hp : p ∈ legArc ι)
    (y : circle.carrier) : p ≠ W.outCollar (halfLineMk 0, y) := fun e => by
  have h1 : ‖ι p‖ = 1 := by
    obtain ⟨w, rfl⟩ : ∃ w : Circle, w = y := ⟨y, rfl⟩
    rw [e]
    refine (congrArg norm (hW.2.2.2.2 (halfLineMk 0, w))).trans ?_
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, show (halfLineMk 0).1 0 = (0 : ℝ) from
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    simp
  rw [show ι p = ((ι p).re : ℂ) from Complex.ext rfl hp.1, Complex.norm_real,
    Real.norm_eq_abs] at h1
  linarith [hp.2]

/-- The collars of the legs in the model: circles about `∓ 1 / 4` of radius at least `1 / 12`
and less than `1 / 8`. -/
theorem exists_legRadius (hW : IsStandardPants W ι) (t : ℝ) :
    ∃ r : ℝ, (1 / 12 ≤ r ∧ r < 1 / 8) ∧ (t ≤ 0 → r = 1 / 12) ∧
      (∀ w : Circle, (ι (W.inCollar (halfLineMk t, Sum.inl w))).re = -1 / 4 + r * (w : ℂ).re ∧
        (ι (W.inCollar (halfLineMk t, Sum.inl w))).im = r * (w : ℂ).im) ∧
      ∀ w : Circle, (ι (W.inCollar (halfLineMk t, Sum.inr w))).re = 1 / 4 + r * (w : ℂ).re ∧
        (ι (W.inCollar (halfLineMk t, Sum.inr w))).im = r * (w : ℂ).im := by
  have hx : (halfLineMk t).1 0 = max t 0 := Manifold.halfLineCoord_mk t
  refine ⟨(1 + Real.arctan (max t 0) / Real.pi) / 12, ⟨?_, ?_⟩, fun ht => ?_, fun w => ?_,
    fun w => ?_⟩
  · have : 0 ≤ Real.arctan (max t 0) / Real.pi :=
      div_nonneg (Real.arctan_nonneg.2 (le_max_right _ _)) Real.pi_pos.le
    linarith
  · have : Real.arctan (max t 0) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith [Real.arctan_lt_pi_div_two (max t 0)]
    linarith
  · simp [max_eq_right ht]
  · have h : ι (W.inCollar (halfLineMk t, Sum.inl w)) = -1 / 4 +
        (((1 + Real.arctan (max t 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
      hx ▸ hW.2.2.1 (halfLineMk t, w)
    refine ⟨(congrArg Complex.re h).trans ?_, (congrArg Complex.im h).trans ?_⟩
    · simp
    · simp
  · have h : ι (W.inCollar (halfLineMk t, Sum.inr w)) = 1 / 4 +
        (((1 + Real.arctan (max t 0) / Real.pi) / 12 : ℝ) : ℂ) * (w : ℂ) :=
      hx ▸ hW.2.2.2.1 (halfLineMk t, w)
    refine ⟨(congrArg Complex.re h).trans ?_, (congrArg Complex.im h).trans ?_⟩
    · simp
    · simp

/-- A real point of the circle is `1` or `-1`. -/
theorem re_eq_of_im_eq_zero {w : Circle} (h : (w : ℂ).im = 0) :
    (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
  have := Circle.normSq_coe w
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at this
  exact mul_self_eq_one_iff.1 this

/-- A leg is on the axis between the legs exactly at the point facing the other one. -/
theorem inl_mem_legArc_iff (hW : IsStandardPants W ι) (t : ℝ) (w : Circle) :
    W.inCollar (halfLineMk t, Sum.inl w) ∈ legArc ι ↔ w = 1 := by
  obtain ⟨r, ⟨hr, hr'⟩, -, hl, -⟩ := exists_legRadius hW t
  obtain ⟨hre, him⟩ := hl w
  rw [legArc, mem_ofPred_eq, hre, him, mul_eq_zero, or_iff_right (by linarith : r ≠ 0)]
  constructor
  · rintro ⟨h0, h1⟩
    rcases re_eq_of_im_eq_zero h0 with h | h
    · exact Circle.ext (Complex.ext (by simpa using h) (by simpa using h0))
    · rw [h, abs_le] at h1
      linarith
  · rintro rfl
    refine ⟨by simp, abs_le.2 ?_⟩
    constructor <;> simp <;> linarith

/-- The second leg is on the axis between the legs exactly at the point facing the first. -/
theorem inr_mem_legArc_iff (hW : IsStandardPants W ι) (t : ℝ) (w : Circle) :
    W.inCollar (halfLineMk t, Sum.inr w) ∈ legArc ι ↔ (w : ℂ) = -1 := by
  obtain ⟨r, ⟨hr, hr'⟩, -, -, hl⟩ := exists_legRadius hW t
  obtain ⟨hre, him⟩ := hl w
  rw [legArc, mem_ofPred_eq, hre, him, mul_eq_zero, or_iff_right (by linarith : r ≠ 0)]
  constructor
  · rintro ⟨h0, h1⟩
    rcases re_eq_of_im_eq_zero h0 with h | h
    · rw [h, abs_le] at h1
      linarith
    · exact Complex.ext (by simpa using h) (by simpa using h0)
  · intro h
    rw [h]
    refine ⟨by simp, abs_le.2 ?_⟩
    constructor <;> simp <;> linarith

/-- The longitude lies inside the handle. -/
theorem isInteriorPoint_handleLongitude (hW : IsStandardPants W ι) :
    ∀ w ∈ handleLongitude W ι, (𝓡∂ 2).IsInteriorPoint w := by
  rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact isInteriorPoint_glueL _ _ (ne_outEnd_of_mem_legArc hW hp)
  · exact isInteriorPoint_glueR _ _ (ne_outEnd_of_mem_legArc hW hp)

/-- A point of a level of a leg is on no end. -/
theorem ne_end_of_mem_legLevel {t : ℝ} (ht : 0 < t) {p : W.carrier} (hp : p ∈ legLevel W t) :
    (∀ y, p ≠ W.inCollar (halfLineMk 0, y)) ∧ ∀ y, p ≠ W.outCollar (halfLineMk 0, y) := by
  obtain ⟨w, rfl⟩ := hp
  refine ⟨fun y e => ?_, fun y e => Set.disjoint_left.1 W.disjoint_range ⟨_, rfl⟩ ⟨_, e.symm⟩⟩
  have h := congrArg (fun z => halfLineCoord z.1) (W.injective_inCollar e)
  simp [ht.le, ht.ne'] at h

/-- The meridian lies inside the handle. -/
theorem isInteriorPoint_handleMeridian {t : ℝ} (ht : 0 < t) :
    ∀ w ∈ handleMeridian W t, (𝓡∂ 2).IsInteriorPoint w := by
  rintro _ ⟨p, hp, rfl⟩
  exact isInteriorPoint_glueL _ _ (ne_end_of_mem_legLevel ht hp).2

/-- The half of the meridian in the reversed pants. -/
theorem preimage_glueL_handleMeridian (t : ℝ) :
    glueL W.reverse W ⁻¹' handleMeridian W t = legLevel W t :=
  (isGluing_glueL_glueR _ _).injective_left.preimage_image _

/-- The meridian misses the pants. -/
theorem preimage_glueR_handleMeridian {t : ℝ} (ht : 0 < t) :
    glueR W.reverse W ⁻¹' handleMeridian W t = ∅ := by
  refine eq_empty_of_forall_notMem fun p ⟨q, hq, e⟩ => ?_
  obtain ⟨y, hy, -⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e
  exact (ne_end_of_mem_legLevel ht hq).1 y hy

/-- The half of the longitude in the reversed pants. -/
theorem preimage_glueL_handleLongitude :
    glueL W.reverse W ⁻¹' handleLongitude W ι = legArc ι := by
  refine subset_antisymm ?_ fun p hp => Or.inl ⟨p, hp, rfl⟩
  rintro p (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · exact (isGluing_glueL_glueR W.reverse W).injective_left e ▸ hq
  · obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e.symm
    exact hy.trans hy'.symm ▸ hq

/-- The half of the longitude in the pants. -/
theorem preimage_glueR_handleLongitude :
    glueR W.reverse W ⁻¹' handleLongitude W ι = legArc ι := by
  refine subset_antisymm ?_ fun p hp => Or.inr ⟨p, hp, rfl⟩
  rintro p (⟨q, hq, e⟩ | ⟨q, hq, e⟩)
  · obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e
    exact hy'.trans hy.symm ▸ hq
  · exact (isGluing_glueL_glueR W.reverse W).injective_right e ▸ hq

/-- The meridian is a simple closed curve. -/
theorem isSimpleClosedCurve_handleMeridian {t : ℝ} :
    IsSimpleClosedCurve (handleMeridian W t) := by
  refine ⟨fun w => glueL W.reverse W (W.inCollar (halfLineMk t, Sum.inl w)), ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact (isGluing_glueL_glueR _ _).continuous_left.comp
        (W.isOpenEmbedding_inCollar.continuous.comp (continuous_const.prodMk continuous_inl))
    · intro w w' e
      exact Sum.inl_injective (congrArg Prod.snd
        (W.injective_inCollar ((isGluing_glueL_glueR W.reverse W).injective_left e)))
  · exact range_comp _ _

/-- The longitude is a simple closed curve. -/
theorem isSimpleClosedCurve_handleLongitude (hW : IsStandardPants W ι) :
    IsSimpleClosedCurve (handleLongitude W ι) := by
  have hr : ∀ s : Icc (0 : ℝ) 1, ∃ p : W.carrier, ι p = (((s : ℝ) - 1 / 2) / 3 : ℝ) := by
    rintro ⟨s, hs⟩
    rw [← Set.mem_range, hW.2.1]
    have h1 : |(s - 1 / 2) / 3| ≤ 1 / 6 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    rw [abs_le] at h1
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [show ((((s - 1 / 2) / 3 : ℝ) : ℂ) + 1 / 4) = (((s - 1 / 2) / 3 + 1 / 4 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg] <;> linarith
    · rw [show ((((s - 1 / 2) / 3 : ℝ) : ℂ) - 1 / 4) = (((s - 1 / 2) / 3 - 1 / 4 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos] <;> linarith
  choose pt hpt using hr
  let f : ℝ → W.carrier := fun s => pt (projIcc 0 1 zero_le_one s)
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, ι (f s) = ((s - 1 / 2) / 3 : ℝ) := fun s hs => by
    simp only [f, hpt, projIcc_of_mem _ hs]
  have hfi : InjOn f (Icc 0 1) := fun s hs s' hs' e => by
    have h := congrArg ι e
    rw [hf s hs, hf s' hs'] at h
    have := Complex.ofReal_inj.1 h
    linarith
  have hemb : IsEmbedding ι :=
    (hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding
  have hfc : ContinuousOn f (Icc 0 1) := by
    rw [hemb.isInducing.continuousOn_iff]
    exact (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div_const 3)
      ).continuousOn.congr hf
  have himg : f '' Icc 0 1 = legArc ι := by
    refine subset_antisymm ?_ fun p hp => ?_
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨by rw [hf s hs]; simp, ?_⟩
      rw [hf s hs, Complex.ofReal_re, abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · have h := abs_le.1 hp.2
      have hs : 3 * (ι p).re + 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨_, hs, hW.1.1 ?_⟩
      rw [hf _ hs]
      exact Complex.ext (by simp) (by simp [hp.1])
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, (∃ y, f s = W.inCollar (halfLineMk 0, y)) → s = 0 ∨ s = 1 := by
    rintro s hs ⟨y, hy⟩
    obtain ⟨r, -, hr0, hl, hr⟩ := exists_legRadius hW 0
    have hm : W.inCollar (halfLineMk 0, y) ∈ legArc ι := hy ▸ himg ▸ ⟨s, hs, rfl⟩
    have h := congrArg Complex.re (congrArg ι hy)
    rw [hf s hs, Complex.ofReal_re] at h
    rcases y with w | w
    · rw [(inl_mem_legArc_iff hW 0 w).1 hm, (hl 1).1, hr0 le_rfl] at h
      simp at h
      left
      linarith
    · rw [(hr w).1, hr0 le_rfl, (inr_mem_legArc_iff hW 0 w).1 hm] at h
      simp at h
      right
      linarith
  obtain ⟨z, hz⟩ : ∃ z : Circle, (z : ℂ) = -1 := ⟨Circle.exp Real.pi, by simp⟩
  obtain ⟨r, -, hr0, hl, hr⟩ := exists_legRadius hW 0
  have h₀ : f 0 = W.inCollar (halfLineMk 0, Sum.inl (1 : Circle)) := hW.1.1 (by
    rw [hf 0 (by norm_num)]
    exact Complex.ext (by rw [(hl 1).1, hr0 le_rfl]; norm_num) (by rw [(hl 1).2]; simp))
  have h₁ : f 1 = W.inCollar (halfLineMk 0, Sum.inr z) := hW.1.1 (by
    rw [hf 1 (by norm_num)]
    exact Complex.ext (by rw [(hr z).1, hr0 le_rfl, hz]; norm_num) (by rw [(hr z).2, hz]; simp))
  have hj : ∀ s ∈ ({0, 1} : Set ℝ),
      glueL W.reverse W (f s) = glueR W.reverse W (f s) := by
    rintro s (rfl | rfl)
    exacts [((isGluing_glueL_glueR W.reverse W).eq_iff _ _).2 ⟨_, h₀, h₀⟩,
      ((isGluing_glueL_glueR W.reverse W).eq_iff _ _).2 ⟨_, h₁, h₁⟩]
  have h := isSimpleClosedCurve_of_two_arcs
    ((isGluing_glueL_glueR W.reverse W).continuous_left.comp_continuousOn hfc)
    ((isGluing_glueL_glueR W.reverse W).continuous_right.comp_continuousOn hfc)
    ((isGluing_glueL_glueR W.reverse W).injective_left.injOn.comp hfi (mapsTo_univ _ _))
    ((isGluing_glueL_glueR W.reverse W).injective_right.injOn.comp hfi (mapsTo_univ _ _))
    (hj 0 (by simp)) (hj 1 (by simp)) fun s hs s' hs' e => by
      obtain ⟨y, hy, hy'⟩ := ((isGluing_glueL_glueR _ _).eq_iff _ _).1 e
      exact ⟨hfi hs hs' (hy.trans hy'.symm), hend s hs ⟨y, hy⟩⟩
  exact (congrArg₂ (fun a b => IsSimpleClosedCurve (a ∪ b))
    ((image_comp _ _ _).trans (congrArg _ himg))
    ((image_comp _ _ _).trans (congrArg _ himg))).mp h

/-- The line `s ↦ t e^s` of heights is an open embedding of the line in the half line. -/
theorem isOpenEmbedding_halfLineMk_exp {t : ℝ} (ht : 0 < t) :
    IsOpenEmbedding fun s : ℝ => halfLineMk (t * Real.exp s) := by
  have hpos : ∀ s : ℝ, 0 ≤ t * Real.exp s := fun s => (mul_pos ht (Real.exp_pos s)).le
  refine .of_continuous_injective_isOpenMap
    (Manifold.continuous_halfLineMk.comp (continuous_const.mul Real.continuous_exp))
    (fun s s' e => ?_) fun V hV => ?_
  · have h := congrArg halfLineCoord e
    simpa [hpos, ht.ne'] using h
  · have h : IsOpen ((fun s => t * Real.exp s) '' V) :=
      ((Homeomorph.mulLeft₀ t ht.ne').isOpenEmbedding.comp
        Real.isOpenEmbedding_exp).isOpenMap V hV
    convert h.preimage Manifold.continuous_halfLineCoord using 1
    ext p
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simp [hpos s]⟩
    · rintro ⟨s, hs, e⟩
      exact ⟨s, hs, by simp [e]⟩

/-- A level of the first leg crosses the arc between the legs once. -/
theorem crossOnce_legLevel_legArc (hW : IsStandardPants W ι) {t : ℝ} (ht : 0 < t) :
    CrossOnce (legLevel W t) (legArc ι) := by
  let φ : ℝ × ℝ → W.carrier := fun p =>
    W.inCollar (halfLineMk (t * Real.exp p.2), Sum.inl (circleArc p.1))
  have hφ : IsOpenEmbedding φ :=
    W.isOpenEmbedding_inCollar.comp (((isOpenEmbedding_halfLineMk_exp ht).prodMap
      (IsOpenEmbedding.inl.comp isOpenEmbedding_circleArc)).comp
        (Homeomorph.prodComm ℝ ℝ).isOpenEmbedding)
  have hre : ∀ (s : ℝ) (w : Circle), 0 ≤ s → W.inCollar (halfLineMk s, Sum.inl w) ∈ legArc ι →
      w = 1 := fun s w _ => (inl_mem_legArc_iff hW s w).1
  have hmem : ∀ s : ℝ, 0 ≤ s → W.inCollar (halfLineMk s, Sum.inl (1 : Circle)) ∈ legArc ι :=
    fun s _ => (inl_mem_legArc_iff hW s 1).2 rfl
  refine ⟨φ, hφ, subset_antisymm ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨⟨w, rfl⟩, hw⟩
    obtain rfl := hre t w ht.le hw
    simp [φ, circleArc_zero]
  · rintro _ rfl
    simp only [φ, circleArc_zero, Real.exp_zero, mul_one]
    exact ⟨⟨1, rfl⟩, hmem t ht.le⟩
  · ext p
    constructor
    · rintro ⟨w, e⟩
      have h := congrArg (fun z => halfLineCoord z.1) (W.injective_inCollar e)
      simpa [ht.le, ht.ne', (mul_pos ht (Real.exp_pos p.2)).le] using h.symm
    · intro h
      exact ⟨circleArc p.1, by simp [φ, show p.2 = 0 from h]⟩
  · ext p
    constructor
    · intro h
      exact circleArc_eq_one.1 (hre _ _ (mul_pos ht (Real.exp_pos _)).le h)
    · intro h
      simp only [mem_preimage, φ, circleArc_eq_one.2 h]
      exact hmem _ (mul_pos ht (Real.exp_pos _)).le

/-- **The meridian crosses the longitude once.** -/
theorem crossOnce_handle (hW : IsStandardPants W ι) {t : ℝ} (ht : 0 < t) :
    CrossOnce (handleMeridian W t) (handleLongitude W ι) := by
  refine (isInteriorPiece_glueL W.reverse W).crossOnce (crossOnce_legLevel_legArc hW ht)
    (fun w hw => ?_) (preimage_glueL_handleMeridian t) preimage_glueL_handleLongitude
    fun z hz => image_subset_range _ _ hz.1
  rw [isInteriorPoint_iff_notMem]
  exact ⟨fun y => (ne_end_of_mem_legLevel ht hw.1).2 y,
    fun y => (ne_end_of_mem_legLevel ht hw.1).1 y⟩

end BordismPresentation.Generation
