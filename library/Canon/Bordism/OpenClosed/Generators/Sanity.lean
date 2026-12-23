/-
Tests for the generators of open-closed cobordisms.
-/
import Canon.Bordism.OpenClosed.Cylinder.Sanity
import Canon.Bordism.OpenClosed.DisjointUnion
import Canon.Bordism.OpenClosed.Generators
import Canon.Bordism.OpenClosed.Glue
import Canon.Bordism.OpenClosed.Relabel
import Canon.Bordism.PantsCobordism
import Canon.Lemmas.OpenClosedBordism.Equiv
import Canon.Lemmas.OpenClosedBordism.GlueEuler
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedBordism.PlanarBoundary
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorEuler
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Lemmas.PlanarDomain.Connected

/-!
# Tests for the generators

Each generator is determined by its model, is connected, has the expected free boundary and the
expected order of its ends, and differs from the disconnected cobordism with the same ends.
The zipper preserves the unit and the multiplication, and followed by the cozipper it gives a
cylinder with one window.
-/

noncomputable section

namespace OpenClosedBordism.GeneratorsSanity

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold PlanarDomain
open CompactOrientedCurve (circleVal intervalVal)

variable {X Y : CompactOrientedCurve}

theorem reverse_inEnd (W : OpenClosedBordism X Y) : W.reverse.inEnd = W.outEnd := rfl

theorem reverse_outEnd (W : OpenClosedBordism X Y) : W.reverse.outEnd = W.inEnd := rfl

theorem reverse_reverse (W : OpenClosedBordism X Y) : W.reverse.reverse.Equiv W := by
  refine ⟨Diffeomorph.refl _ _ _, ?_, fun _ => rfl, fun _ => rfl⟩
  show (- -W.orientation).Preserves W.orientation _
  rw [Manifold.Orientation.neg_neg]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

theorem not_preservesAt_reverse (W : OpenClosedBordism X Y) (w : W.carrier) :
    ¬ W.orientation.PreservesAt W.reverse.orientation (id : W.carrier → W.carrier) w := by
  have : IsManifold quarterPlane 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  exact fun h => (W.orientation.preservesAt_id w).not_neg h

theorem preserves_id_reverse (W : OpenClosedBordism X Y) :
    W.orientation.Reverses W.reverse.orientation (id : W.carrier → W.carrier) := by
  have : IsManifold quarterPlane 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  show W.orientation.Preserves (- -W.orientation) id
  rw [Manifold.Orientation.neg_neg]
  exact fun w => W.orientation.preservesAt_id w

theorem disc_model : ∃ ι, IsStandardDisc disc ι :=
  Classical.choose_spec exists_isStandardDisc

theorem pants_model : ∃ ι, IsStandardPants pants ι :=
  Classical.choose_spec exists_isStandardPants

theorem merge_model : ∃ ι, IsStandardMerge merge ι :=
  Classical.choose_spec exists_isStandardMerge

theorem halfDisc_model : ∃ ι, IsStandardHalfDisc halfDisc ι :=
  Classical.choose_spec exists_isStandardHalfDisc

theorem zipper_model : ∃ ι, IsStandardZipper zipper ι :=
  Classical.choose_spec exists_isStandardZipper

theorem equiv_disc {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) : W.Equiv disc := by
  obtain ⟨κ, h'⟩ := disc_model
  exact equiv_of_isPlanarEmbedding h.1 h'.1 (h.2.1.trans h'.2.1.symm) (fun x => isEmptyElim x)
    fun y => (h.2.2 y).trans (h'.2.2 y).symm

theorem equiv_halfDisc
    {W : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    {ι : W.carrier → ℂ} (h : IsStandardHalfDisc W ι) : W.Equiv halfDisc := by
  obtain ⟨κ, h'⟩ := halfDisc_model
  exact equiv_of_isPlanarEmbedding h.1 h'.1 (h.2.1.trans h'.2.1.symm) (fun x => isEmptyElim x)
    fun y => (h.2.2 y).trans (h'.2.2 y).symm

theorem equiv_zipper
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    {ι : W.carrier → ℂ} (h : IsStandardZipper W ι) : W.Equiv zipper := by
  obtain ⟨κ, h'⟩ := zipper_model
  exact equiv_of_isPlanarEmbedding h.1 h'.1 (h.2.1.trans h'.2.1.symm)
    (fun x => (h.2.2.1 x).trans (h'.2.2.1 x).symm) fun y => (h.2.2.2 y).trans (h'.2.2.2 y).symm

theorem equiv_pants
    {W : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
      CompactOrientedCurve.circle} {ι : W.carrier → ℂ} (h : IsStandardPants W ι) :
    W.Equiv pants := by
  obtain ⟨κ, h'⟩ := pants_model
  refine equiv_of_isPlanarEmbedding h.1 h'.1 (h.2.1.trans h'.2.1.symm) ?_
    fun y => (h.2.2.2.2 y).trans (h'.2.2.2.2 y).symm
  rintro (x | x)
  · exact (h.2.2.1 x).trans (h'.2.2.1 x).symm
  · exact (h.2.2.2.1 x).trans (h'.2.2.2.1 x).symm

theorem equiv_merge
    {W : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval} {ι : W.carrier → ℂ} (h : IsStandardMerge W ι) :
    W.Equiv merge := by
  obtain ⟨κ, h'⟩ := merge_model
  refine equiv_of_isPlanarEmbedding h.1 h'.1 (h.2.1.trans h'.2.1.symm) ?_
    fun y => (h.2.2.2.2 y).trans (h'.2.2.2.2 y).symm
  rintro (x | x)
  · exact (h.2.2.1 x).trans (h'.2.2.1 x).symm
  · exact (h.2.2.2.1 x).trans (h'.2.2.2.1 x).symm

theorem pants_order : ∃ ι : pants.carrier → ℂ, pants.IsPlanarEmbedding ι ∧
    ∀ x x' y, (ι (pants.inEnd (Sum.inl x))).re < 0 ∧ 0 < (ι (pants.inEnd (Sum.inr x'))).re ∧
      ‖ι (pants.inEnd (Sum.inl x))‖ < ‖ι (pants.outEnd y)‖ := by
  obtain ⟨ι, he, -, hl, hr, ho⟩ := pants_model
  refine ⟨ι, he, fun x x' y => ⟨?_, ?_, ?_⟩⟩
  · have hn : ‖circleVal x‖ = 1 := Circle.norm_coe _
    rw [hl]
    have := (abs_le.1 (Complex.abs_re_le_norm (circleVal x))).2
    simp
    linarith
  · have hn : ‖circleVal x'‖ = 1 := Circle.norm_coe _
    rw [hr]
    have := (abs_le.1 (Complex.abs_re_le_norm (circleVal x'))).1
    simp
    linarith
  · rw [hl, ho]
    calc ‖-1 / 2 + circleVal x / 4‖ ≤ ‖(-1 / 2 : ℂ)‖ + ‖circleVal x / 4‖ := norm_add_le _ _
      _ < ‖circleVal y‖ := by
        rw [show ‖circleVal y‖ = 1 from Circle.norm_coe _, norm_div,
          show ‖circleVal x / 4‖ = 1 / 4 by
            rw [norm_div, show ‖circleVal x‖ = 1 from Circle.norm_coe _]; norm_num]
        norm_num

theorem merge_order : ∃ ι : merge.carrier → ℂ, merge.IsPlanarEmbedding ι ∧
    ∀ x x' y, (ι (merge.inEnd (Sum.inl x))).re ≤ 1 ∧ 2 ≤ (ι (merge.inEnd (Sum.inr x'))).re ∧
      (ι (merge.outEnd y)).im = 0 ∧ 1 ≤ (ι (merge.inEnd (Sum.inl x))).im ∧
      (intervalVal x = 0 → (ι (merge.inEnd (Sum.inl x))).re = 0) ∧
      (intervalVal y = 0 → (ι (merge.outEnd y)).re = 1) := by
  obtain ⟨ι, he, -, hl, hr, ho⟩ := merge_model
  refine ⟨ι, he, fun x x' y => ?_⟩
  have h0 : 0 ≤ intervalVal x ∧ intervalVal x ≤ 1 :=
    Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x
  have h1 : 0 ≤ intervalVal x' ∧ intervalVal x' ≤ 1 :=
    Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x'
  rw [hl, hr, ho]
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · simpa using h0.2
  · simpa using h1.1
  · simp
  · simpa using h0.1
  · simpa using h
  · simp [h]

theorem zipper_order : ∃ ι : zipper.carrier → ℂ, zipper.IsPlanarEmbedding ι ∧
    ∀ x y, ‖ι (zipper.inEnd x)‖ < ‖ι (zipper.outEnd y)‖ ∧
      (intervalVal y = 0 → (ι (zipper.outEnd y)).re < 0) := by
  obtain ⟨ι, he, -, hi, ho⟩ := zipper_model
  refine ⟨ι, he, fun x y => ⟨?_, fun h => ?_⟩⟩
  · rw [hi, ho, norm_div, show ‖circleVal x‖ = 1 from Circle.norm_coe _]
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    simp
    norm_num
  · rw [ho, h]
    simp

/-- The pair of pants is the surface of the pair of pants of the oriented bordism category: a
model of either has the same image in the plane and the same three parametrised boundary
circles. -/
theorem pants_eq_bordism_pants {ι : pants.carrier → ℂ} (h : IsStandardPants pants ι)
    {W : BordismB (BordismB.circle.sum BordismB.circle) BordismB.circle} {κ : W.carrier → ℂ}
    (h' : BordismB.pantsCobordism.IsModel W κ) :
    range ι = range κ ∧ ∀ (z : Circle) (x : CompactOrientedCurve.circle.carrier), circleVal x = z →
      ι (pants.inEnd (Sum.inl x)) = κ (W.inCollar (halfLineMk 0, Sum.inl z)) ∧
        ι (pants.inEnd (Sum.inr x)) = κ (W.inCollar (halfLineMk 0, Sum.inr z)) ∧
        ι (pants.outEnd x) = κ (W.outCollar (halfLineMk 0, z)) := by
  obtain ⟨-, hr, hl, hri, ho⟩ := h
  obtain ⟨-, hr', hl', hri', ho'⟩ := h'
  refine ⟨?_, fun z x hx => ⟨?_, ?_, ?_⟩⟩
  · rw [hr, hr']
    ext z
    simp only [mem_setOf_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Set.mem_union,
      not_or, not_lt, dist_eq_norm, sub_zero]
    rw [show z - -1 / 2 = z + 1 / 2 by ring]
  · rw [hl x, hl' z, hx]
  · rw [hri x, hri' z, hx]
  · rw [ho x, ho' z, hx]

theorem exists_circleVal_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ x : CompactOrientedCurve.circle.carrier, circleVal x = z := by
  refine ⟨(OverHalfSpace.diffeomorph 1 Circle ∞) ⟨z, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
  exact congrArg Subtype.val ((OverHalfSpace.diffeomorph 1 Circle ∞).symm_apply_apply _)

theorem mem_interior_circle (x : CompactOrientedCurve.circle.carrier) :
    x ∈ (𝓡∂ 1).interior CompactOrientedCurve.circle.carrier :=
  BoundarylessManifold.isInteriorPoint'
    (I := 𝓡∂ 1) (M := OverHalfSpace 1 Circle) x

theorem mem_range_of_notMem_interior {S O : Set ℂ} (hO : IsOpen O) (hOS : O ⊆ S) {z : ℂ}
    (h : z ∉ interior S) : z ∉ O :=
  fun hz => h (interior_maximal hOS hO hz)

theorem disc_freeBoundary : disc.freeBoundary = ∅ := by
  obtain ⟨ι, he, hr, hout⟩ := disc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine eq_empty_iff_forall_notMem.2 fun w hw => hw.2 ?_
  have h1 := (mem_boundary_iff_notMem_interior_range hs ho w).1 hw.1
  rw [hr, interior_closedBall _ one_ne_zero, Metric.mem_ball, dist_zero_right] at h1
  have h2 : ‖ι w‖ ≤ 1 := by simpa [hr] using mem_range_self (f := ι) w
  obtain ⟨y, hy⟩ := exists_circleVal_eq (le_antisymm h2 (not_lt.1 h1))
  exact Or.inr ⟨y, mem_interior_circle y, hs.injective ((hout y).trans hy)⟩

theorem pants_freeBoundary : pants.freeBoundary = ∅ := by
  obtain ⟨ι, he, hr, hl, hr', hout⟩ := pants_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine eq_empty_iff_forall_notMem.2 fun w hw => hw.2 ?_
  have h1 := (mem_boundary_iff_notMem_interior_range hs ho w).1 hw.1
  have hm : ι w ∈ range ι := mem_range_self w
  rw [hr] at h1 hm
  obtain ⟨hm1, hm2, hm3⟩ := hm
  have h2 := mem_range_of_notMem_interior (O := {z : ℂ | ‖z‖ < 1} ∩
    ({z | 1 / 4 < ‖z + 1 / 2‖} ∩ {z | 1 / 4 < ‖z - 1 / 2‖}))
    ((isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.add continuous_const).norm).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)))
    (fun z hz => (⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩ :
      ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖)) h1
  have hcase : ‖ι w‖ = 1 ∨ ‖ι w + 1 / 2‖ = 1 / 4 ∨ ‖ι w - 1 / 2‖ = 1 / 4 := by
    by_contra hne
    push Not at hne
    exact h2 ⟨lt_of_le_of_ne hm1 hne.1, lt_of_le_of_ne hm2 (Ne.symm hne.2.1),
      lt_of_le_of_ne hm3 (Ne.symm hne.2.2)⟩
  rcases hcase with h | h | h
  · obtain ⟨y, hy⟩ := exists_circleVal_eq h
    exact Or.inr ⟨y, mem_interior_circle y, hs.injective ((hout y).trans hy)⟩
  · obtain ⟨x, hx⟩ := exists_circleVal_eq (z := 4 * (ι w + 1 / 2))
      (by rw [norm_mul, h]; norm_num)
    refine Or.inl ⟨Sum.inl x, ?_, hs.injective ((hl x).trans (by rw [hx]; ring))⟩
    exact ModelWithCorners.interiorPoint_inl x (mem_interior_circle x)
  · obtain ⟨x, hx⟩ := exists_circleVal_eq (z := 4 * (ι w - 1 / 2))
      (by rw [norm_mul, h]; norm_num)
    refine Or.inl ⟨Sum.inr x, ?_, hs.injective ((hr' x).trans (by rw [hx]; ring))⟩
    exact ModelWithCorners.interiorPoint_inr x (mem_interior_circle x)

theorem top_notMem_interior {S : Set ℂ} {y : ℝ} (h : ∀ z ∈ S, z.im ≤ y) {z : ℂ} (hz : z.im = y) :
    z ∉ interior S := by
  intro hz'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz')
  have h1 := h (z + (ε / 2 : ℝ) * Complex.I) (hball (by
    rw [Metric.mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (by linarith)]
    linarith))
  simp at h1
  linarith

theorem mem_freeBoundary_of_model {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) {z : ℂ} (hz : z ∈ range ι) (hz' : z ∉ interior (range ι))
    (hi : ∀ x, ι (W.inEnd x) ≠ z) (ho : ∀ y, ι (W.outEnd y) ≠ z) :
    ∃ w ∈ W.freeBoundary, ι w = z := by
  obtain ⟨w, rfl⟩ := hz
  refine ⟨w, ⟨(mem_boundary_iff_notMem_interior_range h.isSmoothDomain h.2 w).2 hz', ?_⟩, rfl⟩
  rintro (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩)
  · exact hi x rfl
  · exact ho y rfl

theorem halfDisc_freeBoundary_mid : ∃ w ∈ halfDisc.freeBoundary, ∀ y, w ≠ halfDisc.outEnd y := by
  obtain ⟨ι, he, hr, hout⟩ := halfDisc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  obtain ⟨w, hw, hwz⟩ := mem_freeBoundary_of_model he (z := Complex.I)
    (by rw [hr]; simp; norm_num)
    (by
      rw [hr]
      exact top_notMem_interior (y := 1)
        (fun z hz => (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz.1)) (by simp))
    (fun x => isEmptyElim x)
    (fun y h => by
      rw [hout] at h
      have := congrArg Complex.im h
      simp at this
      norm_num at this)
  refine ⟨w, hw, fun y h => ?_⟩
  rw [h, hout] at hwz
  have := congrArg Complex.im hwz
  simp at this
  norm_num at this

theorem zipper_freeBoundary_mid : ∃ w ∈ zipper.freeBoundary, ∀ y, w ≠ zipper.outEnd y := by
  obtain ⟨ι, he, hr, hin, hout⟩ := zipper_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  obtain ⟨w, hw, hwz⟩ := mem_freeBoundary_of_model he (z := Complex.I)
    (by rw [hr]; simp; norm_num)
    (by
      rw [hr]
      exact top_notMem_interior (y := 1)
        (fun z hz => (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hz.1)) (by simp))
    (fun x h => by
      rw [hin] at h
      have := congrArg (‖·‖) h
      simp [show ‖circleVal x‖ = 1 from Circle.norm_coe _] at this)
    (fun y h => by
      rw [hout] at h
      have := congrArg Complex.im h
      simp at this
      norm_num at this)
  refine ⟨w, hw, fun y h => ?_⟩
  rw [h, hout] at hwz
  have := congrArg Complex.im hwz
  simp at this
  norm_num at this

theorem merge_freeBoundary_mid : ∃ w ∈ merge.freeBoundary,
    (∀ x, w ≠ merge.inEnd x) ∧ ∀ y, w ≠ merge.outEnd y := by
  obtain ⟨ι, he, hr, hl, hr', hout⟩ := merge_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  have hin : ∀ x, ι (merge.inEnd x) ≠ 3 / 2 + 2 * Complex.I := by
    rintro (x | x) h
    · rw [hl] at h
      have h1 := congrArg Complex.im h
      have h2 := congrArg Complex.re h
      simp at h1 h2
      linarith
    · rw [hr'] at h
      have h1 := congrArg Complex.im h
      have h2 := congrArg Complex.re h
      simp at h1 h2
      linarith
  have hout' : ∀ y, ι (merge.outEnd y) ≠ 3 / 2 + 2 * Complex.I := fun y h => by
    rw [hout] at h
    simpa using congrArg Complex.im h
  obtain ⟨w, hw, hwz⟩ := mem_freeBoundary_of_model he (z := 3 / 2 + 2 * Complex.I)
    (by rw [hr]; simp; norm_num)
    (by
      rw [hr]
      exact top_notMem_interior (y := 2) (fun z hz => hz.2.1) (by simp))
    hin hout'
  exact ⟨w, hw, fun x h => hin x (h ▸ hwz), fun y h => hout' y (h ▸ hwz)⟩

theorem preconnectedSpace_of_model {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) (hc : IsPreconnected (range ι)) : PreconnectedSpace W.carrier := by
  have hι := h.isSmoothDomain.contMDiff.continuous.isClosedEmbedding h.isSmoothDomain.injective
  refine ⟨hι.isInducing.isPreconnected_image.1 ?_⟩
  rwa [image_univ]

theorem connected_disc : PreconnectedSpace disc.carrier := by
  obtain ⟨ι, he, hr, -⟩ := disc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact preconnectedSpace_of_model he (hr ▸ (convex_closedBall 0 1).isPreconnected)

theorem convex_halfDisc : Convex ℝ {z : ℂ | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im} := by
  have h : {z : ℂ | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im} =
      Metric.closedBall 0 1 ∩ Complex.imCLM ⁻¹' Ici (-1 / 2) := by
    ext z
    simp
  rw [h]
  exact (convex_closedBall _ _).inter ((convex_Ici _).linear_preimage Complex.imCLM.toLinearMap)

theorem connected_halfDisc : PreconnectedSpace halfDisc.carrier := by
  obtain ⟨ι, he, hr, -⟩ := halfDisc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact preconnectedSpace_of_model he (hr ▸ convex_halfDisc.isPreconnected)

theorem connected_merge : PreconnectedSpace merge.carrier := by
  obtain ⟨ι, he, hr, -⟩ := merge_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine preconnectedSpace_of_model he ?_
  rw [hr]
  refine Convex.isPreconnected fun z hz w hw a b ha hb hab => ?_
  simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hz hw ⊢
  obtain rfl : b = 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem connected_pants : PreconnectedSpace pants.carrier := by
  obtain ⟨ι, he, hr, -⟩ := pants_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine preconnectedSpace_of_model he ?_
  rw [hr, show {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 4 ≤ ‖z + 1 / 2‖ ∧ 1 / 4 ≤ ‖z - 1 / 2‖} =
    region ![(-1 / 2 : ℂ), 1 / 2] (fun _ : Fin 2 => (1 / 4 : ℝ)) from Set.ext fun z => by
      simp only [mem_region, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [sub_eq_add_neg, neg_div]]
  exact (isConnected_region (fun i => by fin_cases i <;> simp)
    fun i => by fin_cases i <;> simp <;> norm_num).isPreconnected

theorem connected_zipper : PreconnectedSpace zipper.carrier := by
  obtain ⟨ι, he, hr, -⟩ := zipper_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine preconnectedSpace_of_model he ?_
  rw [hr]
  have hS : Metric.sphere (0 : ℂ) (1 / 6) ⊆
      {z : ℂ | ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖} := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have := (abs_le.1 (Complex.abs_im_le_norm z)).1
    exact ⟨by linarith, by linarith, hz.ge⟩
  have h6 : ((1 / 6 : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 6) := by simp
  refine isPreconnected_of_forall ((1 / 6 : ℝ) : ℂ) fun z hz => ?_
  obtain ⟨h1, h2, h3⟩ := hz
  have hz0 : 0 < ‖z‖ := by linarith
  set c : ℝ := 1 / 6 / ‖z‖ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := (div_le_one hz0).2 h3
  have hend : ‖(c • z)‖ = 1 / 6 := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_cancel₀ _ hz0.ne']
  refine ⟨segment ℝ z (c • z) ∪ Metric.sphere 0 (1 / 6), union_subset ?_ hS, Or.inr h6,
    Or.inl (left_mem_segment ℝ _ _), IsPreconnected.union (c • z) (right_mem_segment ℝ _ _)
      (mem_sphere_zero_iff_norm.2 hend) (convex_segment _ _).isPreconnected
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 _)⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have e : a • z + b • c • z = (a + b * c) • z := by rw [smul_smul, ← add_smul]
  have ht1 : a + b * c ≤ 1 := by nlinarith
  have ht2 : c ≤ a + b * c := by nlinarith
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [Complex.smul_im, smul_eq_mul]
    nlinarith
  · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    have : c * ‖z‖ = 1 / 6 := div_mul_cancel₀ _ hz0.ne'
    nlinarith

theorem not_equiv_sum {X₁ X₂ Y₁ Y₂ : CompactOrientedCurve} (V₁ : OpenClosedBordism X₁ Y₁)
    (V₂ : OpenClosedBordism X₂ Y₂) [Nonempty V₁.carrier] [Nonempty V₂.carrier]
    {W : OpenClosedBordism X Y} [PreconnectedSpace W.carrier]
    {V : OpenClosedBordism X Y} (e : V.carrier ≃ₜ V₁.carrier ⊕ V₂.carrier) : ¬ W.Equiv V := by
  rintro ⟨ψ, -⟩
  have : PreconnectedSpace (V₁.carrier ⊕ V₂.carrier) :=
    ((ψ.toHomeomorph.trans e).surjective.denseRange.preconnectedSpace
      (ψ.toHomeomorph.trans e).continuous)
  rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl :
    V₁.carrier → V₁.carrier ⊕ V₂.carrier))) with h | h
  · exact (range_nonempty _).ne_empty h
  · obtain ⟨v⟩ := ‹Nonempty V₂.carrier›
    obtain ⟨u, hu⟩ := h.symm.subset (mem_univ (Sum.inr v : V₁.carrier ⊕ V₂.carrier))
    exact Sum.inl_ne_inr hu

theorem nonempty_carrier {W : OpenClosedBordism X Y} (y : Y.carrier) : Nonempty W.carrier :=
  ⟨W.outEnd y⟩

theorem exists_circle_point : Nonempty CompactOrientedCurve.circle.carrier :=
  ⟨OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩

theorem exists_interval_point : Nonempty CompactOrientedCurve.interval.carrier :=
  ⟨(⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)⟩

theorem pants_not_equiv_cap_sum_cylinder :
    ¬ pants.Equiv ((cap.sum (cylinder CompactOrientedCurve.circle)).relabelOut
      (CompactOrientedCurve.emptySum _) (CompactOrientedCurve.preserves_emptySum _)) := by
  have := connected_pants
  obtain ⟨y⟩ := exists_circle_point
  have : Nonempty cap.carrier := ⟨cap.inEnd y⟩
  have : Nonempty (cylinder CompactOrientedCurve.circle).carrier := nonempty_carrier y
  exact not_equiv_sum cap (cylinder CompactOrientedCurve.circle) (Homeomorph.refl _)

theorem merge_not_equiv_halfDiscCap_sum_cylinder :
    ¬ merge.Equiv ((halfDiscCap.sum (cylinder CompactOrientedCurve.interval)).relabelOut
      (CompactOrientedCurve.emptySum _) (CompactOrientedCurve.preserves_emptySum _)) := by
  have := connected_merge
  obtain ⟨y⟩ := exists_interval_point
  have : Nonempty halfDiscCap.carrier := ⟨halfDiscCap.inEnd y⟩
  have : Nonempty (cylinder CompactOrientedCurve.interval).carrier := nonempty_carrier y
  exact not_equiv_sum halfDiscCap (cylinder CompactOrientedCurve.interval) (Homeomorph.refl _)

theorem zipper_not_equiv_cap_sum_halfDisc :
    ¬ zipper.Equiv (((cap.sum halfDisc).relabelOut (CompactOrientedCurve.emptySum _)
      (CompactOrientedCurve.preserves_emptySum _)).relabelIn
        (CompactOrientedCurve.sumEmpty _).symm
        (CompactOrientedCurve.preserves_sumEmpty _).diffeomorph_symm) := by
  have := connected_zipper
  obtain ⟨x⟩ := exists_circle_point
  obtain ⟨y⟩ := exists_interval_point
  have : Nonempty cap.carrier := ⟨cap.inEnd x⟩
  have : Nonempty halfDisc.carrier := nonempty_carrier y
  exact not_equiv_sum cap halfDisc (Homeomorph.refl _)

theorem disc_not_equiv_disc_sum_sphere :
    ¬ disc.Equiv (((disc.sum (glue disc cap)).relabelOut (CompactOrientedCurve.sumEmpty _)
      (CompactOrientedCurve.preserves_sumEmpty _)).relabelIn
        (CompactOrientedCurve.sumEmpty _).symm
        (CompactOrientedCurve.preserves_sumEmpty _).diffeomorph_symm) := by
  have := connected_disc
  obtain ⟨y⟩ := exists_circle_point
  have : Nonempty disc.carrier := nonempty_carrier y
  have : Nonempty (glue disc cap).carrier := ⟨glueInl disc cap (disc.outEnd y)⟩
  exact not_equiv_sum disc (glue disc cap) (Homeomorph.refl _)

theorem halfDisc_not_equiv_halfDisc_sum_sphere :
    ¬ halfDisc.Equiv (((halfDisc.sum (glue disc cap)).relabelOut (CompactOrientedCurve.sumEmpty _)
      (CompactOrientedCurve.preserves_sumEmpty _)).relabelIn
        (CompactOrientedCurve.sumEmpty _).symm
        (CompactOrientedCurve.preserves_sumEmpty _).diffeomorph_symm) := by
  have := connected_halfDisc
  obtain ⟨y⟩ := exists_circle_point
  obtain ⟨u⟩ := exists_interval_point
  have : Nonempty halfDisc.carrier := nonempty_carrier u
  have : Nonempty (glue disc cap).carrier := ⟨glueInl disc cap (disc.outEnd y)⟩
  exact not_equiv_sum halfDisc (glue disc cap) (Homeomorph.refl _)

/-- The four co-generators are the generators read backwards. -/
theorem cogenerators_eq :
    cap = disc.reverse ∧ copants = pants.reverse ∧ halfDiscCap = halfDisc.reverse ∧
      cozipper = zipper.reverse :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cap_inEnd_freeBoundary : cap.freeBoundary = disc.freeBoundary := by
  show quarterPlane.boundary disc.carrier \ _ = quarterPlane.boundary disc.carrier \ _
  rw [union_comm]
  rfl

theorem cap_model : ∃ ι : cap.carrier → ℂ, IsSmoothDomain quarterPlane ι ∧
    cap.orientation.Reverses planeOrientation ι ∧ range ι = Metric.closedBall 0 1 ∧
    ∀ x, ι (cap.inEnd x) = circleVal x := by
  obtain ⟨ι, he, hr, hout⟩ := disc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact ⟨ι, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hr, hout⟩

theorem copants_order : ∃ ι : copants.carrier → ℂ, IsSmoothDomain quarterPlane ι ∧
    copants.orientation.Reverses planeOrientation ι ∧
    ∀ x x' y, (ι (copants.outEnd (Sum.inl x))).re < 0 ∧
      0 < (ι (copants.outEnd (Sum.inr x'))).re ∧
      ‖ι (copants.outEnd (Sum.inl x))‖ < ‖ι (copants.inEnd y)‖ := by
  obtain ⟨ι, he, h⟩ := pants_order
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact ⟨ι, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, h⟩

theorem split_order : ∃ ι : split.carrier → ℂ, IsSmoothDomain quarterPlane ι ∧
    split.orientation.Reverses planeOrientation ι ∧
    ∀ x x' y, (ι (split.outEnd (Sum.inl x))).re ≤ 1 ∧ 2 ≤ (ι (split.outEnd (Sum.inr x'))).re ∧
      (ι (split.inEnd y)).im = 0 ∧ 1 ≤ (ι (split.outEnd (Sum.inl x))).im ∧
      (intervalVal x = 0 → (ι (split.outEnd (Sum.inl x))).re = 0) ∧
      (intervalVal y = 0 → (ι (split.inEnd y)).re = 1) := by
  obtain ⟨ι, he, h⟩ := merge_order
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact ⟨ι, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, h⟩

theorem cozipper_order : ∃ ι : cozipper.carrier → ℂ, IsSmoothDomain quarterPlane ι ∧
    cozipper.orientation.Reverses planeOrientation ι ∧
    ∀ x y, ‖ι (cozipper.outEnd x)‖ < ‖ι (cozipper.inEnd y)‖ ∧
      (intervalVal y = 0 → (ι (cozipper.inEnd y)).re < 0) := by
  obtain ⟨ι, he, h⟩ := zipper_order
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  exact ⟨ι, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, h⟩

theorem halfDiscCap_model : ∃ ι : halfDiscCap.carrier → ℂ, IsSmoothDomain quarterPlane ι ∧
    halfDiscCap.orientation.Reverses planeOrientation ι ∧
    ∀ x, (ι (halfDiscCap.inEnd x)).im = -1 / 2 ∧
      (intervalVal x = 0 → (ι (halfDiscCap.inEnd x)).re < 0) := by
  obtain ⟨ι, he, -, hout⟩ := halfDisc_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  refine ⟨ι, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, fun x => ?_⟩
  rw [show ι (halfDiscCap.inEnd x) = _ from hout x]
  exact ⟨by simp; norm_num, fun h => by simp [h]⟩

theorem connected_copants : PreconnectedSpace copants.carrier := connected_pants

theorem connected_split : PreconnectedSpace split.carrier := connected_merge

theorem connected_cozipper : PreconnectedSpace cozipper.carrier := connected_zipper

theorem connected_cap : PreconnectedSpace cap.carrier := connected_disc

theorem connected_halfDiscCap : PreconnectedSpace halfDiscCap.carrier := connected_halfDisc

theorem copants_not_equiv_disc_sum_cylinder :
    ¬ copants.Equiv ((disc.sum (cylinder CompactOrientedCurve.circle)).relabelIn
      (CompactOrientedCurve.emptySum _).symm
      (CompactOrientedCurve.preserves_emptySum _).diffeomorph_symm) := by
  have := connected_copants
  obtain ⟨y⟩ := exists_circle_point
  have : Nonempty disc.carrier := nonempty_carrier y
  have : Nonempty (cylinder CompactOrientedCurve.circle).carrier := nonempty_carrier y
  exact not_equiv_sum disc (cylinder CompactOrientedCurve.circle) (Homeomorph.refl _)

theorem split_not_equiv_halfDisc_sum_cylinder :
    ¬ split.Equiv ((halfDisc.sum (cylinder CompactOrientedCurve.interval)).relabelIn
      (CompactOrientedCurve.emptySum _).symm
      (CompactOrientedCurve.preserves_emptySum _).diffeomorph_symm) := by
  have := connected_split
  obtain ⟨y⟩ := exists_interval_point
  have : Nonempty halfDisc.carrier := nonempty_carrier y
  have : Nonempty (cylinder CompactOrientedCurve.interval).carrier := nonempty_carrier y
  exact not_equiv_sum halfDisc (cylinder CompactOrientedCurve.interval) (Homeomorph.refl _)

theorem cozipper_not_equiv_halfDiscCap_sum_disc :
    ¬ cozipper.Equiv (((halfDiscCap.sum disc).relabelOut (CompactOrientedCurve.emptySum _)
      (CompactOrientedCurve.preserves_emptySum _)).relabelIn
        (CompactOrientedCurve.sumEmpty _).symm
        (CompactOrientedCurve.preserves_sumEmpty _).diffeomorph_symm) := by
  have := connected_cozipper
  obtain ⟨x⟩ := exists_interval_point
  obtain ⟨y⟩ := exists_circle_point
  have : Nonempty halfDiscCap.carrier := ⟨halfDiscCap.inEnd x⟩
  have : Nonempty disc.carrier := nonempty_carrier y
  exact not_equiv_sum halfDiscCap disc (Homeomorph.refl _)

theorem conj_preserves_neg (z : ℂ) :
    planeOrientation.PreservesAt (-planeOrientation) (starRingEnd ℂ : ℂ → ℂ) z := by
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg Complex.finrank_real_complex
    Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI (planeOrientation_toFun _)
    (planeOrientation_toFun _) ?_
  have e : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ : ℂ → ℂ) z v = starRingEnd ℂ v :=
    fun v => by
      rw [mfderiv_eq_fderiv]
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) Complex.conjCLE.fderiv
  have hd : (Complex.basisOneI.det fun i => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ : ℂ → ℂ) z
      (Complex.basisOneI i)) = -1 :=
    ((congrArg (fun f => Complex.basisOneI.det f) (funext fun i => e _)).trans
      (basisOneI_det _)).trans (by simp)
  exact lt_of_eq_of_lt hd (by norm_num)

theorem not_isPlanarEmbedding_conj {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) (w : W.carrier) :
    ¬ W.IsPlanarEmbedding ((starRingEnd ℂ : ℂ → ℂ) ∘ ι) := fun h' => by
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (starRingEnd ℂ : ℂ → ℂ) (ι w) :=
    Complex.conjCLE.differentiableAt.mdifferentiableAt
  exact (h'.2 w).not_neg ((conj_preserves_neg (ι w)).comp (h.2 w) hc
    ((h.isSmoothDomain.contMDiff w).mdifferentiableAt (by simp)))

/-- In every standard pair of pants the first circle lies on the left and the second on the
right. -/
theorem re_of_isStandardPants
    {W : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
      CompactOrientedCurve.circle} {ι : W.carrier → ℂ} (h : IsStandardPants W ι)
    (x x' : CompactOrientedCurve.circle.carrier) :
    (ι (W.inEnd (Sum.inl x))).re < 0 ∧ 0 < (ι (W.inEnd (Sum.inr x'))).re := by
  have hx := (abs_le.1 (Complex.abs_re_le_norm (circleVal x))).2
  have hx' := (abs_le.1 (Complex.abs_re_le_norm (circleVal x'))).1
  rw [show ‖circleVal x‖ = 1 from Circle.norm_coe _] at hx
  rw [show ‖circleVal x'‖ = 1 from Circle.norm_coe _] at hx'
  rw [h.2.2.1, h.2.2.2.1]
  simp
  constructor <;> linarith

/-- In every standard zipper the point `1` of the incoming circle goes to `1 / 6`. -/
theorem inEnd_of_isStandardZipper
    {W : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    {ι : W.carrier → ℂ} (h : IsStandardZipper W ι) {x : CompactOrientedCurve.circle.carrier}
    (hx : circleVal x = 1) : ι (W.inEnd x) = 1 / 6 := by
  rw [h.2.2.1, hx]

theorem re_of_isStandardMerge
    {W : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval} {ι : W.carrier → ℂ} (h : IsStandardMerge W ι)
    (x x' : CompactOrientedCurve.interval.carrier) :
    (ι (W.inEnd (Sum.inl x))).re ≤ 1 ∧ 2 ≤ (ι (W.inEnd (Sum.inr x'))).re := by
  have h0 : 0 ≤ intervalVal x ∧ intervalVal x ≤ 1 :=
    Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x
  have h1 : 0 ≤ intervalVal x' ∧ intervalVal x' ≤ 1 :=
    Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x'
  rw [h.2.2.1, h.2.2.2.1]
  exact ⟨by simpa using h0.2, by simpa using h1.1⟩

theorem mem_boundary_interval {x : CompactOrientedCurve.interval.carrier}
    (hx : intervalVal x = 0 ∨ intervalVal x = 1) :
    x ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier := by
  show (x : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1)
  rw [boundary_Icc]
  exact hx.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

theorem mem_interior_interval {x : CompactOrientedCurve.interval.carrier}
    (h0 : 0 < intervalVal x) (h1 : intervalVal x < 1) :
    x ∈ (𝓡∂ 1).interior CompactOrientedCurve.interval.carrier := by
  refine ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
  have hb' : (x : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := hb
  rw [boundary_Icc] at hb'
  rcases hb' with h | h
  · exact h0.ne' (congrArg Subtype.val h)
  · exact h1.ne (congrArg Subtype.val h)

theorem cap_freeBoundary : cap.freeBoundary = ∅ :=
  cap_inEnd_freeBoundary.trans disc_freeBoundary

theorem freeBoundary_reverse (W : OpenClosedBordism X Y) :
    W.reverse.freeBoundary = W.freeBoundary := by
  show quarterPlane.boundary W.carrier \ _ = quarterPlane.boundary W.carrier \ _
  rw [union_comm]
  rfl

theorem copants_freeBoundary : copants.freeBoundary = ∅ :=
  (freeBoundary_reverse pants).trans pants_freeBoundary

theorem isPreconnected_arc : IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ -1 / 2 ≤ z.im} := by
  let f : ℝ → ℂ := fun t => ⟨2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)⟩
  have hf : Continuous f := by
    have : f = fun t => Complex.equivRealProdCLM.symm
        (2 * t / (1 + t ^ 2), (1 - t ^ 2) / (1 + t ^ 2)) := rfl
    rw [this]
    fun_prop (disch := intro t; positivity)
  have hA : {z : ℂ | ‖z‖ = 1 ∧ -1 / 2 ≤ z.im} = f '' Icc (-√3) √3 := by
    ext z
    constructor
    · rintro ⟨hn, hi⟩
      have hn' : z.re ^ 2 + z.im ^ 2 = 1 := by
        rw [← one_pow 2, ← hn, Complex.sq_norm, Complex.normSq_apply]
        ring
      have hd : 0 < 1 + z.im := by linarith
      refine ⟨z.re / (1 + z.im), ?_, ?_⟩
      · have hsq : (z.re / (1 + z.im)) ^ 2 ≤ 3 := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          nlinarith
        exact abs_le.1 (Real.abs_le_sqrt hsq)
      · have e : 1 + (z.re / (1 + z.im)) ^ 2 = 2 / (1 + z.im) := by
          field_simp
          nlinarith
        apply Complex.ext
        · show 2 * (z.re / (1 + z.im)) / (1 + (z.re / (1 + z.im)) ^ 2) = z.re
          rw [e]
          field_simp
        · show (1 - (z.re / (1 + z.im)) ^ 2) / (1 + (z.re / (1 + z.im)) ^ 2) = z.im
          rw [e]
          field_simp
          nlinarith
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      have ht : t ^ 2 ≤ 3 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hp : 0 < 1 + t ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_def, Complex.normSq_apply]
        rw [show (2 * t / (1 + t ^ 2)) * (2 * t / (1 + t ^ 2)) +
          ((1 - t ^ 2) / (1 + t ^ 2)) * ((1 - t ^ 2) / (1 + t ^ 2)) = 1 by field_simp; ring]
        exact Real.sqrt_one
      · show -1 / 2 ≤ (1 - t ^ 2) / (1 + t ^ 2)
        rw [le_div_iff₀ hp]
        linarith
  rw [hA]
  exact isPreconnected_Icc.image _ hf.continuousOn

theorem notMem_interior_of_norm_eq_one {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) : z ∉ interior S := by
  intro hz'
  have h := interior_mono (t := Metric.closedBall (0 : ℂ) 1)
    (fun u hu => mem_closedBall_zero_iff.2 (hS u hu)) hz'
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  exact h.ne hz

theorem isPreconnected_freeBoundary_of_arc {W : OpenClosedBordism X Y} {ι : W.carrier → ℂ}
    (h : W.IsPlanarEmbedding ι) (hA : {z : ℂ | ‖z‖ = 1 ∧ -1 / 2 ≤ z.im} ⊆ range ι)
    (hmem : ∀ w, w ∈ W.freeBoundary ↔ ‖ι w‖ = 1) (him : ∀ w, -1 / 2 ≤ (ι w).im) :
    IsPreconnected W.freeBoundary := by
  have hι := h.isSmoothDomain.contMDiff.continuous.isClosedEmbedding h.isSmoothDomain.injective
  refine hι.isInducing.isPreconnected_image.1 ?_
  have e : ι '' W.freeBoundary = {z : ℂ | ‖z‖ = 1 ∧ -1 / 2 ≤ z.im} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hmem w).1 hw, him w⟩
    · rintro hz
      obtain ⟨w, rfl⟩ := hA hz
      exact ⟨w, (hmem w).2 hz.1, rfl⟩
  rw [e]
  exact isPreconnected_arc

theorem norm_chord_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖((√3 / 2 * (2 * t - 1) : ℝ) : ℂ) - Complex.I / 2‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht : (2 * t - 1) * (2 * t - 1) < 1 := by nlinarith
  calc √3 / 2 * (2 * t - 1) * (√3 / 2 * (2 * t - 1)) + 2⁻¹ * 2⁻¹
      = √3 * √3 / 4 * ((2 * t - 1) * (2 * t - 1)) + 1 / 4 := by ring
    _ < 1 := by rw [h3]; linarith

theorem exists_chord_eq {z : ℂ} (hz : z.im = -1 / 2) (hn : ‖z‖ < 1) :
    ∃ y : CompactOrientedCurve.interval.carrier, 0 < intervalVal y ∧ intervalVal y < 1 ∧
      ((√3 / 2 * (2 * intervalVal y - 1) : ℝ) : ℂ) - Complex.I / 2 = z := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hr : z.re ^ 2 < 3 / 4 := by
    have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply, hz] at this
    nlinarith
  have hb : |z.re| < √3 / 2 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have e : √3 / 2 * (2 * ((z.re / (√3 / 2) + 1) / 2) - 1) = z.re := by
    field_simp
    ring
  have h0 : 0 < (z.re / (√3 / 2) + 1) / 2 := by
    have : -1 < z.re / (√3 / 2) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have h1 : (z.re / (√3 / 2) + 1) / 2 < 1 := by
    have : z.re / (√3 / 2) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨(⟨_, h0.le, h1.le⟩ : Icc (0 : ℝ) 1), h0, h1, ?_⟩
  show ((√3 / 2 * (2 * ((z.re / (√3 / 2) + 1) / 2) - 1) : ℝ) : ℂ) - Complex.I / 2 = z
  rw [e]
  apply Complex.ext <;> simp [hz]
  ring

theorem mem_freeBoundary_halfDisc_iff {ι : halfDisc.carrier → ℂ}
    (h : IsStandardHalfDisc halfDisc ι) (w : halfDisc.carrier) :
    w ∈ halfDisc.freeBoundary ↔ ‖ι w‖ = 1 := by
  obtain ⟨he, hr, hout⟩ := h
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  have hm : ‖ι w‖ ≤ 1 ∧ -1 / 2 ≤ (ι w).im := by
    have := mem_range_self (f := ι) w
    rwa [hr] at this
  have hb := mem_boundary_iff_notMem_interior_range hs ho w
  constructor
  · intro hw
    by_contra hne
    have hlt : ‖ι w‖ < 1 := lt_of_le_of_ne hm.1 hne
    have h1 := hb.1 hw.1
    rw [hr] at h1
    have h2 := mem_range_of_notMem_interior (O := {z : ℂ | ‖z‖ < 1} ∩ {z | -1 / 2 < z.im})
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im))
      (fun z hz => (⟨le_of_lt hz.1, le_of_lt hz.2⟩ : ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im)) h1
    have him : (ι w).im = -1 / 2 :=
      le_antisymm (not_lt.1 fun hh => h2 ⟨hlt, hh⟩) hm.2
    obtain ⟨y, h0, h1', hy⟩ := exists_chord_eq him hlt
    exact hw.2 (Or.inr ⟨y, mem_interior_interval h0 h1', hs.injective ((hout y).trans hy)⟩)
  · intro hn
    refine ⟨hb.2 (hr ▸ notMem_interior_of_norm_eq_one (fun z hz => hz.1) hn), ?_⟩
    rintro (⟨x, -, -⟩ | ⟨y, hy, rfl⟩)
    · exact isEmptyElim x
    · have h0 : 0 < intervalVal y ∧ intervalVal y < 1 := by
        have hmem : intervalVal y ∈ Icc (0 : ℝ) 1 :=
          Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) y
        have hb' := fun h => ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hy
          (mem_boundary_interval h)
        exact ⟨lt_of_le_of_ne hmem.1 fun e => hb' (Or.inl e.symm),
          lt_of_le_of_ne hmem.2 fun e => hb' (Or.inr e)⟩
      rw [hout] at hn
      exact (norm_chord_lt h0.1 h0.2).ne hn

theorem isPreconnected_freeBoundary_halfDisc : IsPreconnected halfDisc.freeBoundary := by
  obtain ⟨ι, h⟩ := halfDisc_model
  refine isPreconnected_freeBoundary_of_arc h.1 (fun z hz => h.2.1 ▸ ⟨hz.1.le, hz.2⟩)
    (mem_freeBoundary_halfDisc_iff h) fun w => ?_
  have := mem_range_self (f := ι) w
  rw [h.2.1] at this
  exact this.2

theorem isPreconnected_freeBoundary_halfDiscCap : IsPreconnected halfDiscCap.freeBoundary :=
  (freeBoundary_reverse halfDisc).symm ▸ isPreconnected_freeBoundary_halfDisc

theorem mem_freeBoundary_zipper_iff {ι : zipper.carrier → ℂ}
    (h : IsStandardZipper zipper ι) (w : zipper.carrier) :
    w ∈ zipper.freeBoundary ↔ ‖ι w‖ = 1 := by
  obtain ⟨he, hr, hin, hout⟩ := h
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  have hm : ‖ι w‖ ≤ 1 ∧ -1 / 2 ≤ (ι w).im ∧ 1 / 6 ≤ ‖ι w‖ := by
    have := mem_range_self (f := ι) w
    rwa [hr] at this
  have hb := mem_boundary_iff_notMem_interior_range hs ho w
  constructor
  · intro hw
    by_contra hne
    have hlt : ‖ι w‖ < 1 := lt_of_le_of_ne hm.1 hne
    have hgt : 1 / 6 < ‖ι w‖ := by
      refine lt_of_le_of_ne hm.2.2 fun e => ?_
      obtain ⟨x, hx⟩ := exists_circleVal_eq (z := 6 * ι w) (by
        rw [norm_mul, ← e]
        norm_num)
      exact hw.2 (Or.inl ⟨x, mem_interior_circle x,
        hs.injective ((hin x).trans (by rw [hx]; ring))⟩)
    have h1 := hb.1 hw.1
    rw [hr] at h1
    have h2 := mem_range_of_notMem_interior
      (O := {z : ℂ | ‖z‖ < 1} ∩ ({z | -1 / 2 < z.im} ∩ {z | 1 / 6 < ‖z‖}))
      ((isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt continuous_const continuous_norm)))
      (fun z hz => (⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩ :
        ‖z‖ ≤ 1 ∧ -1 / 2 ≤ z.im ∧ 1 / 6 ≤ ‖z‖)) h1
    have him : (ι w).im = -1 / 2 :=
      le_antisymm (not_lt.1 fun hh => h2 ⟨hlt, hh, hgt⟩) hm.2.1
    obtain ⟨y, h0, h1', hy⟩ := exists_chord_eq him hlt
    exact hw.2 (Or.inr ⟨y, mem_interior_interval h0 h1', hs.injective ((hout y).trans hy)⟩)
  · intro hn
    refine ⟨hb.2 (hr ▸ notMem_interior_of_norm_eq_one (fun z hz => hz.1) hn), ?_⟩
    rintro (⟨x, -, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [hin, norm_div, show ‖circleVal x‖ = 1 from Circle.norm_coe _] at hn
      norm_num at hn
    · have h0 : 0 < intervalVal y ∧ intervalVal y < 1 := by
        have hmem : intervalVal y ∈ Icc (0 : ℝ) 1 :=
          Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) y
        have hb' := fun h => ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hy
          (mem_boundary_interval h)
        exact ⟨lt_of_le_of_ne hmem.1 fun e => hb' (Or.inl e.symm),
          lt_of_le_of_ne hmem.2 fun e => hb' (Or.inr e)⟩
      rw [hout] at hn
      exact (norm_chord_lt h0.1 h0.2).ne hn

theorem isPreconnected_freeBoundary_zipper : IsPreconnected zipper.freeBoundary := by
  obtain ⟨ι, h⟩ := zipper_model
  refine isPreconnected_freeBoundary_of_arc h.1
    (fun z hz => h.2.1 ▸ ⟨hz.1.le, hz.2, by rw [hz.1]; norm_num⟩)
    (mem_freeBoundary_zipper_iff h) fun w => ?_
  have := mem_range_self (f := ι) w
  rw [h.2.1] at this
  exact this.2.1

theorem isPreconnected_freeBoundary_cozipper : IsPreconnected cozipper.freeBoundary :=
  (freeBoundary_reverse zipper).symm ▸ isPreconnected_freeBoundary_zipper

theorem mem_interior_of_sum {x : CompactOrientedCurve.interval.carrier ⊕
      CompactOrientedCurve.interval.carrier}
    (hx : x ∈ (𝓡∂ 1).interior (CompactOrientedCurve.interval.sum
      CompactOrientedCurve.interval).carrier) :
    ∃ x' : CompactOrientedCurve.interval.carrier, (x = Sum.inl x' ∨ x = Sum.inr x') ∧
      0 < intervalVal x' ∧ intervalVal x' < 1 := by
  have h : x ∈ ModelWithCorners.interior (I := 𝓡∂ 1) (CompactOrientedCurve.interval.carrier ⊕
      CompactOrientedCurve.interval.carrier) := hx
  rw [ModelWithCorners.interior_disjointUnion] at h
  rcases h with ⟨x', h, rfl⟩ | ⟨x', h, rfl⟩ <;>
  · have hb := fun e => ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 h
      (mem_boundary_interval e)
    have hm : intervalVal x' ∈ Icc (0 : ℝ) 1 :=
      Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x'
    exact ⟨x', by simp, lt_of_le_of_ne hm.1 fun e => hb (Or.inl e.symm),
      lt_of_le_of_ne hm.2 fun e => hb (Or.inr e)⟩

theorem split_middle : ∃ S : Set split.carrier, IsPreconnected S ∧ S ⊆ split.freeBoundary ∧
    ∃ x x', intervalVal x = 1 ∧ intervalVal x' = 0 ∧
      split.outEnd (Sum.inl x) ∈ S ∧ split.outEnd (Sum.inr x') ∈ S := by
  obtain ⟨ι, he, hr, hl, hr', hout⟩ := merge_model
  obtain ⟨hs, ho⟩ := isPlanarEmbedding_iff.1 he
  have hι := hs.contMDiff.continuous.isClosedEmbedding hs.injective
  let top : Set ℂ := {z | z.im = 2} ∩ ({z | 1 ≤ z.re} ∩ {z | z.re ≤ 2})
  have hsub : top ⊆ range ι := by
    rintro z ⟨h1, h2, h3⟩
    simp only [mem_ofPred_eq] at h1 h2 h3
    rw [hr]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hconv : Convex ℝ top :=
    (convex_hyperplane Complex.imLm.isLinear 2).inter
      ((convex_halfSpace_ge Complex.reLm.isLinear 1).inter
        (convex_halfSpace_le Complex.reLm.isLinear 2))
  have hpre : IsPreconnected (ι ⁻¹' top : Set merge.carrier) :=
    hι.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset hsub]
      exact hconv.isPreconnected)
  obtain ⟨x, -, hx⟩ := exists_intervalVal_eq_one
  obtain ⟨x', -, hx'⟩ := exists_intervalVal_eq_zero
  refine ⟨(ι ⁻¹' top : Set merge.carrier), hpre, fun w hw => ?_, x, x', hx, hx', ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hw
    simp only [mem_ofPred_eq] at h1 h2 h3
    refine (freeBoundary_reverse merge).symm.subset
      ⟨(mem_boundary_iff_notMem_interior_range hs ho w).2 ?_, ?_⟩
    · rw [hr]
      exact top_notMem_interior (y := 2) (fun z hz => hz.2.1) h1
    · rintro (⟨x, hx, rfl⟩ | ⟨y, -, rfl⟩)
      · obtain ⟨x', rfl | rfl, h0, h1'⟩ := mem_interior_of_sum hx
        · rw [hl] at h1
          simp at h1
          linarith
        · rw [hr'] at h1
          simp at h1
          linarith
      · rw [hout] at h1
        simp at h1
  · show ι (merge.inEnd (Sum.inl x)) ∈ top
    rw [hl, hx]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num
  · show ι (merge.inEnd (Sum.inr x')) ∈ top
    rw [hr', hx']
    refine ⟨?_, ?_, ?_⟩ <;> simp

theorem not_equiv_swap
    {W : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval} {ι : W.carrier → ℂ} (h : IsStandardMerge W ι) :
    ¬ W.Equiv (W.relabelIn
      (CompactOrientedCurve.sumComm CompactOrientedCurve.interval CompactOrientedCurve.interval)
      (CompactOrientedCurve.preserves_sumComm CompactOrientedCurve.interval
        CompactOrientedCurve.interval)) := by
  rintro ⟨ψ, -, hin, hout⟩
  obtain ⟨he, hr, hl, hr', ho⟩ := h
  have hbd : ∀ w, w ∈ quarterPlane.boundary W.carrier ↔ ι w ∉ interior (range ι) := fun w =>
    mem_boundary_iff_notMem_interior_range he.isSmoothDomain he.2 w
  let p : CompactOrientedCurve.interval.carrier := (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1)
  let q : CompactOrientedCurve.interval.carrier :=
    (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)
  have hp : intervalVal p = 0 := rfl
  have hq : intervalVal q = 1 / 2 := rfl
  -- the free arc from the start of the outgoing interval to that of the first incoming one
  let S : Set W.carrier := ι ⁻¹' segment ℝ 1 Complex.I
  have hseg : ∀ z ∈ segment ℝ (1 : ℂ) Complex.I,
      z.re + z.im = 1 ∧ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.im ≤ 1 := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hsub : segment ℝ (1 : ℂ) Complex.I ⊆ range ι := fun z hz => by
    obtain ⟨h, h0, h1, h2⟩ := hseg z hz
    rw [hr]
    exact ⟨h1, by linarith, h.ge, by linarith, by linarith, by linarith⟩
  have hS : IsPreconnected S := by
    have hι := he.isSmoothDomain.contMDiff.continuous.isClosedEmbedding he.isSmoothDomain.injective
    refine hι.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
    exact (convex_segment _ _).isPreconnected
  have hu : W.outEnd p ∈ S := by
    rw [mem_preimage]
    rw [ho, hp]
    simpa using left_mem_segment ℝ (1 : ℂ) Complex.I
  have hv : W.inEnd (Sum.inl p) ∈ S := by
    rw [mem_preimage]
    rw [hl, hp]
    simpa using right_mem_segment ℝ (1 : ℂ) Complex.I
  have hψu : ψ (W.outEnd p) = W.outEnd p := hout p
  have hψv : ψ (W.inEnd (Sum.inl p)) = W.inEnd (Sum.inr p) := hin (Sum.inl p)
  have hc : Continuous fun w => (ι (ψ w)).im :=
    Complex.continuous_im.comp (he.isSmoothDomain.contMDiff.continuous.comp ψ.continuous)
  obtain ⟨s, hs, hs'⟩ := hS.intermediate_value hu hv hc.continuousOn
    (show (3 / 2 : ℝ) ∈ Icc ((ι (ψ (W.outEnd p))).im) (ι (ψ (W.inEnd (Sum.inl p)))).im by
      rw [hψu, hψv, ho, hr', hp]
      simp
      norm_num)
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hseg _ hs
  have hsb : s ∈ quarterPlane.boundary W.carrier := by
    rw [hbd]
    intro hi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    have h1 := hball (show ι s - (ε / 2 : ℝ) ∈ Metric.ball (ι s) ε by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith)
    rw [hr] at h1
    obtain ⟨-, -, h3, -⟩ := h1
    simp at h3
    linarith
  have hψb : ι (ψ s) ∉ interior (range ι) := (hbd (ψ s)).1 (by
    rw [← ψ.preimage_boundary (n := ∞) (by simp)] at hsb
    exact hsb)
  rw [hr] at hψb
  have hm : ι (ψ s) ∈ range ι := mem_range_self _
  rw [hr] at hm
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hm
  simp only at hs'
  rcases lt_or_eq_of_le m4 with m4 | m4
  · rcases lt_or_eq_of_le m5 with m5 | m5
    · refine hψb (mem_interior.2 ⟨{z : ℂ | ((0 < z.im ∧ z.im < 2) ∧
        (1 < z.re + z.im ∧ z.re + z.im < 4)) ∧ (z.im - z.re < 1 ∧ z.re - z.im < 2)},
        fun z hz => ⟨hz.1.1.1.le, hz.1.1.2.le, hz.1.2.1.le, hz.1.2.2.le, hz.2.1.le, hz.2.2.le⟩,
        ?_, ⟨⟨⟨by linarith, by linarith⟩, by linarith, m4⟩, m5, by linarith⟩⟩)
      exact (((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.add Complex.continuous_im)).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))).inter
        ((isOpen_lt (Complex.continuous_im.sub Complex.continuous_re) continuous_const).inter
          (isOpen_lt (Complex.continuous_re.sub Complex.continuous_im) continuous_const))
    · -- the middle of the left side is the middle of the second interval of the swapped one
      have e : ψ s = ψ (W.inEnd (Sum.inr q)) := by
        refine (he.isSmoothDomain.injective ?_).trans (hin (Sum.inr q)).symm
        show _ = ι (W.inEnd (Sum.inl q))
        rw [hl, hq]
        apply Complex.ext <;> simp <;> linarith
      have := ψ.injective e
      subst this
      rw [hr', hq] at hs4
      simp at hs4
      linarith
  · have e : ψ s = ψ (W.inEnd (Sum.inl q)) := by
      refine (he.isSmoothDomain.injective ?_).trans (hin (Sum.inl q)).symm
      show _ = ι (W.inEnd (Sum.inr q))
      rw [hr', hq]
      apply Complex.ext <;> simp <;> linarith
    have := ψ.injective e
    subst this
    rw [hl, hq] at hs4
    simp at hs4
    linarith

theorem merge_not_equiv_swap : ¬ merge.Equiv (merge.relabelIn
    (CompactOrientedCurve.sumComm CompactOrientedCurve.interval CompactOrientedCurve.interval)
    (CompactOrientedCurve.preserves_sumComm CompactOrientedCurve.interval
      CompactOrientedCurve.interval)) := by
  obtain ⟨ι, h⟩ := merge_model
  exact not_equiv_swap h

/-- Keeping the orientation is impossible where the ends are exchanged. -/
theorem not_preserves_outCollar (W : OpenClosedBordism X Y) (y : Y.carrier) :
    ¬ (BordismB.halfLine.prod Y.orientation).Preserves W.orientation W.outCollar := by
  have : IsManifold quarterPlane 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
  intro h
  exact (h (halfLineMk 0, y)).not_neg (W.reverses_outCollar _)

/-- With the orientation of `W` itself, the exchanged ends obey the boundary rule of the time
reversal: the new incoming collar reverses orientation and the new outgoing one preserves it. -/
theorem timeReversal_reverse (W : OpenClosedBordism X Y) :
    (BordismB.halfLine.prod Y.orientation).Reverses W.orientation W.reverse.inCollar ∧
      (BordismB.halfLine.prod X.orientation).Preserves W.orientation W.reverse.outCollar := by
  refine ⟨W.reverse.preserves_inCollar, ?_⟩
  have h := W.reverse.reverses_outCollar
  rw [Manifold.Orientation.Reverses] at h
  exact (Manifold.Orientation.neg_neg W.orientation) ▸ h

/-- The reversed cobordism is the only one with a diffeomorphism that reverses orientation and
exchanges the ends. -/
theorem equiv_reverse_of_reverses {W : OpenClosedBordism X Y} {V : OpenClosedBordism Y X}
    (ψ : W.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ V.carrier)
    (ho : W.orientation.Reverses V.orientation ψ) (hi : ∀ y, ψ (W.outEnd y) = V.inEnd y)
    (hj : ∀ x, ψ (W.inEnd x) = V.outEnd x) : W.reverse.Equiv V :=
  ⟨ψ, Manifold.Orientation.neg_preserves_iff.2 ho, hi, hj⟩

/-- Time reversal respects equivalence, so it passes to classes of cobordisms. -/
theorem reverse_congr {W V : OpenClosedBordism X Y} (h : W.Equiv V) :
    W.reverse.Equiv V.reverse := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hj, hi⟩

/-- The cap read backwards is the disc, and the reversed cozipper is the zipper. -/
theorem cap_cozipper_reverse :
    cap.reverse.Equiv disc ∧ cozipper.reverse.Equiv zipper :=
  ⟨reverse_reverse disc, reverse_reverse zipper⟩

theorem seamBicollar_swap {F A B C : Type*} (c₁ : EuclideanHalfSpace 1 × F → A)
    (c₂ : EuclideanHalfSpace 1 × F → B) (j₁ : A → C) (j₂ : B → C)
    (h : ∀ y, j₁ (c₁ (halfLineMk 0, y)) = j₂ (c₂ (halfLineMk 0, y))) (p : ℝ × F) :
    BordismB.seamBicollar c₂ c₁ j₂ j₁ p = BordismB.seamBicollar c₁ c₂ j₁ j₂ (-p.1, p.2) := by
  obtain ⟨t, y⟩ := p
  unfold BordismB.seamBicollar
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [if_pos ht.le, if_neg (by simp only; linarith)]
  · simp [h y]
  · rw [if_neg (not_le.2 ht), if_pos (by simp only; linarith), neg_neg]

/-- A gluing read backwards is the gluing, in the other order, of the pieces read backwards. -/
theorem isGluing_reverse {Z : CompactOrientedCurve} {W₁ : OpenClosedBordism X Y} {W₂ : OpenClosedBordism Y Z}
    {V : OpenClosedBordism X Z} {j₁ : W₁.carrier → V.carrier} {j₂ : W₂.carrier → V.carrier}
    (h : IsGluing W₁ W₂ V j₁ j₂) : IsGluing W₂.reverse W₁.reverse V.reverse j₂ j₁ := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂,
    ⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩, hl1, hl2, hbi, hf1, hf2⟩, he1, he2⟩ := h
  refine ⟨⟨c₂, c₁, hc₂, hc₁, ⟨hc2, hc1⟩, ⟨hi2, hi1⟩,
    ⟨(union_comm _ _).trans hcov, fun b a => ?_⟩,
    fun b hb => ⟨(hl2 b hb).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl2 b hb).2⟩,
    fun a ha => ⟨(hl1 a ha).1, Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl1 a ha).2⟩,
    fun y => ?_, hf2, hf1⟩, he2, he1⟩
  · exact (eq_comm.trans (hmeet a b)).trans (exists_congr fun _ => and_comm)
  · have e : BordismB.seamBicollar c₂ c₁ j₂ j₁ =
        BordismB.seamBicollar c₁ c₂ j₁ j₂ ∘
          (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
            (Diffeomorph.refl (𝓡∂ 1) Y.carrier ∞) :=
      funext fun p => seamBicollar_swap _ _ _ _ (fun y => (hmeet _ _).2 ⟨y, rfl, rfl⟩) p
    show IsLocalDiffeomorphAt _ quarterPlane ∞ (BordismB.seamBicollar c₂ c₁ j₂ j₁) (0, y)
    rw [e]
    refine IsLocalDiffeomorphAt.comp quarterPlane V.carrier
      ((Diffeomorph.isLocalDiffeomorph _) (0, y)) ?_
    simpa using hbi y

/-- The co-generators are the reverses of any cobordisms with the standard models. -/
theorem cogenerators_equiv_reverse
    {D : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.circle} {d : D.carrier → ℂ}
    (hD : IsStandardDisc D d)
    {H : OpenClosedBordism CompactOrientedCurve.empty CompactOrientedCurve.interval}
    {h : H.carrier → ℂ} (hH : IsStandardHalfDisc H h)
    {Z : OpenClosedBordism CompactOrientedCurve.circle CompactOrientedCurve.interval}
    {z : Z.carrier → ℂ} (hZ : IsStandardZipper Z z)
    {P : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle)
      CompactOrientedCurve.circle} {p : P.carrier → ℂ} (hP : IsStandardPants P p)
    {M : OpenClosedBordism (CompactOrientedCurve.interval.sum CompactOrientedCurve.interval)
      CompactOrientedCurve.interval} {m : M.carrier → ℂ} (hM : IsStandardMerge M m) :
    (cap.Equiv D.reverse ∧ halfDiscCap.Equiv H.reverse ∧ cozipper.Equiv Z.reverse) ∧
      copants.Equiv P.reverse ∧ split.Equiv M.reverse :=
  ⟨⟨(equiv_disc hD).reverse.symm, (equiv_halfDisc hH).reverse.symm,
    (equiv_zipper hZ).reverse.symm⟩, (equiv_pants hP).reverse.symm, (equiv_merge hM).reverse.symm⟩

section Relations

open CategoryTheory MonoidalCategory

/-- The zipper preserves the unit, as in (3.41). -/
theorem glue_disc_zipper : (glue disc zipper).Equiv halfDisc := by
  have h := congrArg OpenClosedWord.forget.map OpenClosedWord.planarGenerators.one_ι
  rw [Functor.map_comp] at h
  change OpenClosedWord.forget.map OpenClosedWord.discHom ≫ OpenClosedWord.forget.map
    OpenClosedWord.zipperHom = OpenClosedWord.forget.map OpenClosedWord.halfDiscHom at h
  erw [OpenClosedWord.fullyFaithfulForget.map_preimage, OpenClosedWord.fullyFaithfulForget.map_preimage,
    OpenClosedWord.fullyFaithfulForget.map_preimage] at h
  exact Hom.mk_eq_mk_iff.1 ((Hom.mk_comp_mk (isGluing_glue disc zipper)).symm.trans
    (key OpenClosedWord.circleIso OpenClosedWord.intervalIso _ _ _ h))
where
  key {A B B' C C' : CompactOrientedCurve} (i : B' ≅ B) (j : C' ≅ C) (a : A ⟶ B) (b : B ⟶ C)
      (c : A ⟶ C) (h : (a ≫ i.inv) ≫ i.hom ≫ b ≫ j.inv = c ≫ j.inv) : a ≫ b = c := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
    rwa [← Category.assoc, cancel_mono] at h

/-- The zipper preserves the multiplication, as in (3.41). -/
theorem glue_pants_zipper : (glue pants zipper).Equiv (glue (zipper.sum zipper) merge) := by
  have h := congrArg OpenClosedWord.forget.map OpenClosedWord.planarGenerators.mul_ι
  simp only [Functor.map_comp] at h
  change OpenClosedWord.forget.map OpenClosedWord.pantsHom ≫ OpenClosedWord.forget.map
    OpenClosedWord.zipperHom = OpenClosedWord.forget.map (OpenClosedWord.zipperHom ⊗ₘ
      OpenClosedWord.zipperHom) ≫ OpenClosedWord.forget.map OpenClosedWord.mergeHom at h
  have ht : OpenClosedWord.forget.map (OpenClosedWord.zipperHom ⊗ₘ OpenClosedWord.zipperHom) =
      (OpenClosedWord.tensorIso OpenClosedWord.circle OpenClosedWord.circle).inv ≫
        (OpenClosedWord.forget.map OpenClosedWord.zipperHom ⊗ₘ
          OpenClosedWord.forget.map OpenClosedWord.zipperHom) ≫
        (OpenClosedWord.tensorIso OpenClosedWord.interval OpenClosedWord.interval).hom :=
    OpenClosedWord.fullyFaithfulForget.map_preimage _
  rw [ht] at h
  erw [OpenClosedWord.fullyFaithfulForget.map_preimage, OpenClosedWord.fullyFaithfulForget.map_preimage,
    OpenClosedWord.fullyFaithfulForget.map_preimage] at h
  refine Hom.mk_eq_mk_iff.1 (((Hom.mk_comp_mk (isGluing_glue pants zipper)).symm.trans
    (key OpenClosedWord.circleIso OpenClosedWord.intervalIso _ _ _ _ _ h)).trans
    (Hom.mk_comp_mk (isGluing_glue (zipper.sum zipper) merge)))
where
  key {P A A' B B' Q : CompactOrientedCurve} (i : A' ≅ A) (j : B' ≅ B) (s : A' ⊗ A' ≅ P)
      (t : B' ⊗ B' ≅ Q) (p : A ⊗ A ⟶ A) (z : A ⟶ B) (m : B ⊗ B ⟶ B)
      (h : (s.inv ≫ (i.hom ⊗ₘ i.hom) ≫ p ≫ i.inv) ≫ i.hom ≫ z ≫ j.inv =
        (s.inv ≫ ((i.hom ≫ z ≫ j.inv) ⊗ₘ (i.hom ≫ z ≫ j.inv)) ≫ t.hom) ≫
          t.inv ≫ (j.hom ⊗ₘ j.hom) ≫ m ≫ j.inv) : p ≫ z = (z ⊗ₘ z) ≫ m := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id, cancel_epi] at h
    rw [← tensorHom_comp_tensorHom i.hom i.hom z z, Category.assoc, cancel_epi] at h
    simpa [← Category.assoc, cancel_mono] using h

/-- The cozipper preserves the counit. -/
theorem glue_cozipper_cap : (glue cozipper cap).Equiv halfDiscCap := by
  have h := glue_disc_zipper.reverse
  exact ((isGluing_glue cozipper cap).equiv_of_equiv
    (isGluing_reverse (isGluing_glue disc zipper)) (Equiv.refl _) (Equiv.refl _)).trans h

/-- The closed window, a zipper followed by a cozipper, has one window: a free boundary component
which meets neither end. -/
theorem window_freeBoundary :
    (glue zipper cozipper).freeBoundary.Nonempty ∧ IsPreconnected (glue zipper cozipper).freeBoundary ∧
      (∀ x, (glue zipper cozipper).inEnd x ∉ (glue zipper cozipper).freeBoundary) ∧
      ∀ x, (glue zipper cozipper).outEnd x ∉ (glue zipper cozipper).freeBoundary := by
  have hg := isGluing_glue zipper cozipper
  let e : CompactOrientedCurve.interval.carrier := (⟨0, by simp⟩ : Icc (0 : ℝ) 1)
  have he : e ∈ (𝓡∂ 1).boundary CompactOrientedCurve.interval.carrier :=
    mem_boundary_interval (Or.inl rfl)
  have hf : (glue zipper cozipper).freeBoundary =
      glueInl zipper cozipper '' zipper.freeBoundary ∪
        glueInr zipper cozipper '' cozipper.freeBoundary := by
    refine Set.ext fun v => ⟨fun hv => ?_, ?_⟩
    · rcases GluedSpace.exists_inl_or_inr v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Or.inl ⟨a, (hg.mem_freeBoundary_left_iff a).1 hv, rfl⟩
      · exact Or.inr ⟨b, (hg.mem_freeBoundary_right_iff b).1 hv, rfl⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact (hg.mem_freeBoundary_left_iff a).2 ha
      · exact (hg.mem_freeBoundary_right_iff b).2 hb
  have h1 : glueInl zipper cozipper (zipper.outEnd e) ∈ glueInl zipper cozipper '' zipper.freeBoundary :=
    ⟨_, (hg.mem_freeBoundary_left_iff _).1 ((hg.mem_freeBoundary_seam_iff e).2 he), rfl⟩
  have h2 : glueInl zipper cozipper (zipper.outEnd e) ∈
      glueInr zipper cozipper '' cozipper.freeBoundary :=
    ⟨_, (hg.mem_freeBoundary_right_iff _).1
      (hg.apply_outEnd e ▸ (hg.mem_freeBoundary_seam_iff e).2 he), (hg.apply_outEnd e).symm⟩
  refine ⟨⟨_, hf.symm.subset (Or.inl h1)⟩, hf ▸ IsPreconnected.union _ h1 h2
      (isPreconnected_freeBoundary_zipper.image _ hg.continuous_pair.1.continuousOn)
      (isPreconnected_freeBoundary_cozipper.image _ hg.continuous_pair.2.continuousOn),
    fun x h => h.2 (Or.inl ⟨x, mem_interior_circle x, rfl⟩),
    fun x h => h.2 (Or.inr ⟨x, mem_interior_circle x, rfl⟩)⟩

/-- The closed window is connected, with the Euler characteristic of a cylinder with one hole. -/
theorem window_connected_euler :
    PreconnectedSpace (glue zipper cozipper).carrier ∧
      AlgebraicTopology.eulerCharacteristic (glue zipper cozipper).carrier = -1 := by
  have := connected_zipper
  have := connected_cozipper
  have := exists_interval_point
  refine ⟨?_, ?_⟩
  · have hg := isGluing_glue zipper cozipper
    obtain ⟨y⟩ := exists_interval_point
    refine ⟨hg.range_union ▸ IsPreconnected.union _ ⟨_, rfl⟩ ⟨cozipper.inEnd y, (hg.apply_outEnd y).symm⟩
      (isPreconnected_range hg.continuous_pair.1) (isPreconnected_range hg.continuous_pair.2)⟩
  · rw [eulerCharacteristic_glue_interval, connected_euler_zipper.2]
    show 0 + AlgebraicTopology.eulerCharacteristic zipper.carrier - 1 = -1
    rw [connected_euler_zipper.2]; rfl

/-- The closed window is no cylinder. -/
theorem window_not_equiv_cylinder :
    ¬ (glue zipper cozipper).Equiv (cylinder CompactOrientedCurve.circle) := by
  intro h
  exact (Equiv.freeBoundary_nonempty h window_freeBoundary.1).ne_empty
    CylinderSanity.freeBoundary_annulus

/-- A cozipper followed by a zipper is connected, with the Euler characteristic of an annulus. -/
theorem cozipper_zipper_connected_euler :
    PreconnectedSpace (glue cozipper zipper).carrier ∧
      AlgebraicTopology.eulerCharacteristic (glue cozipper zipper).carrier = 0 := by
  have := connected_zipper
  have := connected_cozipper
  have hg := isGluing_glue cozipper zipper
  obtain ⟨y⟩ := exists_circle_point
  refine ⟨⟨hg.range_union ▸ IsPreconnected.union _ ⟨_, rfl⟩ ⟨zipper.inEnd y, (hg.apply_outEnd y).symm⟩
      (isPreconnected_range hg.continuous_pair.1) (isPreconnected_range hg.continuous_pair.2)⟩, ?_⟩
  rw [eulerCharacteristic_glue_circle, connected_euler_zipper.2]
  show AlgebraicTopology.eulerCharacteristic zipper.carrier + 0 = 0
  rw [connected_euler_zipper.2]
  rfl

end Relations

end OpenClosedBordism.GeneratorsSanity

end
