/-
The boundary of the parts of a surface that are squares or cylinders.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenClosed.Clifford.Circles
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Squares and cylinders in a surface

An open part of a surface which is the continuous injective image of a compact subset of the plane
has its boundary points where the subset has no interior points.

## Main results

* `ComplementaryLemmas.Clifford.mem_interior_iff`: the interior points.
* `ComplementaryLemmas.Clifford.isPreconnected_square`: the boundary of a square is connected.
* `ComplementaryLemmas.Clifford.exists_cylinder`: the boundary of a cylinder consists of two connected
  parts.
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.Clifford

/-- A map on a subspace, as a map on the whole space. -/
theorem exists_extension {D Y Z : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    [TopologicalSpace Z] {ι : D → Y} (hι : IsEmbedding ι) {f : D → Z} (hf : Continuous f) (z : D) :
    ∃ g : Y → Z, ContinuousOn g (range ι) ∧ ∀ d, g (ι d) = f d := by
  classical
  have h : ∀ w : range ι, (if h : w.1 ∈ range ι then f (hι.toHomeomorph.symm ⟨w, h⟩) else f z) =
      f (hι.toHomeomorph.symm w) := fun w => dif_pos w.2
  refine ⟨fun w => if h : w ∈ range ι then f (hι.toHomeomorph.symm ⟨w, h⟩) else f z, ?_,
    fun d => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hf.comp hι.toHomeomorph.symm.continuous).congr fun w => (h w).symm
  · exact (h ⟨ι d, mem_range_self d⟩).trans (congrArg f (hι.toHomeomorph.symm_apply_apply d))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {D : Type*} [TopologicalSpace D] [CompactSpace D]

/-- The interior points of an open part of a surface which comes from a compact subset of the plane.
-/
theorem mem_interior_iff {ι : D → ℂ} (hι : Continuous ι) (hιi : Function.Injective ι) {f : D → M}
    (hf : Continuous f) (hfi : Function.Injective f) (ho : IsOpen (range f)) (z : D) :
    f z ∈ (𝓡∂ 2).interior M ↔ ι z ∈ interior (range ι) := by
  constructor
  · intro hz
    obtain ⟨g, hg, hgf⟩ := exists_extension (hf.isClosedEmbedding hfi).isEmbedding hι z
    set e := extChartAt (𝓡∂ 2) (f z)
    have h1 : e.target ∈ 𝓝 (e (f z)) := by
      have h2 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) (f z)
      rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hz)] at h2
    set V := interior e.target ∩ e.symm ⁻¹' range f
    have hc : ContinuousOn e.symm (interior e.target) :=
      (continuousOn_extChartAt_symm _).mono interior_subset
    have h2 := Brouwer.isOpen_image_of_injOn_of_finrank_eq (f := g ∘ e.symm)
      (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)
      (hc.isOpen_inter_preimage isOpen_interior ho)
      (hg.comp (hc.mono inter_subset_left) fun v hv => hv.2) fun u hu v hv h => by
        obtain ⟨d, hd⟩ := hu.2
        obtain ⟨d', hd'⟩ := hv.2
        rw [Function.comp_apply, Function.comp_apply, ← hd, ← hd', hgf, hgf] at h
        exact e.symm.injOn (interior_subset hu.1) (interior_subset hv.1)
          (hd.symm.trans ((congrArg f (hιi h)).trans hd'))
    refine mem_interior.2 ⟨_, ?_, h2, e (f z), ⟨mem_interior_iff_mem_nhds.2 h1, z, ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨d, hd⟩ := hv.2
      exact ⟨d, by rw [Function.comp_apply, ← hd, hgf]⟩
    · exact (extChartAt_to_inv _).symm
    · rw [Function.comp_apply, extChartAt_to_inv, hgf]
  · intro hz
    obtain ⟨g, hg, hgf⟩ := exists_extension (hι.isClosedEmbedding hιi).isEmbedding hf z
    have h1 := (HalfDiscSide.isOpen_image_and_subset_interior (X := M) Complex.finrank_real_complex
      isOpen_interior (hg.mono interior_subset) fun u hu v hv h => by
        obtain ⟨d, rfl⟩ := interior_subset hu
        obtain ⟨d', rfl⟩ := interior_subset hv
        rw [hgf, hgf] at h
        rw [hfi h]).2 (mem_image_of_mem g hz)
    rwa [hgf] at h1

/-- The boundary of a square is connected. -/
theorem isPreconnected_edges :
    IsPreconnected {p : unitInterval × unitInterval | (p.1 = 0 ∨ p.2 = 0) ∨ p.1 = 1 ∨ p.2 = 1} := by
  have h1 : ∀ c : unitInterval, IsPreconnected {p : unitInterval × unitInterval | p.1 = c} :=
    fun c => by
      have h := (isPreconnected_range (f := fun t : unitInterval => (c, t)) (by fun_prop))
      convert h using 1
      ext ⟨s, t⟩
      simp [eq_comm]
  have h2 : ∀ c : unitInterval, IsPreconnected {p : unitInterval × unitInterval | p.2 = c} :=
    fun c => by
      have h := (isPreconnected_range (f := fun t : unitInterval => (t, c)) (by fun_prop))
      convert h using 1
      ext ⟨s, t⟩
      simp [eq_comm]
  have h3 : ∀ c : unitInterval,
      IsPreconnected {p : unitInterval × unitInterval | p.1 = c ∨ p.2 = c} := fun c =>
    IsPreconnected.union' ⟨(c, c), rfl, rfl⟩ (h1 c) (h2 c)
  exact IsPreconnected.union' ⟨(1, 0), Or.inr rfl, Or.inl rfl⟩ (h3 0) (h3 1)

/-- The boundary of a surface in an open part that is a square. -/
theorem isPreconnected_square {U : Set M} (hU : IsOpen U) (φ : U ≃ₜ unitInterval × unitInterval) :
    IsPreconnected ((𝓡∂ 2).boundary M ∩ U) := by
  let f : unitInterval × unitInterval → M := fun p => φ.symm p
  have hf : Continuous f := continuous_subtype_val.comp φ.symm.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp φ.symm.injective
  have hr : range f = U := by
    rw [show f = Subtype.val ∘ φ.symm from rfl, range_comp, φ.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]
  let ι : unitInterval × unitInterval → ℂ := fun p => ⟨p.1, p.2⟩
  have hι : Continuous ι := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun p : unitInterval × unitInterval => ((p.1 : ℝ), (p.2 : ℝ))) (by fun_prop)
  have hιi : Function.Injective ι := fun p q h =>
    Prod.ext (Subtype.ext (congrArg Complex.re h)) (Subtype.ext (congrArg Complex.im h))
  have hιr : range ι = Icc 0 1 ×ℂ Icc 0 1 := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1.2, p.2.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(⟨w.re, h1⟩, ⟨w.im, h2⟩), rfl⟩
  have hb : (𝓡∂ 2).boundary M ∩ U =
      f '' {p | (p.1 = 0 ∨ p.2 = 0) ∨ p.1 = 1 ∨ p.2 = 1} := by
    have h1 : ∀ p, f p ∈ (𝓡∂ 2).boundary M ↔ (p.1 = 0 ∨ p.2 = 0) ∨ p.1 = 1 ∨ p.2 = 1 := fun p => by
      rw [← ModelWithCorners.compl_interior, mem_compl_iff,
        mem_interior_iff hι hιi hf hfi (hr ▸ hU), hιr, Complex.interior_reProdIm, interior_Icc]
      have h2 : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 ↔ t ≠ 0 ∧ t ≠ 1 := fun t =>
        and_congr unitInterval.pos_iff_ne_zero unitInterval.lt_one_iff_ne_one
      have h3 : ι p ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1 ↔ (p.1 ≠ 0 ∧ p.1 ≠ 1) ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 :=
        and_congr (h2 p.1) (h2 p.2)
      rw [h3]
      tauto
    ext z
    constructor
    · rintro ⟨hz, hzU⟩
      obtain ⟨p, rfl⟩ := hr.superset hzU
      exact ⟨p, (h1 p).1 hz, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(h1 p).2 hp, hr.subset (mem_range_self p)⟩
  rw [hb]
  exact isPreconnected_edges.image f hf.continuousOn

/-- The boundary of a surface in an open part that is a cylinder consists of two connected parts. -/
theorem exists_cylinder {U : Set M} (hU : IsOpen U) (φ : U ≃ₜ Circle × unitInterval) :
    ∃ A : Bool → Set M, (∀ c, IsPreconnected (A c)) ∧ (𝓡∂ 2).boundary M ∩ U = ⋃ c, A c := by
  let f : Circle × unitInterval → M := fun p => φ.symm p
  have hf : Continuous f := continuous_subtype_val.comp φ.symm.continuous
  have hfi : Function.Injective f := Subtype.val_injective.comp φ.symm.injective
  have hr : range f = U := by
    rw [show f = Subtype.val ∘ φ.symm from rfl, range_comp, φ.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]
  let ι : Circle × unitInterval → ℂ := fun p => ((1 + (p.2 : ℝ) : ℝ) : ℂ) * p.1
  have hι : Continuous ι := by
    refine (Complex.continuous_ofReal.comp (by fun_prop)).mul ?_
    exact continuous_subtype_val.comp continuous_fst
  have hn : ∀ p, ‖ι p‖ = 1 + (p.2 : ℝ) := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    linarith [p.2.2.1]
  have hιi : Function.Injective ι := fun p q h => by
    have h1 : p.2 = q.2 := Subtype.ext (by
      have := congrArg norm h
      rw [hn, hn] at this
      linarith)
    have h2 : ((1 + (q.2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [q.2.2.1] : (0 : ℝ) < 1 + (q.2 : ℝ)).ne'
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ h2 ?_)) h1
    simpa only [ι, h1] using h
  have hint : ∀ p, ι p ∈ interior (range ι) ↔ p.2 ≠ 0 ∧ p.2 ≠ 1 := fun p => by
    have h2 : (p.2 ≠ 0 ∧ p.2 ≠ 1) ↔ 1 < ‖ι p‖ ∧ ‖ι p‖ < 2 := by
      rw [hn, ← unitInterval.pos_iff_ne_zero, ← unitInterval.lt_one_iff_ne_one,
        ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]
      constructor
      · rintro ⟨h3, h4⟩
        constructor
        · linarith [show (0 : ℝ) < p.2 from h3]
        · linarith [show (p.2 : ℝ) < 1 from h4]
      · rintro ⟨h3, h4⟩
        constructor
        · exact show (0 : ℝ) < p.2 by linarith
        · exact show (p.2 : ℝ) < 1 by linarith
    rw [h2]
    constructor
    · intro h
      constructor
      · have h3 : range ι ⊆ (Metric.ball 0 1)ᶜ := by
          rintro _ ⟨q, rfl⟩ h
          rw [mem_ball_zero_iff, hn] at h
          linarith [q.2.2.1]
        have h4 := interior_mono h3 h
        rw [interior_compl, closure_ball _ one_ne_zero, mem_compl_iff, mem_closedBall_zero_iff,
          not_le] at h4
        exact h4
      · have h3 : range ι ⊆ Metric.closedBall 0 2 := by
          rintro _ ⟨q, rfl⟩
          rw [mem_closedBall_zero_iff, hn]
          linarith [q.2.2.2]
        have h4 := interior_mono h3 h
        rwa [interior_closedBall _ two_ne_zero, mem_ball_zero_iff] at h4
    · rintro ⟨h3, h4⟩
      refine mem_interior.2 ⟨{w | 1 < ‖w‖ ∧ ‖w‖ < 2}, fun w hw => ?_, ?_, h3, h4⟩
      · refine ⟨(Circle.exp w.arg, ⟨‖w‖ - 1, by linarith [hw.1], by linarith [hw.2]⟩), ?_⟩
        change ((1 + (‖w‖ - 1) : ℝ) : ℂ) * Circle.exp w.arg = w
        rw [add_sub_cancel, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      · exact (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
  have h1 : ∀ p, f p ∈ (𝓡∂ 2).boundary M ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff,
      mem_interior_iff hι hιi hf hfi (hr ▸ hU), hint]
    tauto
  refine ⟨fun c => f '' range fun z : Circle => (z, if c then (1 : unitInterval) else 0),
    fun c => ?_, ?_⟩
  · have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    exact (isPreconnected_range (by fun_prop)).image f hf.continuousOn
  · ext z
    constructor
    · rintro ⟨hz, hzU⟩
      obtain ⟨⟨w, t⟩, rfl⟩ := hr.superset hzU
      rcases (h1 _).1 hz with h | h
      · exact mem_iUnion.2 ⟨false, (w, t), ⟨w, Prod.ext rfl h.symm⟩, rfl⟩
      · exact mem_iUnion.2 ⟨true, (w, t), ⟨w, Prod.ext rfl h.symm⟩, rfl⟩
    · intro hz
      obtain ⟨c, _, ⟨w, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      refine ⟨(h1 _).2 ?_, hr.subset (mem_range_self _)⟩
      cases c
      · exact Or.inl rfl
      · exact Or.inr rfl

end ComplementaryLemmas.Clifford
