/-
A marked surface is locally the closed half-plane.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.MarkedSurface.CayleyDisk
import Canon.MarkedSurface.Lamination
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Marked surfaces are surfaces with boundary

A marked surface (Thurston, *A positive basis for surface skein algebras*, Definition 2.1) is a
surface, possibly with boundary, with finitely many marked points.  In `IsMarkedSurface` the
surface is a manifold for any model with corners in dimension two, so that quadrants, triangles
and other convex models are allowed.  Topologically nothing is gained: every point has a
neighbourhood that is an open part of the closed half-plane.

* `Checks.MarkedSurface.isMarkedSurface_iff`: a nonempty manifold with a set of marked points is a
  marked surface exactly when it is a topological surface with boundary and the set is finite.
-/

open Set Metric Module Topology MarkedSurface
open scoped Manifold ContDiff

namespace Checks.MarkedSurface

/-! ### Convex models -/

/-- The closed unit disc without the point `1` is the closed half-plane. -/
theorem exists_openPartialHomeomorph_disc_halfPlane :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : ℂ) 1) halfPlane,
      e.source = {z : closedBall (0 : ℂ) 1 | (z : ℂ) ≠ 1} := by
  have h1 : ∀ z : closedBall (0 : ℂ) 1, 0 ≤ (Complex.I * ((1 + z) / (1 - z))).im := fun z => by
    rw [Complex.I_mul_im]
    by_cases hz : (z : ℂ) = 1
    · simp [hz]
    · exact (norm_le_one_iff_re_nonneg hz).1 (mem_closedBall_zero_iff.1 z.2)
  have h2 : ∀ w : halfPlane, 0 ≤ (-Complex.I * w).re := fun w => by
    have hw : 0 ≤ (w : ℂ).im := w.2
    simpa using hw
  have h3 : ∀ w : halfPlane, (-Complex.I * w - 1) / (-Complex.I * w + 1) ∈ closedBall (0 : ℂ) 1 :=
    fun w => by
      obtain ⟨hne, heq⟩ := one_add_div_one_sub_inverse (add_one_ne_zero_of_re_nonneg (h2 w))
      rw [mem_closedBall_zero_iff, norm_le_one_iff_re_nonneg hne, heq]
      exact h2 w
  refine ⟨{
    toFun := fun z => ⟨_, h1 z⟩
    invFun := fun w => ⟨_, h3 w⟩
    source := {z | (z : ℂ) ≠ 1}
    target := univ
    map_source' := fun _ _ => mem_univ _
    map_target' := fun w _ =>
      (one_add_div_one_sub_inverse (add_one_ne_zero_of_re_nonneg (h2 w))).1
    left_inv' := fun z hz => Subtype.ext ?_
    right_inv' := fun w _ => Subtype.ext ?_
    open_source := isOpen_ne_fun continuous_subtype_val continuous_const
    open_target := isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl⟩
  · have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    change (-Complex.I * (Complex.I * ((1 + z) / (1 - z))) - 1) /
      (-Complex.I * (Complex.I * ((1 + z) / (1 - z))) + 1) = z
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    field_simp
    ring
  · change Complex.I * ((1 + (-Complex.I * w - 1) / (-Complex.I * w + 1)) /
      (1 - (-Complex.I * w - 1) / (-Complex.I * w + 1))) = w
    rw [(one_add_div_one_sub_inverse (add_one_ne_zero_of_re_nonneg (h2 w))).2, ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => sub_ne_zero.2 (Ne.symm hz))
  · refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun w _ => add_one_ne_zero_of_re_nonneg (h2 w)

/-- A closed convex subset with interior points of a real normed space of dimension two is locally
the closed half-plane. -/
theorem exists_halfPlaneChart_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : finrank ℝ E = 2) {K : Set E} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hKi : (interior K).Nonempty) (x : K) :
    ∃ e : OpenPartialHomeomorph K halfPlane, x ∈ e.source := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hE]; exact two_pos)
  have : ProperSpace E := FiniteDimensional.proper_real E
  let L : E ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Complex.finrank_real_complex])
  -- the part of `K` near `x` is a disc
  let A : Set E := K ∩ closedBall (x : E) 1
  have hAc : IsCompact A := (isCompact_closedBall _ _).inter_left hKc
  have hAi : (interior A).Nonempty := by
    have hx : (x : E) ∈ closure (interior K) := by
      rw [hK.closure_interior_eq_closure_of_nonempty_interior hKi]
      exact subset_closure x.2
    obtain ⟨y, hy, hyK⟩ := mem_closure_iff.1 hx (ball x 1) isOpen_ball (mem_ball_self one_pos)
    refine ⟨y, ?_⟩
    rw [interior_inter]
    exact ⟨hyK, ball_subset_interior_closedBall hy⟩
  obtain ⟨h, hA, hx⟩ : ∃ h : E ≃ₜ ℂ, h '' A = closedBall 0 1 ∧ h x ≠ 1 := by
    have hLi : (interior (L '' A)).Nonempty := L.toHomeomorph.image_interior A ▸ hAi.image _
    obtain ⟨h, -, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (s := L '' A) ((hK.inter (convex_closedBall _ _)).linear_image L.toLinearMap) hLi
      (hAc.image L.continuous).isBounded
    rw [(hAc.image L.continuous).isClosed.closure_eq, image_image] at hcl
    by_cases hx : h (L x) = 1
    · refine ⟨(L.toHomeomorph.trans h).trans (Homeomorph.neg ℂ), ?_, ?_⟩
      · change (fun y => -h (L y)) '' A = closedBall 0 1
        rw [← image_image Neg.neg, hcl, image_neg_eq_neg]
        ext z
        simp
      · change -h (L x) ≠ 1
        rw [hx]
        norm_num
    · exact ⟨L.toHomeomorph.trans h, hcl, hx⟩
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_disc_halfPlane
  let U : Set E := K ∩ ball (x : E) 1
  have hxU : (x : E) ∈ U := ⟨x.2, mem_ball_self one_pos⟩
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUK : IsOpenEmbedding (inclusion (inter_subset_left : U ⊆ K)) := by
    refine .inclusion _ ?_
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact isOpen_ball.preimage continuous_subtype_val
  have hUA : IsOpenEmbedding (inclusion (inter_subset_inter_right K ball_subset_closedBall :
      U ⊆ A)) := by
    refine .inclusion _ ?_
    have hA' : (Subtype.val ⁻¹' U : Set A) = Subtype.val ⁻¹' ball (x : E) 1 := by
      ext y
      exact ⟨fun hy => hy.2, fun hy => ⟨y.2.1, hy⟩⟩
    rw [hA']
    exact isOpen_ball.preimage continuous_subtype_val
  let g : A ≃ₜ closedBall (0 : ℂ) 1 := (h.image A).trans (Homeomorph.setCongr hA)
  refine ⟨((hUK.toOpenPartialHomeomorph _).symm.trans
    (hUA.toOpenPartialHomeomorph _)).trans (g.toOpenPartialHomeomorph.trans e), ?_⟩
  have hx' : (hUK.toOpenPartialHomeomorph _).symm x = ⟨x, hxU⟩ :=
    hUK.toOpenPartialHomeomorph_left_inv (x := (⟨x, hxU⟩ : U))
  have hxK : x ∈ (hUK.toOpenPartialHomeomorph _).target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨x, hxU⟩, rfl⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hx',
    IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
    mem_univ, true_and, and_true, he]
  exact ⟨hxK, hx⟩

/-! ### Marked surfaces -/

/-- The closed half-plane as a model with corners. -/
noncomputable def halfPlaneModel : ModelWithCorners ℝ ℂ halfPlane :=
  .ofConvexRange
    { toFun := Subtype.val
      invFun := fun z => ⟨⟨z.re, max z.im 0⟩, le_max_right z.im 0⟩
      source := univ
      target := halfPlane
      map_source' := fun z _ => z.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => Subtype.ext (Complex.ext rfl (max_eq_left z.2))
      right_inv' := fun z hz => Complex.ext rfl (max_eq_left hz) }
    rfl (convex_halfSpace_im_ge 0) continuous_subtype_val
    (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Complex.continuous_im.max continuous_const))) _)
    ⟨Complex.I, mem_interior.2 ⟨{z | 0 < z.im},
      fun z (hz : 0 < z.im) => show z ∈ halfPlane from hz.le,
      isOpen_lt continuous_const Complex.continuous_im, by simp⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- Every point of a marked surface has a neighbourhood homeomorphic to an open part of the closed
half-plane. -/
theorem exists_halfPlaneChart (h : IsMarkedSurface I S M) (x : S) :
    ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source := by
  let Φ : H ≃ₜ range I := I.isClosedEmbedding.isEmbedding.toHomeomorph
  obtain ⟨e, he⟩ := exists_halfPlaneChart_of_convex h.finrank_eq_two I.convex_range
    I.isClosed_range I.nonempty_interior (Φ (chartAt H x x))
  exact ⟨(chartAt H x).trans (Φ.toOpenPartialHomeomorph.trans e), mem_chart_source H x,
    mem_univ _, he⟩

/-- **Marked surfaces are the topological surfaces with boundary with finitely many marked
points**: a nonempty manifold, with any model with corners, is a marked surface exactly when each
of its points has a neighbourhood homeomorphic to an open part of the closed half-plane and the
set of marked points is finite. -/
theorem isMarkedSurface_iff [FiniteDimensional ℝ E] [Nonempty S] :
    IsMarkedSurface I S M ↔
      (∀ x : S, ∃ e : OpenPartialHomeomorph S halfPlane, x ∈ e.source) ∧ M.Finite := by
  refine ⟨fun h => ⟨exists_halfPlaneChart h, h.finite⟩, fun ⟨h, hM⟩ => ⟨?_, hM⟩⟩
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨e, he⟩ := h x
  rw [Brouwer.finrank_eq_of_mem_source I halfPlaneModel (chartAt H x) e (mem_chart_source H x) he,
    Complex.finrank_real_complex]

end Checks.MarkedSurface
