/-
Pseudo-Anosov classes of a sphere with four marked points have hyperbolic matrices.
-/
import Canon.Lemmas.Checks.Surface.Proofs.KeptCurve
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.EssentialCurves
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.ReducibleTwists

/-!
# Pseudo-Anosov classes of the four-punctured sphere

In Birman's presentation a class is pseudo-Anosov when its matrix is hyperbolic.  On a sphere with
four marked points these are the classes that are neither periodic nor reducible.

## Main results

* `Checks.SphereFour.RealChart.isPseudoAnosov_equivMod_iff`
-/

noncomputable section

open Set Function Canon Canon.FourPuncturedSphere
open scoped Manifold ContDiff
open Export.SphereFour

namespace Checks.SphereFour.RealChart

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
  {o : Manifold.Orientation (𝓡 2) M} {P : Finset M} (R : RealChart o.toOther P)

/-- A class with a representative that keeps the circle round two marked points has a matrix that
is not hyperbolic. -/
theorem not_isPseudoAnosov_of_image_eq {x : Surface.SphereFour.Mod}
    {f : Surface.diffeoGroup o (P : Set M)} (hx : R.equivMod x = QuotientGroup.mk f)
    (hf : (f : M ≃ₜ M) '' (R.chart '' circleSet) = R.chart '' circleSet) :
    ¬ Surface.SphereFour.IsPseudoAnosov x := by
  intro hpA
  set g := Surface.diffeoGroupEquivOther o (P : Set M) f with hg
  set N := orderOf (MappingClassGroup.perm o.toOther (P : Set M)
    (MappingClassGroup.mk o.toOther _ g)) with hN
  have hN0 : 0 < N := orderOf_pos _
  have hxg : R.hom (x ^ N) = MappingClassGroup.mk o.toOther _ (g ^ N) := by
    rw [map_pow, map_pow, R.equivMod_eq_mk_iff.1 hx]
  have hfix : ((g ^ N : markedDiffeomorphismGroup o.toOther (P : Set M)) : M ≃ₜ M) R.pole =
      R.pole := by
    have h := MappingClassGroup.coe_perm_mk_apply o.toOther (P : Set M) (g ^ N)
      ⟨R.pole, R.coe_eq.superset (mem_insert _ _)⟩
    rw [map_pow, map_pow, hN, pow_orderOf_eq_one] at h
    exact h.symm
  have hc : ((g ^ N : markedDiffeomorphismGroup o.toOther (P : Set M)) : M ≃ₜ M) ''
      (R.chart '' circleSet) = R.chart '' circleSet := by
    have h := image_zpow_eq (f := (g : M ≃ₜ M)) hf N
    rwa [zpow_natCast, ← Subgroup.coe_pow] at h
  obtain ⟨h, hh⟩ := exists_reads R.isPlaneChart R.isOrientationPreserving R.range_chart _ hfix
  obtain ⟨u, hu⟩ := exists_turnClass_eq h
  have h01 := zero_one_eq_zero_of_keeps hu.symm ((hh.image_eq_iff R.isPlaneChart).1 hc)
  have hxu : x ^ N = Surface.SphereFour.Mod.mk (firstTwo u) := by
    refine R.bijective_hom.1 (hxg.trans ?_)
    rw [mk_firstTwo, R.hom_lift]
    exact ((mk_eq_mk_iff_of_reads R.isPlaneChart R.range_chart (R.word_spec u).1 hfix
      (R.word_spec u).2 hh).2 hu).symm
  have h2 := Surface.SphereFour.Sanity.isPseudoAnosov_pow hpA hN0.ne'
  rw [hxu, Surface.SphereFour.Sanity.isPseudoAnosov_mk_iff, homologyMatrix_firstTwo] at h2
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_cycle,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul,
    Matrix.trace_fin_two] at h2
  have hdet := (turnMatrix u).det_coe
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h3 | h3 <;> rw [h3] at hdet h2
  · rw [one_mul] at hdet
    norm_num [hdet] at h2
  · rw [show (turnMatrix u : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 by linarith] at h2
    norm_num at h2

/-- **Pseudo-Anosov classes of the four-punctured sphere.**  On a sphere with four marked points
the classes with a hyperbolic matrix are those that are neither periodic nor reducible. -/
theorem isPseudoAnosov_equivMod_iff (hM : Surface.IsOfType M 0 0 0) {x : Surface.SphereFour.Mod} :
    Surface.Mod.IsPseudoAnosov (R.equivMod x) ↔ Surface.SphereFour.IsPseudoAnosov x := by
  refine ⟨R.isPseudoAnosov_of_equivMod, fun hx => ⟨⟨_, _, _, hM⟩, P.finite_toSet,
    by rw [ModelWithCorners.interior_eq_univ]; exact subset_univ _, fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨m, g, c, hm, hg, hc, hgc⟩ := KeptCurve.exists_pow_image_eq o P.finite_toSet h
    have hr : (0 : ℝ) < 9 / 10 := by norm_num
    let y : SimpleClosedCurve (𝓡 2) M := R.isPlaneChart.pushCurve (Homeomorph.refl ℂ) (one_mem _)
      (SimpleClosedCurve.roundCircle (-(1 / 2)) (9 / 10) hr.ne')
    have hy : y.range = R.chart '' circleSet := by
      rw [circleSet_eq, ← range_roundCircle _ hr, SimpleClosedCurve.range, SimpleClosedCurve.range,
        ← range_comp]
      rfl
    obtain ⟨e, -⟩ := R.exists_equiv_point
    obtain ⟨D, hD⟩ := exists_image_range_eq o hM.isSurfaceOfType (P := P)
      (by simpa using (Fintype.card_congr e).symm)
      (hy ▸ isEssentialCurveSystem_image_circle R.isPlaneChart) hc
    obtain ⟨z, hz⟩ := R.equivMod.surjective (QuotientGroup.mk D)
    refine R.not_isPseudoAnosov_of_image_eq (x := z⁻¹ * x ^ m * z) (f := D⁻¹ * g * D) ?_ ?_ ?_
    · rw [map_mul, map_mul, map_inv, map_pow, hz, ← hg]
      rfl
    · rw [← hy]
      show ((D : M ≃ₜ M).symm ∘ (g : M ≃ₜ M) ∘ (D : M ≃ₜ M)) '' y.range = y.range
      rw [image_comp, image_comp, hD, hgc, ← hD, ← image_comp, Homeomorph.symm_comp_self, image_id]
    · have h1 := (Surface.SphereFour.Sanity.isPseudoAnosov_conj_iff z⁻¹ (x ^ m)).2
        (Surface.SphereFour.Sanity.isPseudoAnosov_pow hx hm.ne')
      rwa [inv_inv] at h1
  · rw [Surface.Mod.isPeriodic_iff_isOfFinOrder, isOfFinOrder_iff_pow_eq_one] at h
    obtain ⟨n, hn, hxn⟩ := h
    rw [← map_pow, map_eq_one_iff _ R.equivMod.injective] at hxn
    exact Surface.SphereFour.Sanity.pow_ne_one_of_isPseudoAnosov hx hn.ne' hxn

end Checks.SphereFour.RealChart
