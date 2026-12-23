/-
Projective space is smooth over its base.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smoothness of projective space

The chart `D₊(X i)` of projective `n`-space over a ring `A` is affine `n`-space over `A`, with the
coordinates `X k / X i` for `k ≠ i`.  So projective space is smooth over its base.

## Main results

* `AlgebraicGeometry.smooth_projectiveSpaceToBase`.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.projectiveSpace

variable (n : ℕ) (A : Type u) [CommRing A]

/-- The affine coordinates of the chart `D₊(X i)`, as a map out of the polynomial ring. -/
def chartHom (i : Fin (n + 1)) : MvPolynomial (Fin n) A →+* Away (grading n A) (X i) :=
  eval₂Hom ((fromZeroRingHom (grading n A) _).comp (algebraMap A (grading n A 0)))
    fun k => coordinateFraction n A i (i.succAbove k)

/-- Setting the variable `X i` to one splits the chart map. -/
theorem injective_chartHom (i : Fin (n + 1)) : Function.Injective (chartHom n A i) := by
  let e : MvPolynomial (Fin (n + 1)) A →+* MvPolynomial (Fin n) A :=
    (aeval (R := A) (i.insertNth (α := fun _ => MvPolynomial (Fin n) A) 1 X)).toRingHom
  have he : e (X i) * 1 = 1 := by simp [e]
  let L : Away (grading n A) (X i) →+* MvPolynomial (Fin n) A :=
    (Localization.awayLift e (X i) (isUnit_iff_exists_inv.mpr ⟨1, he⟩)).comp
      (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin (n + 1)) A)))
  have hL : L.comp (chartHom n A i) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_
    · simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_C]
      change Localization.awayLift e (X i) _ (Localization.mk (C a) 1) = C a
      rw [Localization.mk_one_eq_algebraMap, Localization.awayLift, IsLocalization.Away.lift,
        IsLocalization.lift_eq]
      simp [e]
    · simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_X', RingHom.id_apply,
        HomogeneousLocalization.algebraMap_apply, val_coordinateFraction]
      have := Localization.awayLift_mk e (X i) (X (i.succAbove k)) 1 he 1
      simp only [pow_one] at this
      exact this.trans (by simp [e])
  exact Function.LeftInverse.injective (g := L) fun p => DFunLike.congr_fun hL p

/-- The coordinates generate the chart over the base ring. -/
theorem surjective_chartHom (i : Fin (n + 1)) : Function.Surjective (chartHom n A i) := by
  rw [← RingHom.range_eq_top, ← top_le_iff, ← closure_coordinateFraction n A i,
    Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨C a, eval₂Hom_C _ _ a⟩
  · rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · refine ⟨1, (map_one _).trans (HomogeneousLocalization.val_injective _ ?_)⟩
      rw [HomogeneousLocalization.val_one, val_coordinateFraction]
      exact (Localization.mk_self ⟨X k, Submonoid.mem_powers _⟩).symm
    · exact ⟨X j, eval₂Hom_X' _ _ _⟩

/-- The chart ring of projective space is the polynomial ring. -/
def chartEquiv (i : Fin (n + 1)) : MvPolynomial (Fin n) A ≃+* Away (grading n A) (X i) :=
  RingEquiv.ofBijective _ ⟨injective_chartHom n A i, surjective_chartHom n A i⟩

/-- Affine space as the chart `D₊(X i)` of projective space. -/
def chart (i : Fin (n + 1)) : Spec (.of (MvPolynomial (Fin n) A)) ⟶ projectiveSpaceRing n A :=
  Spec.map (chartEquiv n A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading n A) (X i) (coordinate_mem n A i) one_pos

instance (i : Fin (n + 1)) : IsOpenImmersion (chart n A i) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (chartEquiv n A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading n A) (X i) (coordinate_mem n A i) one_pos))

/-- The chart is a map over the base ring. -/
theorem chart_toBase (i : Fin (n + 1)) : chart n A i ≫ projectiveSpaceToBase n A =
    Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A))) := by
  rw [chart, projectiveSpaceToBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change (chartEquiv n A i).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  exact (eval₂Hom_C _ _ a).symm

/-- The charts cover projective space. -/
theorem iSup_opensRange_chart : ⨆ i : Fin (n + 1), (chart n A i).opensRange = ⊤ := by
  have h (i : Fin (n + 1)) :
      (chart n A i).opensRange = Proj.basicOpen (grading n A) (X i) := by
    change (Spec.map (chartEquiv n A i).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading n A) (X i) (coordinate_mem n A i) one_pos).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  simp only [h]
  exact (projectiveSpaceChartData n A).iSup_chart

/-- Projective space is smooth over its base. -/
instance _root_.AlgebraicGeometry.smooth_projectiveSpaceToBase :
    Smooth (projectiveSpaceToBase n A) := by
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) _
    (iSup_opensRange_chart n A) fun i => ?_
  rw [← (chart n A i).isoOpensRange_inv_comp, Category.assoc, chart_toBase]
  refine IsZariskiLocalAtSource.comp (P := @Smooth.{u}) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.projectiveSpace

end
