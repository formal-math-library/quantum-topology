import Canon.ClassicalLanglands.ProjectiveLine
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ProjectiveSpaceChart
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth

/-!
# The affine charts of the projective line

The two standard charts of the projective line over a ring `A` are affine lines over `A`. Hence
the projective line is smooth of relative dimension one; it is proper, being projective space of
dimension one.

## Main results

* `AlgebraicGeometry.projectiveLine.chart`: the open immersions of the affine line.
* `AlgebraicGeometry.projectiveLine.isProper_hom`.
* `AlgebraicGeometry.projectiveLine.smoothOfRelativeDimension_hom`.
-/

open CategoryTheory HomogeneousLocalization MvPolynomial

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry.projectiveLine

variable (A : Type u) [CommRing A]

/-- The projective line is proper over its base ring. -/
instance isProper_hom : IsProper (projectiveLine A).hom :=
  inferInstanceAs (IsProper (projectiveSpaceToBase 1 A))

/-- The affine coordinate of the chart `D₊(X i)`, as a map out of the polynomial ring in one
variable: the variable goes to `X (i + 1) / X i`. -/
def chartHom (i : Fin 2) : MvPolynomial (Fin 1) A →+* Away (grading 1 A) (X i) :=
  eval₂Hom ((fromZeroRingHom (grading 1 A) _).comp (algebraMap A (grading 1 A 0)))
    fun _ => coordinateFraction 1 A i (i + 1)

/-- Setting the variable `X i` to one splits the chart map. -/
theorem injective_chartHom (i : Fin 2) : Function.Injective (chartHom A i) := by
  let e : MvPolynomial (Fin 2) A →+* MvPolynomial (Fin 1) A :=
    (aeval (R := A) fun k : Fin 2 => if k = i then 1 else X 0).toRingHom
  have he : e (X i) * 1 = 1 := by simp [e]
  let L : Away (grading 1 A) (X i) →+* MvPolynomial (Fin 1) A :=
    (Localization.awayLift e (X i) (isUnit_iff_exists_inv.mpr ⟨1, he⟩)).comp
      (algebraMap _ (Localization.Away (X i : MvPolynomial (Fin 2) A)))
  have hL : L.comp (chartHom A i) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun k => ?_
    · simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_C]
      change Localization.awayLift e (X i) _ (Localization.mk (C a) 1) = C a
      rw [Localization.mk_one_eq_algebraMap, Localization.awayLift, IsLocalization.Away.lift,
        IsLocalization.lift_eq]
      simp [e]
    · rw [Subsingleton.elim k 0]
      simp only [L, chartHom, RingHom.comp_apply, eval₂Hom_X', RingHom.id_apply,
        HomogeneousLocalization.algebraMap_apply, val_coordinateFraction]
      have := Localization.awayLift_mk e (X i) (X (i + 1)) 1 he 1
      simp only [pow_one] at this
      refine this.trans ?_
      fin_cases i <;> simp [e]
  exact Function.LeftInverse.injective (g := L) fun p => DFunLike.congr_fun hL p

/-- The coordinate generates the chart over the base ring. -/
theorem surjective_chartHom (i : Fin 2) : Function.Surjective (chartHom A i) := by
  rw [← RingHom.range_eq_top, ← top_le_iff, ← closure_coordinateFraction 1 A i,
    Subring.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
  · exact ⟨C a, eval₂Hom_C _ _ a⟩
  · by_cases h : k = i
    · subst h
      refine ⟨1, (map_one _).trans (HomogeneousLocalization.val_injective _ ?_)⟩
      rw [HomogeneousLocalization.val_one, val_coordinateFraction]
      exact (Localization.mk_self ⟨X k, Submonoid.mem_powers _⟩).symm
    · refine ⟨X 0, ?_⟩
      have : k = i + 1 := by revert h; fin_cases i <;> fin_cases k <;> simp
      subst this
      exact eval₂Hom_X' _ _ _

/-- The chart ring of the projective line is the polynomial ring in one variable. -/
def chartEquiv (i : Fin 2) : MvPolynomial (Fin 1) A ≃+* Away (grading 1 A) (X i) :=
  RingEquiv.ofBijective _ ⟨injective_chartHom A i, surjective_chartHom A i⟩

/-- The affine line as the chart `D₊(X i)` of the projective line. -/
def chart (i : Fin 2) : Spec (.of (MvPolynomial (Fin 1) A)) ⟶ (projectiveLine A).left :=
  Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos

instance (i : Fin 2) : IsOpenImmersion (chart A i) :=
  inferInstanceAs (IsOpenImmersion (Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos))

/-- The chart is a map over the base ring. -/
@[reassoc]
theorem chart_hom (i : Fin 2) : chart A i ≫ (projectiveLine A).hom =
    Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A))) := by
  change (Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos) ≫
      projectiveSpaceToBase 1 A = _
  rw [projectiveSpaceToBase, Category.assoc, Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  change (chartEquiv A i).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  exact (eval₂Hom_C _ _ a).symm

/-- The two charts cover the projective line. -/
theorem iSup_opensRange_chart : ⨆ i : Fin 2, (chart A i).opensRange = ⊤ := by
  have h (i : Fin 2) : (chart A i).opensRange = Proj.basicOpen (grading 1 A) (X i) := by
    change (Spec.map (chartEquiv A i).symm.toCommRingCatIso.hom ≫
      Proj.awayι (grading 1 A) (X i) (coordinate_mem 1 A i) one_pos).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  simp only [h]
  exact (projectiveSpaceChartData 1 A).iSup_chart

/-- The affine line is standard smooth of relative dimension one over its base. -/
theorem isStandardSmooth_algebraMap :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap A (MvPolynomial (Fin 1) A)) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let P : Algebra.SubmersivePresentation A (MvPolynomial (Fin 1) A) (Fin 1) PEmpty.{1} :=
    { toGenerators := Algebra.Generators.mvPolynomial A (Fin 1)
      relation := PEmpty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
      map := PEmpty.elim
      map_inj := fun a => a.elim
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
          map_one]
        exact isUnit_one }
  exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-- The projective line is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_hom : SmoothOfRelativeDimension 1 (projectiveLine A).hom := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_opensRange_chart A) fun i => ?_
  rw [← (chart A i).isoOpensRange_inv_comp, Category.assoc, chart_hom]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmooth_algebraMap A)

/-- The projective line is smooth. -/
instance smooth_hom : Smooth (projectiveLine A).hom :=
  SmoothOfRelativeDimension.smooth 1 _

end AlgebraicGeometry.projectiveLine
