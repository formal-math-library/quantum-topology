import Canon.AlgebraicGeometry.AlgebraicCycle.Numerical
import Mathlib.FieldTheory.IsAlgClosed.Basic

open CategoryTheory Polynomial

noncomputable section

namespace AlgebraicGeometry.SmoothPairWidening

def lineStructure : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

def origin : Spec (.of ℚ) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))

instance : IsClosedImmersion origin :=
  IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨Polynomial.C a, by simp⟩

instance : Smooth lineStructure := by
  rw [lineStructure, HasRingHomProperty.Spec_iff (P := @Smooth)]
  simp only [CommRingCat.hom_ofHom]
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

instance : IsVariety lineStructure where
  toIsSeparated := inferInstance
  toLocallyOfFiniteType := by
    rw [lineStructure, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    simp only [CommRingCat.hom_ofHom]
    rw [RingHom.finiteType_algebraMap]
    infer_instance
  toQuasiCompact := inferInstance

theorem origin_comp_lineStructure : origin ≫ lineStructure = 𝟙 _ := by
  rw [origin, lineStructure, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  simp

theorem isSmoothPair_origin : Scheme.Hom.IsSmoothPair origin lineStructure :=
  ⟨inferInstance, inferInstance, inferInstance, by
    rw [origin_comp_lineStructure]; infer_instance⟩

theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := by
  intro h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
  linarith [mul_self_nonneg z]

theorem widening : Scheme.Hom.IsSmoothPair origin lineStructure ∧ ¬ IsAlgClosed ℚ :=
  ⟨isSmoothPair_origin, not_isAlgClosed_rat⟩

end AlgebraicGeometry.SmoothPairWidening
