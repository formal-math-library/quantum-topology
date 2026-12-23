/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.ExtendChart

/-!
# Adding coordinate lines and substitutions are closed immersions

On Plücker coordinate rings, adding coordinate lines is surjective, and so is a substitution by a
surjective map of rings and a matrix with a right inverse, as their images contain the scalars
and all coordinates. So both give closed immersions of Grassmannians.

## Main results

* `Grassmannian.isClosedImmersion_extend`
* `Grassmannian.isClosedImmersion_substitution`
-/

open MvPolynomial CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- A map of rings to the coordinate ring whose range contains the scalars and the coordinates is
surjective. -/
theorem surjective_of_coordinate_mem_range {A : Type*} [CommRing A]
    (f : A →+* CoordinateRing k ι d) (hC : ∀ c, algebraMap k (CoordinateRing k ι d) c ∈ f.range)
    (hX : ∀ K, coordinate K ∈ f.range) : Function.Surjective f := by
  intro s
  obtain ⟨p, rfl⟩ := (pluckerMap k ι d).rangeRestrict_surjective s
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact hC c
  | add p q hp hq =>
    rw [map_add]
    exact f.range.add_mem hp hq
  | mul_X p K hp =>
    rw [map_mul]
    exact f.range.mul_mem hp (hX K)

variable [Fintype ι] (k ι d) (b : ℕ)

/-- Adding coordinate lines is surjective on coordinate rings. -/
theorem surjective_extendHom : Function.Surjective (extendHom k ι d b) := by
  refine surjective_of_coordinate_mem_range (extendHom k ι d b).toRingHom
    (fun c => ⟨algebraMap k _ c, Subtype.ext (AlgHom.commutes (ambientExtend k ι d b) c)⟩)
    fun K => ⟨coordinate (Sum.map K id ∘ finSumFinEquiv.symm), Subtype.ext ?_⟩
  change (extendHom k ι d b (coordinate (Sum.map K id ∘ finSumFinEquiv.symm)) : Ambient k ι d) = _
  rw [extendHom_coordinate, coe_coordinate, minorInAmbient]
  exact congrArg _ (det_blockMatrix_submatrix (genericMatrix k ι d) K)

/-- **Adding coordinate lines is a closed immersion of Grassmannians.** -/
theorem isClosedImmersion_extend : IsClosedImmersion (extend k ι d b) :=
  Proj.isClosedImmersion_map_of_surjective _ (surjective_extendHom k ι d b)

variable {k ι} {k' : Type u} [CommRing k'] {ι' : Type u} [Fintype ι'] [DecidableEq ι']
  (φ : k →+* k') (C : Matrix ι' ι k')

/-- A substitution by a surjective map of rings and a matrix with a right inverse is surjective
on coordinate rings. -/
theorem surjective_substitutionHom (hφ : Function.Surjective φ)
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) : Function.Surjective (substitutionHom d φ C) := by
  obtain ⟨D, hD⟩ := hC
  have hscalar : ∀ c, algebraMap k' (CoordinateRing k' ι' d) c ∈
      (substitutionHom d φ C).toRingHom.range := fun c => by
    obtain ⟨c, rfl⟩ := hφ c
    exact ⟨algebraMap k _ c, substitutionHom_algebraMap d φ C c⟩
  refine surjective_of_coordinate_mem_range _ hscalar fun K => ?_
  have key : coordinate (k := k') K = ∑ J : Fin d → ι,
      algebraMap k' _ (∏ j, D (J j) (K j)) * substitutionHom d φ C (coordinate J) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, coe_coordinate, minorInAmbient]
    simp only [MulMemClass.coe_mul, substitutionHom_coordinate]
    have h := det_mul_submatrix (substitutedMatrix d C) (D.map MvPolynomial.C) K
    rw [substitutedMatrix, Matrix.mul_assoc, ← Matrix.map_mul, hD,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Subalgebra.coe_algebraMap,
      IsScalarTower.algebraMap_apply k' (MvPolynomial (Fin d × ι') k') (Ambient k' ι' d),
      Polynomial.algebraMap_eq, Polynomial.C_mul_monomial, MvPolynomial.algebraMap_eq]
    congr 2
    rw [map_prod]
    rfl
  rw [key]
  exact sum_mem fun J _ => mul_mem (hscalar _) ⟨coordinate J, rfl⟩

/-- **A substitution by a surjective map of rings is a closed immersion of Grassmannians.** -/
theorem isClosedImmersion_substitution (hφ : Function.Surjective φ)
    (hC : ∃ D : Matrix ι ι' k', C * D = 1) : IsClosedImmersion (substitution d φ C hC) :=
  Proj.isClosedImmersion_map_of_surjective _ (surjective_substitutionHom d φ C hφ hC)

end Grassmannian

end
