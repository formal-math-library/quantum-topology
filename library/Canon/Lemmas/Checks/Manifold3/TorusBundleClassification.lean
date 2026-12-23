import Canon.Lemmas.TorusBundle.Homeomorphic

/-!
# The classification of hyperbolic torus bundles

The torus bundles `M_A` and `M_B` of two hyperbolic matrices of `SL(2, ℤ)` are homeomorphic exactly
when `A` is conjugate in `GL(2, ℤ)` to `B` or to its inverse.

## Main results

* `Checks.TorusBundleClassification.nonempty_homeomorph_iff`.
-/

open Matrix
open scoped MatrixGroups

namespace Checks.TorusBundleClassification

/-- The endomorphisms of the torus compose as the matrices multiply. -/
theorem linMap_linMap (P Q : Matrix (Fin 2) (Fin 2) ℤ) (x : Circle × Circle) :
    Torus.linMap (P 0 0) (P 0 1) (P 1 0) (P 1 1)
        (Torus.linMap (Q 0 0) (Q 0 1) (Q 1 0) (Q 1 1) x) =
      Torus.linMap ((P * Q) 0 0) ((P * Q) 0 1) ((P * Q) 1 0) ((P * Q) 1 1) x := by
  rw [Torus.linMap_comp]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]

/-- The endomorphism of the identity matrix is the identity. -/
theorem linMap_one_apply (x : Circle × Circle) :
    Torus.linMap ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0) ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1)
      ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0) ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1) x = x :=
  congrFun Torus.linMap_one x

/-- The homeomorphism of the torus induced by an invertible integral matrix. -/
noncomputable def latticeHomeomorph (P : GL (Fin 2) ℤ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun := Torus.linMap (P 0 0) (P 0 1) (P 1 0) (P 1 1)
  invFun := Torus.linMap (P⁻¹ 0 0) (P⁻¹ 0 1) (P⁻¹ 1 0) (P⁻¹ 1 1)
  left_inv x := (linMap_linMap P.2 P.1 x).trans (by rw [P.inv_val, linMap_one_apply])
  right_inv x := (linMap_linMap P.1 P.2 x).trans (by rw [P.val_inv, linMap_one_apply])
  continuous_toFun := (Torus.contMDiff_linMap _ _ _ _).continuous
  continuous_invFun := (Torus.contMDiff_linMap _ _ _ _).continuous

/-- The homeomorphism of a product of matrices is the composite. -/
theorem latticeHomeomorph_mul (P Q : GL (Fin 2) ℤ) :
    latticeHomeomorph (P * Q) = latticeHomeomorph P * latticeHomeomorph Q :=
  Homeomorph.ext fun x => (linMap_linMap P.1 Q.1 x).symm

/-- For a matrix of determinant one it is the automorphism of the torus bundle. -/
theorem latticeHomeomorph_toGL (A : SL(2, ℤ)) :
    latticeHomeomorph (SpecialLinearGroup.toGL A) =
      (Manifold3.torusAutomorphism A).toHomeomorph :=
  Homeomorph.ext fun _ => rfl

/-- Matrices that are conjugate in `GL(2, ℤ)` have homeomorphic torus bundles. -/
theorem nonempty_homeomorph_of_conj {A B : SL(2, ℤ)} {P : GL (Fin 2) ℤ}
    (h : P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B) :
    Nonempty (Manifold3.TorusBundle A ≃ₜ Manifold3.TorusBundle B) := by
  have h' : P * SpecialLinearGroup.toGL A⁻¹ = SpecialLinearGroup.toGL B⁻¹ * P := by
    rw [map_inv, map_inv, ← h]
    group
  have e : latticeHomeomorph P * (Manifold3.torusAutomorphism A⁻¹).toHomeomorph *
      (latticeHomeomorph P)⁻¹ = (Manifold3.torusAutomorphism B⁻¹).toHomeomorph := by
    rw [mul_inv_eq_iff_eq_mul, ← latticeHomeomorph_toGL, ← latticeHomeomorph_toGL,
      ← latticeHomeomorph_mul, ← latticeHomeomorph_mul, h']
  have hA := (MappingTorusB.isPresentation_mk
    (Manifold3.torusAutomorphism A⁻¹).toHomeomorph).conj (latticeHomeomorph P)
  rw [e] at hA
  exact ⟨hA.homeomorph (MappingTorusB.isPresentation_mk _)⟩

/-- The torus bundles of a matrix and of its inverse are homeomorphic. -/
theorem nonempty_homeomorph_inv (A : SL(2, ℤ)) :
    Nonempty (Manifold3.TorusBundle A⁻¹ ≃ₜ Manifold3.TorusBundle A) := by
  have e : ((Manifold3.torusAutomorphism A⁻¹).toHomeomorph)⁻¹ =
      (Manifold3.torusAutomorphism A⁻¹⁻¹).toHomeomorph := by
    rw [inv_eq_iff_mul_eq_one, ← latticeHomeomorph_toGL, ← latticeHomeomorph_toGL,
      ← latticeHomeomorph_mul, ← map_mul, mul_inv_cancel, map_one]
    exact Homeomorph.ext linMap_one_apply
  have h := (MappingTorusB.isPresentation_mk
    (Manifold3.torusAutomorphism A⁻¹).toHomeomorph).inv
  rw [e] at h
  exact ⟨(MappingTorusB.isPresentation_mk _).homeomorph h⟩

/-- **The classification of the torus bundles of hyperbolic matrices.** Two of them are
homeomorphic exactly when the one matrix is conjugate in `GL(2, ℤ)` to the other or to its
inverse. -/
theorem nonempty_homeomorph_iff {A B : SL(2, ℤ)}
    (hA : 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)|)
    (hB : 2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)|) :
    Nonempty (Manifold3.TorusBundle A ≃ₜ Manifold3.TorusBundle B) ↔
      ∃ P : GL (Fin 2) ℤ,
        P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
          P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹ := by
  refine ⟨fun ⟨e⟩ => TorusBundle.exists_conj_of_homeomorph_torusBundle hA hB e, ?_⟩
  rintro ⟨P, hP | hP⟩
  · exact nonempty_homeomorph_of_conj hP
  · rw [← map_inv] at hP
    obtain ⟨e⟩ := nonempty_homeomorph_of_conj hP
    obtain ⟨f⟩ := nonempty_homeomorph_inv B
    exact ⟨e.trans f⟩

end Checks.TorusBundleClassification
