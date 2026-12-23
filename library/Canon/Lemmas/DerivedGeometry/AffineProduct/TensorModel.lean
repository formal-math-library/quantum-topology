import Canon.DerivedGeometry.DGCategory
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc

/-!
# Tensor models are coproducts

An object of `DGAlgebra k` is a tensor product of two others exactly when it is a coproduct of them
in commutative dg algebras; in particular the order of the factors does not matter.

## Main results

* `DerivedGeometry.isTensorModel_iff_existsUnique`: the universal property.
* `DerivedGeometry.IsTensorModel.symm`: the order of the factors does not matter.
-/

universe u

open CategoryTheory Simplicial CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S T : (DGAlgebra k) _⦋0⦌}

/-- `T` is a tensor product of `R` and `S` exactly when it receives maps from `R` and from `S`
such that every pair of maps from `R` and `S` to a commutative dg algebra extends uniquely. -/
theorem isTensorModel_iff_existsUnique :
    IsTensorModel R S T ↔
      ∃ (i : (algebraOf R).1 ⟶ (algebraOf T).1) (j : (algebraOf S).1 ⟶ (algebraOf T).1),
        ∀ ⦃A : CommDGAlgCat.{u} k⦄ (f : (algebraOf R).1 ⟶ A) (g : (algebraOf S).1 ⟶ A),
          ∃! h : (algebraOf T).1 ⟶ A, i ≫ h = f ∧ j ≫ h = g := by
  refine ⟨fun ⟨e⟩ => ⟨tensorLeft _ _ ≫ e.inv, tensorRight _ _ ≫ e.inv, fun A f g => ?_⟩, ?_⟩
  · refine ⟨e.hom ≫ tensorDesc f g, by simp, fun h ⟨h₁, h₂⟩ => ?_⟩
    rw [← Iso.inv_comp_eq]
    exact tensor_hom_ext (by simpa using h₁) (by simpa using h₂)
  · rintro ⟨i, j, H⟩
    obtain ⟨p, ⟨hp₁, hp₂⟩, -⟩ := H (tensorLeft _ _) (tensorRight _ _)
    refine ⟨p, tensorDesc i j, (H i j).unique ?_ ?_, tensor_hom_ext ?_ ?_⟩
    · rw [reassoc_of% hp₁, reassoc_of% hp₂]
      simp
    · simp
    · simp [hp₁]
    · simp [hp₂]

/-- The order of the factors of a tensor product does not matter. -/
theorem IsTensorModel.symm (h : IsTensorModel R S T) : IsTensorModel S R T := by
  obtain ⟨i, j, H⟩ := isTensorModel_iff_existsUnique.1 h
  refine isTensorModel_iff_existsUnique.2 ⟨j, i, fun A f g => ?_⟩
  simpa only [and_comm] using H g f

end DerivedGeometry
