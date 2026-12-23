import Canon.Algebra.Homology.ChainComplex.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single

universe u v

namespace ConeWidening

open CategoryTheory Limits HomologicalComplex

/-- Agreement in Davis–Kirk's case: for a `ℤ`-graded chain complex `C` of `R`-modules, under
the identifications `Cone(C)_n ≅ C_{n-1} ⊕ C_n`, the differential `Cone(C)_n → Cone(C)_{n-1}`
is the matrix `(-∂, 0; Id, ∂)`: it sends `(a, 0)` to `(-∂a, a)` and `(0, b)` to `(0, ∂b)`.
Regime: Davis–Kirk's standing case, modules over a ring and differentials lowering the degree;
the library relaxes the coefficients and the shape.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.21.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Friedman, Singular
intersection homology; Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes,
arXiv:1205.3024, Definition 7.21. -/
theorem cone_d_eq_matrix {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (homotopyCofiber.XIsoBiprod (𝟙 C) n (n - 1) (by simp)).inv ≫ C.cone.d n (n - 1) ≫
        (homotopyCofiber.XIsoBiprod (𝟙 C) (n - 1) (n - 2) (by simp; omega)).hom =
      biprod.desc (biprod.lift (-C.d (n - 1) (n - 2)) (𝟙 (C.X (n - 1))))
        (biprod.lift 0 (C.d n (n - 1))) := by
  apply biprod.hom_ext'
  · rw [homotopyCofiber.inl_XIsoBiprod_inv_assoc, homotopyCofiber_d,
      homotopyCofiber.inlX_d_assoc (𝟙 C) n (n - 1) (n - 2) (by simp) (by simp; omega)]
    apply biprod.hom_ext <;> simp
  · rw [homotopyCofiber.inr_XIsoBiprod_inv_assoc, homotopyCofiber_d,
      homotopyCofiber.inrX_d_assoc]
    apply biprod.hom_ext <;> simp

/-- An instance outside Davis–Kirk's case: the cone on `ℤ` in degree `0`, for complexes of the
shape `ComplexShape.up ℤ` (differentials `C_n → C_{n+1}`), is not zero in degree `-1`, where it
is `C_0 ⊕ C_{-1} = ℤ`; and this shape is not Davis–Kirk's `ComplexShape.down ℤ`.
Regime: the shape of the complexes is relaxed; Davis–Kirk's differentials lower the degree.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.21.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Friedman, Singular
intersection homology; Adams-Florou, Homeomorphisms, homotopy equivalences and chain complexes,
arXiv:1205.3024, Definition 7.21. -/
theorem not_isZero_cone_single_up :
    ¬ IsZero (((single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of ℤ ℤ)).cone.X (-1)) ∧
      ComplexShape.up ℤ ≠ ComplexShape.down ℤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.of_iso (homotopyCofiber.XIsoBiprod
      (𝟙 ((single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ)))
      (-1) 0 (by simp)).symm
    rw [biprod_isZero_iff] at h'
    have hZ := ModuleCat.isZero_of_iff_subsingleton.1
      (h'.1.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm)
    exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)
  · have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
    rw [h] at h01
    simp at h01

end ConeWidening
