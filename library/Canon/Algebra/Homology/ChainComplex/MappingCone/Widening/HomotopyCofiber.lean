import Canon.Algebra.Homology.ChainComplex.MappingCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single

universe u v

namespace HomotopyCofiberWidening

open CategoryTheory Limits HomologicalComplex

/-- Agreement in Davis–Kirk's case: for a chain map `f : C → C'` of `ℤ`-graded chain complexes
of `R`-modules, under the identifications `C(f)_n ≅ C_{n-1} ⊕ C'_n`, the differential
`C(f)_n → C(f)_{n-1}` is the matrix `(-∂, 0; f, ∂')`: it sends `(c, 0)` to `(-∂c, f c)` and
`(0, c')` to `(0, ∂'c')`.
Regime: Davis–Kirk's standing case, modules over a ring and differentials lowering the degree;
the library relaxes the coefficients and the shape.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.21.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Adams-Florou, Homeomorphisms,
homotopy equivalences and chain complexes, arXiv:1205.3024, Definition 7.21; Auroux, A beginner's
introduction to Fukaya categories, arXiv:1301.7056. -/
theorem homotopyCofiber_d_eq_matrix {R : Type u} [Ring R]
    {C C' : ChainComplex (ModuleCat.{v} R) ℤ} (f : C ⟶ C') (n : ℤ) :
    (homotopyCofiber.XIsoBiprod f n (n - 1) (by simp)).inv ≫ (homotopyCofiber f).d n (n - 1) ≫
        (homotopyCofiber.XIsoBiprod f (n - 1) (n - 2) (by simp; omega)).hom =
      biprod.desc (biprod.lift (-C.d (n - 1) (n - 2)) (f.f (n - 1)))
        (biprod.lift 0 (C'.d n (n - 1))) := by
  apply biprod.hom_ext'
  · rw [homotopyCofiber.inl_XIsoBiprod_inv_assoc, homotopyCofiber_d,
      homotopyCofiber.inlX_d_assoc f n (n - 1) (n - 2) (by simp) (by simp; omega)]
    apply biprod.hom_ext <;> simp
  · rw [homotopyCofiber.inr_XIsoBiprod_inv_assoc, homotopyCofiber_d,
      homotopyCofiber.inrX_d_assoc]
    apply biprod.hom_ext <;> simp

/-- An instance outside Davis–Kirk's case: the mapping cone of the zero map from `ℤ` in degree
`0` to itself, for complexes of the shape `ComplexShape.up ℤ` (differentials `C_n → C_{n+1}`),
is not zero in degree `-1`, where it is `C_0 ⊕ C'_{-1} = ℤ`; and this shape is not
Davis–Kirk's `ComplexShape.down ℤ`.
Regime: the shape of the complexes is relaxed; Davis–Kirk's differentials lower the degree.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 11.21.
See more: Lück, A Basic Introduction to Surgery Theory, Definition 2.6; Adams-Florou, Homeomorphisms,
homotopy equivalences and chain complexes, arXiv:1205.3024, Definition 7.21; Auroux, A beginner's
introduction to Fukaya categories, arXiv:1301.7056. -/
theorem not_isZero_homotopyCofiber_zero_up :
    ¬ IsZero ((homotopyCofiber
        (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶
          (single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ))).X (-1)) ∧
      ComplexShape.up ℤ ≠ ComplexShape.down ℤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := h.of_iso (homotopyCofiber.XIsoBiprod
      (0 : (single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⟶ _)
      (-1) 0 (by simp)).symm
    rw [biprod_isZero_iff] at h'
    have hZ := ModuleCat.isZero_of_iff_subsingleton.1
      (h'.1.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm)
    exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)
  · have h01 : (ComplexShape.up ℤ).Rel 0 1 := by simp
    rw [h] at h01
    simp at h01

end HomotopyCofiberWidening
