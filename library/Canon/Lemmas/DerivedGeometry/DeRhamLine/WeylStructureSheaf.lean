import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylComplexImage
import Mathlib.Algebra.Homology.Single

/-!
# The complex of `k[x]` with `d/dx`

As a complex of modules over the Weyl algebra, `k[x]` with the connection `d/dx` is the structure
sheaf of the line in degree zero.

## Main results

* `DerivedGeometry.DeRhamLine.nonempty_toWeylComplex_unit_iso`.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k]

/-- The connection `d/dx` on the polynomials. -/
private abbrev polynomialConnection : AffineDModule.Connection
    (ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) where
  del i := (MvPolynomial.pderiv i).toLinearMap.toAddMonoidHom
  leibniz i p m := by
    show MvPolynomial.pderiv i (p * m) = MvPolynomial.pderiv i p * m + p * MvPolynomial.pderiv i m
    rw [MvPolynomial.pderiv_mul]
  comm := AffineDModule.pderiv_comm

/-- **`k[x]` with `d/dx` is the structure sheaf in degree zero.** -/
theorem nonempty_toWeylComplex_unit_iso :
    Nonempty ((toWeylComplex k).obj (ConnectionModule.unit (lineDerivation k)) ≅
      (HomologicalComplex.single _ (ComplexShape.down ℤ) 0).obj
        (AffineDModule.structureSheaf k (Fin 1))) := by
  let M := ConnectionModule.unit (lineDerivation k)
  let c := M.pieceConnection 0
  let g : M.weylPiece 0 →+ AffineDModule.structureSheaf k (Fin 1) :=
    { toFun := fun x => (show PUnit.{u + 1} →₀ MvPolynomial (Fin 1) k from x.1) PUnit.unit
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hg : ∀ w x, g (w • x) = w • g x := fun w => map_smul_of_commutes g
    (fun p x => (congrArg g (c.ofPolynomial_smul_section p x)).trans
      ((polynomialConnection k).ofPolynomial_smul_section p (g x)).symm)
    (fun x => (congrArg g (c.D_smul_section 0 x)).trans
      ((polynomialConnection k).D_smul_section 0 (g x)).symm) w
  let φ : M.weylPiece 0 ⟶ AffineDModule.structureSheaf k (Fin 1) :=
    ModuleCat.ofHom (X := M.weylPiece 0) (Y := AffineDModule.structureSheaf k (Fin 1))
      { toFun := g, map_add' := g.map_add, map_smul' := hg }
  have hφ : IsIso φ := by
    refine (ConcreteCategory.isIso_iff_bijective φ).2 ⟨fun x y h => ?_, fun p => ?_⟩
    · exact Subtype.ext (Finsupp.ext fun a => (by cases a; exact h))
    · refine ⟨⟨(Finsupp.single PUnit.unit (show MvPolynomial (Fin 1) k from p) :
        PUnit.{u + 1} →₀ MvPolynomial (Fin 1) k), fun a => ?_⟩, Finsupp.single_eq_same⟩
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
  have hzero : ∀ n : ℤ, n ≠ 0 → Limits.IsZero (M.weylPiece n) := fun n hn => by
    have : Subsingleton (M.weylPiece n) := ⟨fun x y => Subtype.ext (Finsupp.ext fun a => by
      have hx : ∀ z : M.weylPiece n, (show PUnit.{u + 1} →₀ MvPolynomial (Fin 1) k from z.1) a =
          0 :=
        fun z => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg
          (show n - 0 ≠ 0 by simpa using hn) (z.2 a)
      exact (hx x).trans (hx y).symm)⟩
    exact ModuleCat.isZero_of_subsingleton _
  let f := HomologicalComplex.mkHomToSingle (K := (toWeylComplex k).obj M) φ fun i hi => by
    exact (hzero i (by rintro rfl; simp at hi)).eq_of_src _ _
  have : ∀ n, IsIso (f.f n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      rw [show f.f 0 = φ ≫ _ from HomologicalComplex.mkHomToSingle_f _ _]
      exact IsIso.comp_isIso' hφ inferInstance
    · exact (hzero n hn).isIso (HomologicalComplex.isZero_single_obj_X _ _ _ n hn) _
  have := HomologicalComplex.Hom.isIso_of_components f
  exact ⟨asIso f⟩

end DerivedGeometry.DeRhamLine
