import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamDuality
import Canon.Lemmas.LanglandsStatement.DeRhamDualityHolonomic

/-!
# Symmetry of de Rham cohomology from the operations on holonomic complexes

For `X` proper and smooth of relative dimension `d` over an algebraically closed field of
characteristic zero the operations on holonomic complexes pair `O_X` with `O_X` shifted by `2d`,
so the de Rham cohomology is symmetric about `d`.

## Main results

* `LanglandsStatement.finrank_ext_symm_of_operations`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
  ClassicalLanglands.ProperComparison

universe u w

namespace LanglandsStatement

attribute [local instance] hasExt_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} [IsAlgClosed k]

/-- **De Rham cohomology of a smooth proper scheme is symmetric about its dimension**, given the
operations on holonomic complexes. -/
theorem finrank_ext_symm_of_operations (I : HolonomicInputs P) (X : SmoothVariety k)
    [IsProper X.obj.hom] (d : ℕ) [SmoothOfRelativeDimension d X.obj.hom]
    (hline : ∀ Y : SmoothVariety k, Nonempty
      (P.holBang (pullbackSnd (toPoint lineVariety) (toPoint Y)) ≅
        P.holPush (pullbackSnd (toPoint lineVariety) (toPoint Y))))
    (hcomm : PointDualCommutes X) {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Abelian.Ext (structureModule X.obj) (structureModule X.obj) i) =
      Module.finrank k (Abelian.Ext (structureModule X.obj) (structureModule X.obj) j) := by
  obtain ⟨Φ, hbij, hnat⟩ := hasNatDuality_structureModule_of_operations P X I hline hcomm d
  have hO : holonomicComplexes X.obj ((singleFunctor _ 0).obj (structureModule X.obj)) :=
    holonomicComplexes_single isHolonomicDModule_structureModule
  exact (finrank_ext_self_eq_of_natBijective _ _ hO
    (fun n => (holonomicComplexes X.obj).le_shift n _ hO) Φ hbij hnat h).2

end LanglandsStatement

end
