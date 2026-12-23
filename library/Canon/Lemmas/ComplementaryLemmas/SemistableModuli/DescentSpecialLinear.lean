/-
The determinant line bundle on the moduli space of bundles with trivial determinant.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentLineBundle
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Semistable.FieldExtension
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.FurtherProofs.BasicBundle.FamilyLine
import Canon.Lemmas.FurtherProofs.BundlePicard.Picard

/-!
# The determinant line bundle for bundles with trivial determinant

The coroots of the special linear group generate the cocharacters of its torus, so two bundles with
trivial determinant are members of a family over the affine line. Hence the determinant line bundle
descends to the moduli space of semistable bundles with trivial determinant.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_cellDatum_specialLinear`: the big cell.
* `ComplementaryLemmas.SemistableModuli.exists_specialLinear`: the line bundle.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry HopfAlgebra SpecialLinearFunctions
open BundleQuotient ClassicalLanglands StatementNotions StackVerlinde.Bridge
open AlgebraicGeometry.Scheme.Modules (structureModule)

namespace ComplementaryLemmas.SemistableModuli

/-- **The big cell of the special linear group.** The coroots generate the cocharacters. -/
theorem exists_cellDatum_specialLinear (n : ℕ) : ∃ (ι X : Type) (_ : AddCommGroup X)
    (_ : Module.Finite ℤ X) (D : CellDatum ℂ (SpecialLinearFunctions ℂ (n + 1)) ι X (X →+ ℤ)),
    Submodule.span ℤ (Set.range D.P.coroot) = ⊤ := by
  obtain ⟨hG, _, X, _, _, _, P, -, -, hP, -⟩ := MainEquivalence.exists_isTypeA_specialLinear ℂ n
  obtain ⟨ι, _, D, b, -, -, -, -, -, hev, -, -, -, hb, hpos⟩ := P.toBorelTorus.exists_cellDatum hG
  refine ⟨ι, X, inferInstance, inferInstance, D, top_unique fun y _ ↦ ?_⟩
  have h : AddSubgroup.closure P.toBorelTorus.positiveCoroots ≤
      (Submodule.span ℤ (Set.range D.P.coroot)).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (BorelTorus.positiveCoroots_eq hev hb hpos ▸
      (Set.image_subset_range _ _).trans Submodule.subset_span)
  exact h (hP ▸ AddSubgroup.mem_top y)

/-- The coefficients of a comodule in a new numbering of the standard basis. -/
theorem coeff_reindex {k A : Type*} [Field k] [CommRing A] [HopfAlgebra k A] {d d' : ℕ}
    {c : Fin d → Fin d → A} (hc : FDComod.IsComatrix (k := k) c) (f : Fin d ≃ Fin d')
    (i j : Fin d) : FDComod.coeff (FDComod.ofMatrix c hc) ((Pi.basisFun k (Fin d)).reindex f)
      (f i) (f j) = c i j := by
  rw [FDComod.coeff, Module.Basis.reindex_apply, f.symm_apply_apply, Pi.basisFun_apply,
    FDComod.ofMatrix_coact_single, map_sum, Finset.sum_eq_single i]
  · rw [FDComod.coordTensor_tmul]
    simp
  · intro l _ hl
    rw [FDComod.coordTensor_tmul]
    simp [hl.symm]
  · simp

/-- **The determinant line bundle** on the moduli space of semistable bundles with trivial
determinant, if the dual of the standard representation is a block of a representation that cuts out
the charts. -/
theorem exists_specialLinear (X : Over (Spec (.of ℂ))) [IsSmoothProjectiveCurve X.hom] {n : ℕ}
    {V : BlockRepresentation ℂ (SpecialLinearFunctions ℂ (n + 1))} (hV : V.IsIrreducible) {b : ℕ}
    (f : Fin (n + 1) ≃ Fin (Fintype.card {i // V.block i = b}))
    (hf : ∀ i l, antipode ℂ (entry ℂ (n + 1) l i) = V.blockCoeff b (f i) (f l))
    (h : FDComod.IsComatrix (k := ℂ) (entry ℂ (n + 1))) :
    ∃ (c : Cocone (ObjectProperty.ι (Bun.IsSemistable (C := X)
        (H := SpecialLinearFunctions ℂ (n + 1))) ⋙ Bun.toBase)) (L : c.pt.left.Modules),
      IsModuliSpace c ∧ L.IsInvertible ∧
        Nonempty ((StackModule.ofScheme c.ι.app (Cocone.w c) L).tensor
          ((Bun.detCohomologyModule (FDComod.ofMatrix _ h) (structureModule X.left)).pullback
            (ObjectProperty.ι Bun.IsSemistable)) ≅
              StackModule.const _ (structureModule (Spec (.of ℂ)))) := by
  obtain ⟨hG, _, -⟩ := MainEquivalence.exists_isTypeA_specialLinear ℂ n
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 1))) :=
    ComplexAlgebraicGroup.SpecialLinearLie.isKilling
  have : Algebra.FinitePresentation ℂ (SpecialLinearFunctions ℂ (n + 1)) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨ι, Y, _, _, D, hD⟩ := exists_cellDatum_specialLinear n
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨C, E, -⟩ := exists_twoChartCover_disc ht
  rw [Bun.isSemistable_eq_hasSemistableAdjoint hG]
  refine exists_determinant C hG (D.exists_family_line E hD) hV
    ((Pi.basisFun ℂ (Fin (n + 1))).reindex f) (fun i l ↦ ?_) ?_
  · obtain ⟨i, rfl⟩ := f.surjective i
    obtain ⟨l, rfl⟩ := f.surjective l
    rw [coeff_reindex, hf]
  · rw [← Matrix.det_submatrix_equiv_self f]
    exact (congrArg Matrix.det (Matrix.ext fun i j ↦ coeff_reindex h f i j)).trans
      (det_generic ℂ (n + 1))

end ComplementaryLemmas.SemistableModuli
