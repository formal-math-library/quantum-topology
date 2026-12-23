/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.HolonomicStructure.Statements
import Canon.Lemmas.ClassicalLanglands.DModule.DualityHolonomicH0
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicStructureReduction

/-!
# The structure of holonomic D-modules: proof

Bernstein's inequality, the Serre property and finite length are read off in coordinate charts.
For the classification the direct image of a connection is computed in adapted coordinates, and
the extension with proper supports is its conjugate by duality, which on charts is given by the
extensions by the operators.
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory

/-- The structure of holonomic D-modules on a smooth variety: the inequality, the Serre property,
finite length, and the classification of the simple ones.

Route: the inequality, the Serre property and finite length in coordinate charts, through good
filtrations and symbols and not through involutivity
(`ClassicalLanglands.le_topologicalKrullDim_component_of_pureDimension`,
`ClassicalLanglands.isHolonomicDModule_iff_of_shortExact`,
`ClassicalLanglands.IsHolonomicDModule.hasFiniteLengthDModule`). Direct images along affine
immersions are concentrated in degree zero
(`ClassicalLanglands.isZero_homology_directImage_of_ne_zero`) and keep holonomicity: only for
connections, from Kashiwara's description in adapted coordinates and localisation at the boundary
(`ClassicalLanglands.isGeneratedAlong_pushforwardModules`,
`ClassicalLanglands.isHolonomicDModule_homology_directImage`). Duality: concentration, holonomicity,
biduality and, on charts, the extensions by the operators
(`ClassicalLanglands.isZero_homology_duality_single`,
`ClassicalLanglands.isHolonomicDModule_homology_duality`,
`ClassicalLanglands.isIso_biduality_app_single`, `ClassicalLanglands.isChartDual_homology_duality`).
In place of the adjunction for open immersions and the morphism of functors `j_! ⟶ j_*`: off the
boundary the two extensions agree by
`ClassicalLanglands.isGeneratedAlong_homology_duality_directImage` and rigidity
(`ClassicalLanglands.nonempty_iso_over_of_isGeneratedAlong`), and the map is the unique extension of
that isomorphism (`ClassicalLanglands.isExtensionPair_directImage`,
`ClassicalLanglands.IsExtensionPair.exists_isExtensionMap_isSimpleDModule_image`). Conversely a
simple module is a connection on a coordinate subspace of some chart
(`ClassicalLanglands.exists_chart_of_isSimpleDModule`,
`ClassicalLanglands.exists_isExtensionMap_iso_image_of_isSimpleDModule`). -/
theorem holonomic_structure_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom]
    [SmoothOfRelativeDimension n Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] :
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsCoherentDModule M → ¬ IsZero M →
      ∀ C ∈ irreducibleComponents (characteristicVariety M),
        (n : WithBot ℕ∞) ≤ topologicalKrullDim C) ∧
    ((∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsZero M → IsHolonomicDModule M) ∧
      ∀ S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)), S.ShortExact →
        IsCoherentDModule S.X₁ → IsCoherentDModule S.X₂ → IsCoherentDModule S.X₃ →
          (IsHolonomicDModule S.X₂ ↔ IsHolonomicDModule S.X₁ ∧ IsHolonomicDModule S.X₃)) ∧
    (∀ M : SheafOfModules.{u} (differentialOperatorSheaf Y), IsHolonomicDModule M →
      HasFiniteLengthDModule M) ∧
    (∀ (Z : Over (Spec (CommRingCat.of k))) (j : Z ⟶ Y) [Smooth Z.hom] [ConnectedSpace Z.left]
      [IsImmersion j.left] [IsAffineHom j.left]
      (L : SheafOfModules.{u} (differentialOperatorSheaf Z)),
      IsIntegrableConnection L → IsSimpleDModule L →
        let P := (exceptionalDirectImage j).obj ((singleFunctor _ 0).obj L)
        let Q := (directImage j).obj ((singleFunctor _ 0).obj L)
        (∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj P) ∧
          IsZero ((homologyFunctor _ i).obj Q)) ∧
        ∃ φ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
          IsExtensionMap j φ ∧ IsSimpleDModule (Limits.image φ) ∧
          ∀ ψ : (homologyFunctor _ 0).obj P ⟶ (homologyFunctor _ 0).obj Q,
            IsExtensionMap j ψ →
              ∃ e : (homologyFunctor _ 0).obj Q ≅ (homologyFunctor _ 0).obj Q, φ ≫ e.hom = ψ) ∧
    ∀ S : SheafOfModules.{u} (differentialOperatorSheaf Y),
      IsHolonomicDModule S → IsSimpleDModule S →
        ∃ (Z : Over (Spec (CommRingCat.of k))) (_ : Smooth Z.hom) (j : Z ⟶ Y)
          (L : SheafOfModules.{u} (differentialOperatorSheaf Z))
          (φ : (homologyFunctor _ 0).obj
              ((exceptionalDirectImage j).obj ((singleFunctor _ 0).obj L)) ⟶
            (homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L))),
          ConnectedSpace Z.left ∧ IsImmersion j.left ∧ IsAffineHom j.left ∧
          IsIntegrableConnection L ∧ IsSimpleDModule L ∧ IsExtensionMap j φ ∧
          Nonempty (S ≅ Limits.image φ) :=
  holonomic_structure_of_directImage n Y (fun _ _ _ _ hM => isHolonomicDModule_homology_duality hM)
    fun _ _ _ _ hM => isChartDual_homology_duality hM.1

end ClassicalLanglands
