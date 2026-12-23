/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SixOperations.Statements
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.BaseChange.Maps
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Complexes

/-!
# The six operations on holonomic D-modules: proof

Every map is its graph, a closed immersion, followed by a projection.  The operations keep
holonomicity along both, duality commutes with both, and the adjunctions, base change and the
comparison of the two direct images along proper maps follow formally.
-/

universe w u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry ProperComparison

/-- The six operations on holonomic complexes: preservation, biduality, the adjunctions, the
comparison for proper maps and base change.

Route: direct images keep holonomicity chart by chart on the source
(`LanglandsSatake.holonomicComplexes_directImage`), by the growth of the modules there
(`ClassicalLanglands.hasCharDimLE_homology_chartTensor`), where the book reduces to modules over
Weyl algebras; inverse images along the graph and the projection
(`LanglandsSatake.holonomicComplexes_shriekPullback`, by Kashiwara's equivalence
`ClassicalLanglands.essImage_embeddingImage_of_isHolonomicDModule` in the closed case), the dual by
concentration on modules (`ClassicalLanglands.holonomicComplexes_duality`), and the tensor product
by stalks along the diagonal (`SatakeTheory.SixOperations.holonomicComplexes_derivedTensorProduct`).
Route: biduality holds for bounded complexes with coherent cohomology
(`ClassicalLanglands.isIso_biduality_app`).
Route: adjunctions along closed immersions (`LanglandsSatake.exists_closedAdjunction`) and smooth
maps (`ClassicalLanglands.SixOperations.nonempty_inverseImage_adjunction_directImage`), glued along
the graph (`ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_adjunctions`).
Duality commutes with the direct image along closed immersions
(`LanglandsSatake.nonempty_holDual_comp_holPush_iso_of_isClosedImmersion`), which stands in for the
proper case.
Route: for proper `f` the isomorphism `f_! ≅ f_*` is not shown to be the canonical one: some
transformation `f_! ⟶ f_*` is invertible at points
(`ClassicalLanglands.ProperComparison.Operations.exists_comparison`), and it is invertible by the
case of the projective line, Chow's lemma and dévissage on the support
(`ClassicalLanglands.ProperComparison.Operations.nonempty_bangIsoPush_of_isProper`).
Route: a base-change map exists for every cartesian square
(`SatakeTheory.BaseChange.exists_isBaseChangeMap`), and every one is invertible, whatever adjunctions
and comparison isomorphisms it is made of (`SatakeTheory.BaseChange.isIso_of_isBaseChangeMap`): its
mates along the closed immersion
(`ClassicalLanglands.ProperComparison.HolonomicPreservation.isIso_holMate`) and along the projection
(`SatakeTheory.BaseChange.isIso_mate`) are. -/
theorem holonomic_six_operations_proved {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] :
    (∀ (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom],
        (∀ M, holonomicComplexes Y M → holonomicComplexes Y ((duality Y).obj (.op M))) ∧
        (∀ M N, holonomicComplexes Y M → holonomicComplexes Y N →
          holonomicComplexes Y ((derivedTensorProduct Y).obj (M, N))) ∧
        Nonempty ((holonomicComplexes Y).ι ⋙ (duality Y).rightOp ⋙ duality Y ≅
          (holonomicComplexes Y).ι)) ∧
    (∀ (Y Y' : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      (f : Y ⟶ Y'),
        (∃ (hpush : ∀ M, holonomicComplexes Y M → holonomicComplexes Y' ((directImage f).obj M))
          (hpull : ∀ N, holonomicComplexes Y' N → holonomicComplexes Y ((shriekPullback f).obj N))
          (hbang : ∀ M, holonomicComplexes Y M →
            holonomicComplexes Y' ((exceptionalDirectImage f).obj M))
          (hstar : ∀ N, holonomicComplexes Y' N →
            holonomicComplexes Y ((starPullback f).obj N)),
          Nonempty ((holonomicComplexes Y').lift
                ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f)
                (fun M => hbang M.obj M.property) ⊣
              (holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ shriekPullback f)
                (fun N => hpull N.obj N.property)) ∧
          Nonempty ((holonomicComplexes Y).lift ((holonomicComplexes Y').ι ⋙ starPullback f)
                (fun N => hstar N.obj N.property) ⊣
              (holonomicComplexes Y').lift ((holonomicComplexes Y).ι ⋙ directImage f)
                (fun M => hpush M.obj M.property))) ∧
        (IsProper f.left → Nonempty ((holonomicComplexes Y).ι ⋙ exceptionalDirectImage f ≅
          (holonomicComplexes Y).ι ⋙ directImage f))) ∧
    ∀ (Y Y' Y'' Z : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsSeparated Y.hom]
      [QuasiCompact Y.hom] [Smooth Y'.hom] [IsSeparated Y'.hom] [QuasiCompact Y'.hom]
      [Smooth Y''.hom] [IsSeparated Y''.hom] [QuasiCompact Y''.hom]
      [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
      (g' : Z ⟶ Y) (f' : Z ⟶ Y'') (f : Y ⟶ Y') (g : Y'' ⟶ Y'),
        IsPullback g'.left f'.left f.left g.left →
          (∃ e : (holonomicComplexes Y).ι ⋙ directImage f ⋙ shriekPullback g ⟶
              (holonomicComplexes Y).ι ⋙ shriekPullback g' ⋙ directImage f',
              IsBaseChangeMap g' f' f g e) ∧
            ∀ e, IsBaseChangeMap g' f' f g e → IsIso e := by
  have P := LanglandsSatake.holonomicPreservation.{w} (k := k)
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs P
  refine ⟨fun Y _ _ _ => ?_, fun Y Y' _ _ _ _ _ _ f => ?_, ?_⟩
  · exact ⟨(P.nonempty_duality_iso Y).1,
      SatakeTheory.SixOperations.holonomicComplexes_derivedTensorProduct Y,
      (P.nonempty_duality_iso Y).2⟩
  · exact ⟨I.exists_preservation_adjunctions f, fun _ =>
      I.nonempty_exceptional_iso_of_projectionDual (fun U V => P.nonempty_projectionDual U V
        LanglandsSatake.nonempty_holDual_derivedInverseImage_iso) f⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g' f' f g h =>
      ⟨SatakeTheory.BaseChange.exists_isBaseChangeMap I g' f' f g h,
        fun _ => SatakeTheory.BaseChange.isIso_of_isBaseChangeMap I⟩

end ClassicalLanglands
