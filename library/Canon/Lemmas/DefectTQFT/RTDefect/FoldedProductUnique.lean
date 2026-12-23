/-
Folded products exist and are unique up to ribbon equivalence.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique

/-!
# Folded products exist and are unique

## Main results

* `DefectTQFT.RTDefect.nonempty_foldedProduct_iff_isSplitSemisimple`: when there is one.
* `DefectTQFT.RTDefect.FoldedProduct.exists_linear_braided_equivalence`: any two are equivalent.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k]

/-- **Two linear braided categories with duals have a folded product
`DefectTQFT.RTDefect.FoldedProduct` exactly when both are semisimple, with scalar endomorphisms of
the simple objects**, and the given automorphisms of their identities are twists. -/
theorem nonempty_foldedProduct_iff_isSplitSemisimple
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
    {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [BraidedCategory D] [RightRigidCategory D]
    {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} :
    Nonempty (FoldedProduct k θ θ') ↔
      (IsSplitSemisimple k C ∧ IsTwist θ) ∧ IsSplitSemisimple k D ∧ IsTwist θ' :=
  ⟨fun ⟨P⟩ => ⟨⟨P.isSplitSemisimple_left, P.isTwist_left⟩, P.isSplitSemisimple_right,
    P.isTwist_right⟩, fun h => ⟨constructedFoldedProduct h.1.2 h.2.2 h.1.1 h.2.1⟩⟩

/-- **Any two folded products `DefectTQFT.RTDefect.FoldedProduct` of the same categories are
equivalent**, by a linear braided equivalence that respects the pairings and the twists. -/
theorem FoldedProduct.exists_linear_braided_equivalence
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] {θ' : 𝟭 D ≅ 𝟭 D} (P Q : FoldedProduct k θ θ') :
    ∃ (F : P.carrier ⥤ Q.carrier) (_ : F.Braided) (_ : F.Additive), F.Linear k ∧
      F.IsEquivalence ∧ Nonempty (P.pairing ⋙ F ≅ Q.pairing) ∧
        ∀ Z, F.map (P.twist.hom.app Z) = Q.twist.hom.app (F.obj Z) := by
  have := P.monoidalPreadditive_left
  have := P.monoidalLinear_left
  have := P.monoidalPreadditive_right
  have := P.monoidalLinear_right
  obtain ⟨F, hF, hA, hL, hE, hi, ht⟩ := @FurtherTheory.exists_braidedEquivalence_map_twist k _
    C _ _ _ _ _ _ _ D _ _ _ _ _ _ (reverseBraiding D) P.carrier _ _ _ _ _ _ Q.carrier _ _ _ _ _ _
    P.pairing _ Q.pairing _ P.isDeligneProduct P.isProdBraided Q.isDeligneProduct Q.isProdBraided
  exact ⟨F, hF, hA, hL, hE, hi, ht P.isProdTwist Q.isProdTwist⟩

end DefectTQFT.RTDefect
