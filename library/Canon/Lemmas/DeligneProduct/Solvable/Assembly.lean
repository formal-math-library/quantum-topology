import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.DeligneProduct.Solvable.Biproduct
import Canon.Lemmas.DeligneProduct.Solvable.CyclicallyNilpotent
import Canon.Lemmas.DeligneProduct.Solvable.Tensor
import Canon.Lemmas.DeligneProduct.Solvable.Unit
import Canon.Lemmas.Ostrik.Bridge
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.SmallModel

/-!
# A Deligne product of solvable fusion categories is solvable

* `TensorCat.isMultiplicativeDeligneProduct_deligneBimod`: for special Frobenius algebras `B`
  of `C` and `B'` of `D` whose bimodules form fusion categories, the bimodules over `T (B, B')`
  are a Deligne product of the bimodules over `B` and the bimodules over `B'`, compatibly with
  units and tensor products up to isomorphism.
* `TensorCat.IsDeligneProduct.isFusion_and_isSolvable`: a Deligne product of two solvable fusion
  categories is a solvable fusion category. Take solvable algebras `B`, `B'` of the factors
  (`TensorCat.hasSolvableAlgebra_of_isSolvable`) and a model `E'` of the product in the
  universe of bimodules; the bimodules over the image of `(B, B')` in `E'` are a fusion
  category and cyclically nilpotent
  (`TensorCat.IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct`), so the product has a
  solvable algebra and is solvable (`TensorCat.isSolvable_of_hasSolvableAlgebra`).
-/

universe w v u₁ u₂ u₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace TensorCat

section Assembly

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [HasCoequalizers D]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [HasCoequalizers E]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : E, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : C × D ⥤ E) [T.Monoidal] (B : Mon C) (B' : Mon D)

/-- Let `T : C × D ⥤ E` be a monoidal functor exhibiting a Deligne product of fusion
categories and `B`, `B'` special Frobenius algebras of `C`, `D` whose bimodules form fusion
categories. Then the bimodules over `T (B, B')` are a Deligne product of the bimodules over
`B` and the bimodules over `B'`, compatibly with the tensor products up to isomorphism. -/
theorem isMultiplicativeDeligneProduct_deligneBimod [IsFusion k C] [IsFusion k D]
    (hT : IsDeligneProduct k T) (hB : IsSpecialFrobenius B.X) (hB' : IsSpecialFrobenius B'.X)
    (hfB : IsFusion k (BimodCatB B)) (hfB' : IsFusion k (BimodCatB B')) :
    IsMultiplicativeDeligneProduct k (deligneBimod T B B') where
  hasFiniteBiproducts :=
    haveI : HasFiniteBiproducts E := hT.hasFiniteBiproducts
    Bimod.hasFiniteBiproducts (A := deligneMon T B B') (B := deligneMon T B B')
  exists_homEquiv M M' N N' := deligneBimod_exists_homEquiv T B B' hT M M' N N'
  exists_biproduct Z := deligneBimod_exists_biproduct T B B' hT hB hB' hfB hfB' Z
  unit := deligneBimod_unit T B B'
  tensor M M' N N' := deligneBimod_tensor T B B' hB hB' M M' N N'

end Assembly

end TensorCat

namespace TensorCat

/-- A Deligne product of two solvable fusion categories is
a solvable fusion category. -/
theorem IsDeligneProduct.isFusion_and_isSolvable (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] (D : Type u₁) [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (E : Type u₁) [Category.{v} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E]
    [MonoidalLinear k E] (T : C × D ⥤ E) [T.Monoidal]
    (hT : IsDeligneProduct k T) (hC : IsSolvable k C) (hD : IsSolvable k D) :
    IsFusion k E ∧ IsSolvable k E := by
  have hE : IsFusion k E := hT.isFusion
  obtain ⟨E', _, _, _, _, hfE', eE⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u₁ v} k E
  obtain ⟨_, _, _, _, _, B, hB, hfB, hcB⟩ :=
    hasSolvableAlgebra_of_isSolvable k C C (IsTensorEquivalent.refl k C) hC
  obtain ⟨_, _, _, _, _, B', hB', hfB', hcB'⟩ :=
    hasSolvableAlgebra_of_isSolvable k D D (IsTensorEquivalent.refl k D) hD
  obtain ⟨H, hHm, hH, hHe⟩ := eE.symm
  have := hT.hasFiniteBiproducts
  have : H.asEquivalence.functor.Additive := hH.additive
  have : H.asEquivalence.functor.Linear k := hH.linear
  have hT' : IsDeligneProduct k (T ⋙ H) :=
    ⟨hasFiniteBiproducts_of_equivalence H.asEquivalence, fun X X' Y Y' => by
        obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
        exact exists_homEquiv_comp_equivalence T H.asEquivalence e he,
      exists_biproduct_comp_equivalence T H.asEquivalence hT.exists_biproduct⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E')
  have := IsMultitensor.monoidalLinear (k := k) (C := E')
  have := IsMultitensor.hasCoequalizers k E'
  have := IsMultitensor.preservesColimits_tensorLeft k (C := E')
  have := IsMultitensor.preservesColimits_tensorRight k (C := E')
  have hfA := isFusion_bimodCat_deligneMon (T ⋙ H) B B' hT' hB hB' hfB hfB'
  have hmul := isMultiplicativeDeligneProduct_deligneBimod (T ⋙ H) B B' hT' hB hB' hfB hfB'
  have hcA : IsCyclicallyNilpotent k (BimodCatB (deligneMon (T ⋙ H) B B')) :=
    IsCyclicallyNilpotent.of_isMultiplicativeDeligneProduct hmul hcB hcB'
  exact ⟨hE, isSolvable_of_hasSolvableAlgebra k E E' eE.symm
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      deligneMon (T ⋙ H) B B', isSpecialFrobenius_deligneMon (T ⋙ H) B B' hB hB', hfA, hcA⟩⟩

end TensorCat
