/-
A monoidal bimodule structure, as a functor on the Deligne product, is the same as a pair of
functors on the two factors.
-/
import Canon.CategoryTheory.Monoidal.Braided.ReverseCategory
import Canon.FurtherNotions.MonoidalBimodule.Restriction

/-!
# Monoidal bimodules are pairs of functors on the two factors
-/

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal TensorCat
  FurtherTheory

universe w v

/-- **Monoidal bimodules are pairs of functors.** Let `C` and `D` be finite braided monoidal
categories over the field `k`, let `M` be a finite monoidal category, and write `C^flp` for the
reverse of `C`, the same monoidal category with the reversed braiding.

* The Drinfeld centre `Z(M)` has finite colimits, and they are computed in `M`.
* The Deligne product `C^flp ⊠ D`, with the componentwise tensor product and braiding, exists and is
  a finite monoidal category.
* Restriction to the two factors is an equivalence from the groupoid of the `k`-linear right exact
  braided functors `C^flp ⊠ D ⥤ Z(M)` to the groupoid of the pairs `(T, S)` of such functors
  `T : C^flp ⥤ Z(M)` and `S : D ⥤ Z(M)` whose values centralise each other.
* An inverse sends `(T, S)` to an extension of the functor `(a, b) ↦ T a ⊗ S b`. That functor is
  right exact and `k`-linear in each variable and braided for the componentwise braiding, with the
  monoidal structure that interchanges the middle factors by the half-braiding of `S b` at `T a'`.
* The extension is unique up to a unique isomorphism: every isomorphism between the restrictions to
  `C × D` of two right exact `k`-linear functors on `C^flp ⊠ D` extends in exactly one way, and to a
  monoidal isomorphism if it is monoidal and the functors are braided.

Catalogue: qt-thm-w-std-bridge-3-5-monoidal-bimodule
First proved or stated (we believe): Standard. -/
theorem restriction_isEquivalence {k : Type w} [Field k]
    (C : Type (v + 1)) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFiniteMonoidal k C]
    (D : Type (v + 1)) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [IsFiniteMonoidal k D]
    (M : LinearMonoidalCat.{w, v, v + 1} k) [IsFiniteMonoidal k M] :
    (HasFiniteColimits (DrinfeldCenter M) ∧ PreservesFiniteColimits (DrinfeldCenter.forget M) ∧
      ReflectsFiniteColimits (DrinfeldCenter.forget M)) ∧
    (∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : C × D ⥤ E) (_ : K.Monoidal),
      IsFiniteMonoidal k E ∧ IsDeligneTensorProduct k (Functor.curry.obj K) ∧
        (letI := reverseBraidedCategory C; IsProdBraided K)) ∧
    ∀ (E : Type (v + 1)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [BraidedCategory E] (K : C × D ⥤ E) [K.Monoidal]
      (hK : IsDeligneTensorProduct k (Functor.curry.obj K))
      (bK : letI := reverseBraidedCategory C; IsProdBraided K)
      (hE : IsRightExactBilinear k (curriedTensor E)),
      (restriction hK bK hE M).IsEquivalence ∧
      (∃ extension : BimodulePair k C D M ⥤ BimoduleStructure hK bK hE M,
        Nonempty (restriction hK bK hE M ⋙ extension ≅ 𝟭 _) ∧
        Nonempty (extension ⋙ restriction hK bK hE M ≅ 𝟭 _) ∧
        ∀ (S : MonoidalRightModule k D M)
          (T : FurtherTheory.MonoidalBimodule C (braiding := ‹BraidedCategory C›) S),
          (letI := reverseBraidedCategory C
          IsRightExactBilinear k
              (Functor.curry.obj (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M))) ∧
            IsProdBraided (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)) ∧
            ∀ (a a' : C) (b b' : D),
              μ (T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)) (a, b) (a', b') =
                tensorμ (T.functor.obj a) (S.functor.obj b) (T.functor.obj a')
                    (S.functor.obj b') ≫ (μ T.functor a a' ⊗ₘ μ S.functor b b')) ∧
          ∃ i : K ⋙ (extension.obj ⟨S, T⟩).functor ≅
              (letI := reverseBraidedCategory C
              T.functor.prod S.functor ⋙ tensor (DrinfeldCenter M)),
            NatTrans.IsMonoidal i.hom) ∧
      (∀ (φ ψ : BimoduleStructure hK bK hE M) (j : K ⋙ φ.functor ≅ K ⋙ ψ.functor),
        NatTrans.IsMonoidal j.hom → ∃! α : φ ⟶ ψ, Functor.isoWhiskerLeft K α.1 = j) ∧
      ∀ (Φ Ψ : E ⥤ DrinfeldCenter M) (j : K ⋙ Φ ≅ K ⋙ Ψ), IsRightExactLinear k Φ →
        IsRightExactLinear k Ψ → ∃! α : Φ ≅ Ψ, Functor.isoWhiskerLeft K α = j := sorry

end ComparisonTheorems.MonoidalBimodule
