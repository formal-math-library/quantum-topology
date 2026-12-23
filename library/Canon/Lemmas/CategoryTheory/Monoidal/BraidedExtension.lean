/-
Braided functors factor through a braided equivalence.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorPrecomp

/-!
# Extension along a braided equivalence

If a braided functor `G : 𝒜 ⥤ ℬ` is an equivalence of categories, then every braided functor out of
`𝒜` is one out of `ℬ` composed with `G`, up to a monoidal natural isomorphism.

## Main results

* `CategoryTheory.Functor.exists_braided_comp_iso`
-/

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [BraidedCategory 𝒜]
  {ℬ : Type u₂} [Category.{v₂} ℬ] [MonoidalCategory ℬ] [BraidedCategory ℬ]
  {𝒞 : Type u₃} [Category.{v₃} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- **Braided functors extend along a braided equivalence.** For a braided equivalence `G : 𝒜 ⥤ ℬ`
every braided functor `Z'` out of `𝒜` is isomorphic to `G ⋙ Z` for a braided functor `Z` out of
`ℬ`, by a monoidal natural isomorphism. -/
theorem exists_braided_comp_iso (G : 𝒜 ⥤ ℬ) [G.Braided] [G.IsEquivalence] (Z' : 𝒜 ⥤ 𝒞)
    [Z'.Braided] :
    ∃ (Z : ℬ ⥤ 𝒞) (_ : Z.Braided) (e : G ⋙ Z ≅ Z'), NatTrans.IsMonoidal e.hom := by
  have := BraidedFunctor.isEquivalence_precomp 𝒞 G
  let e := (BraidedFunctor.precomp 𝒞 G).objObjPreimageIso { toFunctor := Z' }
  exact ⟨_, inferInstance, ⟨e.hom.hom, e.inv.hom, congrArg (·.hom) e.hom_inv_id,
    congrArg (·.hom) e.inv_hom_id⟩, e.hom.isMonoidal⟩

end CategoryTheory.Functor
