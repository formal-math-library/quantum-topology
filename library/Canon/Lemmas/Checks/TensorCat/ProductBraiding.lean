/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.WittRelation.ProductExtension
import Canon.TensorCat.ProdBraided

/-!
# The direct product braiding of a product of linear categories

The product `K ⊠ L` of two braided linear categories is the completion under direct sums of their
linear product.  Its braiding is the one for which the functor `K × L ⥤ K ⊠ L` is braided for the
direct product braiding, in the sense of `TensorCat.IsProdBraided`, and a monoidal functor out of
`K ⊠ L` is braided as soon as its restriction to `K × L` is (Müger, *From subfactors to categories
and topology II*, proof of Proposition 7.7).

## Main results

* `Checks.braided_of_isProdBraided_comp`: functors out of `K ⊠ L`.
* `Checks.braiding_eq_of_isProdBraided`: the braiding of `K ⊠ L` is unique.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat

universe w v v' u₁ u₂ u₃ u₄

namespace Checks

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {T : C × D ⥤ E} [T.Monoidal]

include k in
/-- Let `T : C × D ⥤ E` exhibit `E` as the product `C ⊠ D`, and let it be braided for the direct
product braiding.  Then a monoidal functor out of `E` is braided as soon as its composite with `T`
is braided for the direct product braiding. -/
theorem braided_of_isProdBraided_comp [BraidedCategory E] {A : Type u₄} [Category.{v'} A]
    [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A]
    (hT : IsDeligneProduct k T) (hb : IsProdBraided T) (F : E ⥤ A) [F.Monoidal] [F.Additive]
    (hF : IsProdBraided (T ⋙ F)) (Z W : E) :
    μ F Z W ≫ F.map (β_ Z W).hom = (β_ (F.obj Z) (F.obj W)).hom ≫ μ F W Z := by
  let α₁ (W : E) : F ⋙ tensorRight (F.obj W) ⟶ tensorLeft W ⋙ F :=
    { app := fun Z => μ F Z W ≫ F.map (β_ Z W).hom
      naturality := fun Z Z' g => by
        change F.map g ▷ F.obj W ≫ μ F Z' W ≫ _ = (μ F Z W ≫ _) ≫ F.map (W ◁ g)
        rw [μ_natural_left_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
          BraidedCategory.braiding_naturality_left] }
  let β₁ (W : E) : F ⋙ tensorRight (F.obj W) ⟶ tensorLeft W ⋙ F :=
    { app := fun Z => (β_ (F.obj Z) (F.obj W)).hom ≫ μ F W Z }
  let α₂ (Z : E) : F ⋙ tensorLeft (F.obj Z) ⟶ tensorRight Z ⋙ F :=
    { app := fun W => μ F Z W ≫ F.map (β_ Z W).hom
      naturality := fun W W' g => by
        change F.obj Z ◁ F.map g ≫ μ F Z W' ≫ _ = (μ F Z W ≫ _) ≫ F.map (g ▷ Z)
        rw [μ_natural_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
          BraidedCategory.braiding_naturality_right] }
  let β₂ (Z : E) : F ⋙ tensorLeft (F.obj Z) ⟶ tensorRight Z ⋙ F :=
    { app := fun W => (β_ (F.obj Z) (F.obj W)).hom ≫ μ F W Z }
  have h : ∀ p q, (α₁ (T.obj q)).app (T.obj p) = (β₁ (T.obj q)).app (T.obj p) := fun p q => by
    have h₁ := hb p.1 q.1 p.2 q.2
    have h₂ := hF p.1 q.1 p.2 q.2
    rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc, Functor.comp_map,
      ← F.map_comp, h₁, F.map_comp, ← Category.assoc, ← Category.assoc] at h₂
    exact (cancel_mono _).1 h₂
  have h' : α₂ Z = β₂ Z := hT.app_ext _ _ fun q =>
    NatTrans.congr_app (hT.app_ext _ _ (θ := α₁ (T.obj q)) (θ' := β₁ (T.obj q)) fun p => h p q) Z
  exact NatTrans.congr_app h' W

include k in
/-- There is at most one braiding of `C ⊠ D` for which the functor `C × D ⥤ C ⊠ D` is braided for
the direct product braiding. -/
theorem braiding_eq_of_isProdBraided [MonoidalPreadditive E] (hT : IsDeligneProduct k T)
    {b b' : BraidedCategory E} (h : @IsProdBraided C _ _ _ D _ _ _ E _ _ b T _)
    (h' : @IsProdBraided C _ _ _ D _ _ _ E _ _ b' T _) : b = b' := by
  have key : ∀ Z W : E, b.braiding Z W = b'.braiding Z W := fun Z W => Iso.ext <| by
    have := @braided_of_isProdBraided_comp k _ C _ _ _ _ _ D _ _ _ _ _ E _ _ _ _ T _ b E _ _ _ _ b'
      hT h (𝟭 E) _ _ (fun X X' Y Y' => by simpa using h' X X' Y Y') Z W
    simpa using this
  cases b
  cases b'
  congr
  exact funext₂ key

end Checks
