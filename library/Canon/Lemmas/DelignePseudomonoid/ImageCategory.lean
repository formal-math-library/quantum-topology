/-
The balanced category that a symmetric monoidal homomorphism gives to a balanced pseudomonoid.
-/
import Canon.Lemmas.Bicategory.BalancedImage
import Canon.Lemmas.DelignePseudomonoid.BraidedEquivalences
import Canon.Lemmas.TensorCat.Equivalence.Ribbon

/-!
# The balanced category of the image of a balanced pseudomonoid

Let `Z` be a symmetric monoidal homomorphism to `LinCat^ss_k`, for instance a field theory, and `P`
a balanced pseudomonoid with carrier `A`, for instance the circle.  The images of the cells of `P`
make a balanced braided monoidal category of `Z A`, and the balanced categories of the image of `P`,
which are defined without this structure, are the categories that are equivalent to it.

## Main results

* `DeligneSymMonBicat.exists_forall_isBalancedCategoryOfImage_iff`: this.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u} k) {M : SymMonBicat.{w₁, v₁, u₁}}

/-- **The balanced category of the image.**  The images under `Z` of the multiplication, the unit
and the 2-cells of a balanced pseudomonoid `P` with carrier `A` make a balanced braided monoidal
category of `Z A`, and a category `C` with `θ` is the balanced category of the image exactly when a
`k`-linear braided monoidal equivalence from `C` to `Z A` preserves the twists. -/
theorem exists_forall_isBalancedCategoryOfImage_iff
    (Z : SymmetricMonoidalHomomorphism M V.toSymMonBicat) (P : BalancedPseudomonoid M) :
    ∃ (_ : MonoidalCategory (V.imageObj Z P.carrier).carrier)
      (_ : BraidedCategory (V.imageObj Z P.carrier).carrier)
      (t : 𝟭 (V.imageObj Z P.carrier).carrier ≅ 𝟭 (V.imageObj Z P.carrier).carrier),
      V.IsBraidedEquivalenceOfImage Z P
        (CategoryTheory.Equivalence.refl (C := (V.imageObj Z P.carrier).carrier)) ∧
      (∀ X, t.app X = appIso (C := V.imageObj Z P.carrier) (D := V.imageObj Z P.carrier)
        (Z.mapTwist P.twist) X) ∧ TensorCat.IsTwist t ∧
      ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C), V.IsBalancedCategoryOfImage Z P C θ ↔
          ∃ E : C ≌ (V.imageObj Z P.carrier).carrier, E.functor.Additive ∧ E.functor.Linear k ∧
            ∃ _ : E.functor.Braided, TensorCat.PreservesTwist E.functor θ t := by
  let Q := Z.mapBalanced P
  let s : 𝟙 (V.imageObj Z P.carrier) ≅ 𝟙 (V.imageObj Z P.carrier) := Z.mapTwist P.twist
  obtain ⟨_, _, hs, h⟩ := V.exists_isBraidedEquivalenceOf_refl (A := V.imageObj Z P.carrier)
    Q.pentagon Q.triangle Q.hexagon Q.hexagon'
  have ht : TensorCat.IsTwist (NatIso.ofComponents (F := 𝟭 (V.imageObj Z P.carrier).carrier)
      (G := 𝟭 (V.imageObj Z P.carrier).carrier) (fun x => appIso s x)
      (fun f => NatTrans.naturality s.hom f)) := hs s Q.balance
  refine ⟨_, _, _, h, fun X => Iso.ext rfl, ht, fun C _ _ _ _ _ θ => ⟨?_, ?_⟩⟩
  · rintro ⟨-, E, h₁, h₂, hE, hθ⟩
    obtain ⟨b⟩ := BordismPresentation.Classification.nonempty_braided_functor V h hE
    exact ⟨E, h₁, h₂, b, hθ⟩
  · rintro ⟨E, h₁, h₂, b, hθ⟩
    exact ⟨TensorCat.IsTwist.of_preservesTwist E.functor hθ ht, E, h₁, h₂,
      V.isBraidedEquivalenceOf_of_braided E h, hθ⟩

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
