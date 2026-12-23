import Canon.Lemmas.ModularExtension.Mext.EquivalenceFormal
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# The tensor product of pairs with one image does not depend on choices

The tensor product of the strict fibre product of two symmetric monoidal functors is a chosen pair
over the componentwise product.  Every other choice gives the same monoidal category: the identity
functor is monoidal from the one to the other, in the only way that the inclusion into the pseudo
fibre product allows.
-/

open CategoryTheory MonoidalCategory

open FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

universe u v

namespace Checks.StrictFibreProduct

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [MonoidalCategory A]
  [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B] [MonoidalCategory C]
  [SymmetricCategory C] (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided] [IsIsofibration G]

attribute [local instance] pullbackMonoidal toPseudoMonoidal

/-- For every monoidal structure on the pairs for which the inclusion into the triples is monoidal,
the identity functor to the chosen structure is monoidal, and its isomorphisms become those of the
inclusions. -/
theorem exists_identity_monoidal (M : MonoidalCategory (StrictPullback F G))
    (T : @Functor.Monoidal _ _ M _ _ _ (StrictPullback.toPseudo F G)) :
    ∃ K : @Functor.Monoidal _ _ M _ _ (strictMonoidal F G) (𝟭 (StrictPullback F G)),
      ∀ x y : StrictPullback F G,
        (StrictPullback.toPseudo F G).map
            (@Functor.LaxMonoidal.μ _ _ M _ _ (strictMonoidal F G) _ K.toLaxMonoidal x y) =
          @Functor.OplaxMonoidal.δ _ _ (strictMonoidal F G) _ _ _ (StrictPullback.toPseudo F G)
              (toPseudoMonoidal F G).toOplaxMonoidal x y ≫
            @Functor.LaxMonoidal.μ _ _ M _ _ _ _ T.toLaxMonoidal x y :=
  letI T' : @Functor.Monoidal _ _ M _ _ _
    (𝟭 (StrictPullback F G) ⋙ StrictPullback.toPseudo F G) := T
  ⟨@Functor.CoreMonoidal.toMonoidal _ _ M _ _ (strictMonoidal F G) _
    (@TensorCat.FormalEquivalence.coreMonoidalOfComp _ _ _ _ _ _ M (strictMonoidal F G) _
      (𝟭 _) _ _ (StrictPullback.fullyFaithfulToPseudo F G) T'), fun x y =>
    @TensorCat.FormalEquivalence.map_μIsoOfComp_hom _ _ _ _ _ _ M (strictMonoidal F G) _
      (𝟭 _) _ _ (StrictPullback.fullyFaithfulToPseudo F G) T' x y⟩

end Checks.StrictFibreProduct
