/-
Oriented framed tangles form the free ribbon (∞,1)-category on one generator: proof.
-/
import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.Completion.CompleteRibbon
import Canon.HigherFusion.Ribbon.Proofs.FreeRibbonCategory
import Canon.HigherFusion.Ribbon.Statements
import Canon.Lemmas.HigherFusion.Ribbon.FreeTangles

/-!
# The free ribbon (∞,1)-category on one generator: proof

Oriented framed tangles in boxes present a ribbon (∞,1)-category, whose objects form a flag and need
not be complete.  Ribbon functors from it to a complete ribbon category are their values at the
framed point.  Completing it changes neither these functors nor the truncation, and the truncation
is the category of isotopy classes of framed tangles.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open StatementNotions.RibbonCompletion

universe v u v' u'

namespace HigherFusion

/-- **The free ribbon (∞,1)-category on one generator is that of oriented framed tangles**
(Lurie, Example 4.4.14).

Route: the source takes `n = 3` and oriented bordisms in the proof of the tangle hypothesis. What
that proof and the example cite is replaced as follows.
* The cobordism hypothesis, also with singularities (Lurie, Theorems 2.4.6 and 4.3.11), gives there
  the functor with a prescribed value at the framed point. Here tangles present a ribbon category
  (`exists_ribbonCategory_tangles`), and its functors to a complete one are their values at that
  point (`RotatedPictureExtension.TangleModel.isWeakEquivalence_evalFunctors_point`): the pictures
  into the cell of one point are framed tangles, up to equivalence, and the Yoneda lemma applies.
  Ayala and Francis argue like this too (Theorem 3.14), from a conjecture that is not needed here.
* The action of the rotations on rigid braided categories (Lurie, Remark 4.4.10 with Corollary
  2.4.10) is their graphical calculus, which each of them has
  (`nonempty_graphicalCalculus_of_isKMonoidal`). Remark 4.4.6, which the example combines with this
  action, holds by definition: a braided category is given as a triple Segal space with trivial
  cells in the two lowest degrees.
* Completion is a left adjoint (Ayala and Francis, Corollary 3.16): `exists_ribbonCompletion` and
  `isWeakEquivalence_evalFunctors_map`.
* That framed tangles form the free ordinary ribbon category (Bakalov and Kirillov) is
  `isFreeRibbonOn_strand_false`; the truncation is equivalent to their category by
  `Ribbon.Presented.isEquivalence_truncation`.

Departures: freeness is proved for the presentation first and carried to its completion. No bordism
category occurs, nor the category of correspondences between categories with adjoints
(`Cat^Adj`, Lurie, Remark 4.4.10) in which the source takes the values of its functors; so Morita
completeness (Warning 4.4.13), which its sketch assumes of the target, plays no part. -/
theorem exists_free_ribbonCategory_orientedTangles_proved :
    (∃ (C : RotatedPictureExtension) (e : C.TangleModel),
      C.IsFreeOn e.point ∧
      ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
        (_ : BraidedCategory (BraidedTruncation C.Y))
        (_ : RigidCategory (BraidedTruncation C.Y))
        (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
        Nonempty (C.FullTurnTwistComparisons θ) ∧
        IsFreeRibbonOn.{v, u} θ (C.objectClass e.point) ∧
        ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
          F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
            Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass e.point)) ∧
    IsFreeRibbonOn.{v', u'} TangleB.FT.twist ([false] : List Bool) ∧
    ∀ Y : NUpleSimplicialSpace.{0} 3, IsNFoldSegal Y → IsKMonoidal 2 0 Y →
      IsCompleteNFoldSegal ((firstDirection Y ⦋1⦌).obj (op ⦋1⦌)) → HasAdjoints Y →
      Nonempty (FramedPictureKanExtension Y) := by
  obtain ⟨C, e, hC, ⟨T, c, hc, hc', hT, hT'⟩, htrunc⟩ :=
    exists_free_ribbonCategory_tangles.{v, u}
  have hfree : ∀ E : RibbonCategory,
      IsWeakEquivalence (C.evalFunctors E.toRotatedPictureExtension e.point) := fun E =>
    hC _ E.isFixedPoint
  obtain ⟨D, η, hη, hD⟩ := exists_ribbonCompletion C hc hc' hT hT'
  exact ⟨⟨C, e, ⟨D, η, hη, isWeakEquivalence_evalFunctors_map hD hfree⟩, htrunc⟩,
    isFreeRibbonOn_strand_false,
    fun _ _ hY _ hY' => nonempty_graphicalCalculus_of_isKMonoidal hY hY'⟩

end HigherFusion
