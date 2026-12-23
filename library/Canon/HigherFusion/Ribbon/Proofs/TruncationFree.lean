import Canon.HigherFusion.Ribbon.Functors
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.AlongComparisons
import Canon.Lemmas.HigherFusion.Ribbon.FreeTangles
import Canon.Lemmas.HigherFusion.Ribbon.FreeTransport
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator
import Canon.Tangle.FramedRibbon

/-!
# The truncation as the category of framed tangles

A functor from the truncation of a ribbon (∞,1)-category to the category of framed tangles that
is an equivalence, carries comparisons of the two products, turns the full turn into the twist
and sends a value on the cell of one point to the upward strand, makes the truncation the free
ribbon category on that value.

## Main results

* `HigherFusion.exists_truncation_isFreeRibbonOn`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

universe v u

noncomputable section

namespace HigherFusion

/-- **The truncation is the free ribbon category**, when it is read as framed tangles. -/
theorem exists_truncation_isFreeRibbonOn (C : RotatedPictureExtension)
    (G : BraidedTruncation C.Y ⥤ TangleB.FT) [G.IsEquivalence] (A : AlongComparisons G)
    (hθ : ∀ a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌,
      G.map (C.endHom a 0) ≫ TangleB.FT.twist.hom.app (G.obj (C.objectClass a)) =
        G.map (C.endHom a 1))
    (a : (C.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌)
    (ha : G.obj (C.objectClass a) ≅ TangleB.FT.of [false]) :
    ∃ (_ : MonoidalCategory (BraidedTruncation C.Y))
      (_ : BraidedCategory (BraidedTruncation C.Y))
      (_ : RigidCategory (BraidedTruncation C.Y))
      (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
      Nonempty (C.FullTurnTwistComparisons θ) ∧
      IsFreeRibbonOn.{v, u} θ (C.objectClass a) ∧
      ∃ (F : TangleB.FT ⥤ BraidedTruncation C.Y) (_ : F.Braided),
        F.IsEquivalence ∧ TensorCat.IsRibbonFunctor F TangleB.FT.twist θ ∧
          Nonempty (F.obj ([false] : List Bool) ≅ C.objectClass a) := by
  obtain ⟨m, b, r, θ, _, F, _, hF, hθ', hG, hFθ, ⟨c⟩⟩ :=
    exists_ribbon_transport TangleB.FT.twist TangleB.FT.isRibbon_twist G
  obtain ⟨B⟩ := A.nonempty_comparisons (A.isAssociator_stackIso C.isPresentation.1
    C.isPresentation.2.1)
  let i : F.obj (TangleB.FT.of [false]) ≅ C.objectClass a :=
    G.preimageIso (c.app _ ≪≫ ha.symm)
  refine ⟨m, b, r, θ, ⟨⟨B, fun x => G.map_injective ?_⟩⟩, ?_, F, inferInstance, hF,
    ⟨TangleB.FT.isRibbon_twist, hθ', hFθ⟩, ⟨i⟩⟩
  · rw [Functor.map_comp]
    exact (congrArg (G.map (C.endHom x 0) ≫ ·) (hG _)).trans (hθ x)
  · exact isFreeRibbonOn_strand_false.of_equivalence F hFθ i

end HigherFusion

end
