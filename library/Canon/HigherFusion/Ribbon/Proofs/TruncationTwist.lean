import Canon.HigherFusion.Ribbon.Proofs.FreeRibbonCategory
import Canon.Lemmas.HigherFusion.Ribbon.TwistOrientation

/-!
# A truncation whose twist is not trivial

In the ribbon (∞,1)-category presented by oriented framed tangles the twist of the full turn is
the full turn of a framed strand: it is balanced with the braiding of the truncation, commutes
with duals, is not trivial, and its inverse is not balanced.

## Main results

* `HigherFusion.exists_truncationComparisons_twist`
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace HigherFusion

/-- **A ribbon (∞,1)-category with a twist that is not trivial**: the twist that the full turn
induces on its truncation is a ribbon structure, and neither its fourth power is trivial nor is
its inverse balanced with the braiding. -/
theorem exists_truncationComparisons_twist :
    ∃ (C : RotatedPictureExtension) (_ : MonoidalCategory (BraidedTruncation C.Y))
      (_ : BraidedCategory (BraidedTruncation C.Y))
      (_ : RigidCategory (BraidedTruncation C.Y))
      (θ : 𝟭 (BraidedTruncation C.Y) ≅ 𝟭 (BraidedTruncation C.Y)),
      Nonempty (C.FullTurnTwistComparisons θ) ∧ TensorCat.IsRibbon θ ∧
        (∃ p, θ.hom.app p ≠ 𝟙 p) ∧ ¬ TensorCat.IsTwist θ.symm := by
  obtain ⟨C, e, -, -, m, b, r, θ, hc, -, F, _, _, hF, -⟩ := exists_free_ribbonCategory_tangles.{0, 0}
  refine ⟨C, m, b, r, θ, hc, hF.2.1, ⟨F.obj (TangleB.FT.of [true]), fun h => ?_⟩, ?_⟩
  · refine twist_app_fourth_ne_id ?_
    have h' : TangleB.FT.twist.hom.app (TangleB.FT.of [true]) = 𝟙 (TangleB.FT.of [true]) :=
      F.map_injective ((hF.2.2 _).trans (h.trans (F.map_id _).symm))
    simp [h']
  · refine hF.2.1.not_isTwist_symm (F.obj (TangleB.FT.of [true])) fun h => ?_
    refine twist_app_fourth_ne_id (F.map_injective ?_)
    rw [F.map_comp, F.map_comp, F.map_comp, hF.2.2]
    exact h.trans (F.map_id _).symm

end HigherFusion

end
