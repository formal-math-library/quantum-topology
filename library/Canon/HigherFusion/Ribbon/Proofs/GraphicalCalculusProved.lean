import Canon.HigherFusion.Ribbon.Proofs.BeadCalculus
import Canon.HigherFusion.Ribbon.Proofs.OrdinaryFromTurn
import Canon.HigherFusion.Ribbon.Proofs.RecoveredRibbon
import Canon.HigherFusion.Ribbon.Statements

/-!
# Rigid braided categories carry the graphical calculus

Every 2-monoidal complete triple Segal space with adjoints has the graphical calculus, and every
ordinary ribbon category is the truncation of a complete ribbon (∞,1)-category.

## Main results

* `HigherFusion.graphicalCalculus_and_ordinary_ribbonCategories_proved`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- **Rigid braided categories carry the graphical calculus, and ordinary ribbon categories are
complete ribbon (∞,1)-categories.**

Route: the sources give no proof to follow: Lurie asserts the conclusion in Example 4.4.14 from
Remarks 4.4.6 and 4.4.10, and Ayala–Francis assume the calculus as Conjecture 2.35.  Departure:
neither the action of `O(3)` nor the cobordism and tangle hypotheses are used.  The calculus is
proved one standard cell at a time on tangles with beads in the gaps
(`HigherFusion.hasCalculusAt_of_isKMonoidal`, from `HigherFusion.hasCalculusAt_of_standard` and
`HigherFusion.Bead.isWeakEquivalence_precomp_inter_uprightSub`), glued by
`HigherFusion.exists_framedExtension_of_cells`.  A ribbon category `E` gives the sections of grids
on pictures over its double delooping, 2-monoidal up to levelwise weak equivalences
(`HigherFusion.isKMonoidal_gridDelooping`, `HigherFusion.hasAdjoints_gridDelooping`,
`HigherCat.exists_isKMonoidal_of_isHybrid`), on which the turn lifts by `θ`
(`HigherFusion.hasLoopLift_turnForward`), so
`HigherFusion.exists_complete_ribbonCategory_of_values` applies. -/
theorem graphicalCalculus_and_ordinary_ribbonCategories_proved :
    (∀ Y : NUpleSimplicialSpace.{0} 3, IsKMonoidal 2 0 Y → HasAdjoints Y →
      Nonempty (FramedPictureKanExtension Y)) ∧
    (∀ (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
      (θ : 𝟭 E ≅ 𝟭 E), TensorCat.IsRibbon θ →
      ∃ (D : RibbonCategory),
        (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
          IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
            ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) ∧
        ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
          (_ : BraidedCategory (BraidedTruncation D.Y))
          (_ : RigidCategory (BraidedTruncation D.Y))
          (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y))
          (F : E ⥤ BraidedTruncation D.Y) (_ : F.Braided),
          Nonempty (D.FullTurnTwistComparisons φ) ∧ F.IsEquivalence ∧
            TensorCat.IsRibbonFunctor F θ φ) ∧
    ∀ D : RibbonCategory,
      (∀ p q : NUpleSimplicialSpace.Obj ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)),
        IsHomotopicallyDiscrete (NUpleSimplicialSpace.homSpace
          ((firstDirection D.Y ⦋1⦌).obj (op ⦋1⦌)) p q).core) →
      ∃ (_ : MonoidalCategory (BraidedTruncation D.Y))
        (_ : BraidedCategory (BraidedTruncation D.Y))
        (_ : RigidCategory (BraidedTruncation D.Y))
        (φ : 𝟭 (BraidedTruncation D.Y) ≅ 𝟭 (BraidedTruncation D.Y)),
        Nonempty (D.FullTurnTwistComparisons φ) ∧ TensorCat.IsRibbon φ :=
  ⟨fun _ hY ha => nonempty_graphicalCalculus_of_isKMonoidal hY ha,
    fun _ _ _ _ _ _ hθ => by
      obtain ⟨_, ⟨D, rfl⟩, h⟩ := exists_complete_ribbonCategory_of_isRibbon hθ
      exact ⟨D, h⟩,
    fun D _ => D.isFixedPoint.exists_isRibbon_truncation⟩

end HigherFusion

end
