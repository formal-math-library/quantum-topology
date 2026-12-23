import Canon.HigherCat.HomotopyRightKan
import Canon.HigherFusion.Ribbon.Category
import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Ribbon (∞,1)-categories

A ribbon (∞,1)-category is a homotopy fixed point for the action of `SO(3)` on the ∞-groupoid of
rigid braided monoidal (∞,1)-categories.  It is given with a diagram on rotated pictures that
presents it: an extension of the graphical calculus of the underlying category.  The ∞-groupoid is a
Kan complex, so its homotopy fixed points are the equivariant maps to it.

## Main definitions

* `HigherFusion.RibbonCategory`: ribbon (∞,1)-categories, the complete ones.
* `HigherFusion.RotatedPictureExtension.IsFixedPoint`: the extensions that present ribbon
  categories.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

/-- A ribbon (∞,1)-category: a homotopy fixed point for the action of `SO(3)` on the ∞-groupoid
`Brd` of rigid braided monoidal (∞,1)-categories, with a diagram on rotated pictures that presents
it.  Every fixed point has such a diagram, unique up to weak equivalence, by
`HigherFusion.RibbonCategory.exists_eq_fixedPoint_and_homotopic_iff`.  Over ordinary categories they
are the usual ones (`HigherFusion.RibbonCategory.mk_fixedPoint_eq_iff`).

* The underlying category is given by its double delooping `Y`: a 2-monoidal triple Segal space,
  complete in the direction of composition, with adjoints.
* The diagram `G` extends the values of `Y` on cells to all pictures, and on framed pictures, those
  with the rotation `1`, it is the graphical calculus of `Y`.
* The families of calculi that are constantly `G` do not change when the framings are turned, so
  they form a homotopy fixed point.  The given one is homotopic to it, by default equal.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.16
Convention: the fixed point is given with a diagram on rotated pictures that presents it; each fixed point has one, unique up to weak equivalence (theorems), so this neither adds nor excludes anything, and functors are read from it; the underlying category is given by its double delooping; small. In full: the fixed point is given with a diagram on rotated pictures that presents it, from which the functors between ribbon categories are read. -/
structure RibbonCategory extends RotatedPictureExtension where
  /-- The underlying category is a 2-monoidal (∞,1)-category: its double delooping is a hybrid
  triple Segal space, connected in the delooping directions. -/
  isKMonoidal : IsKMonoidal 2 0 Y
  /-- The underlying category is complete: the delooping is a complete Segal space in the direction
  of composition, at every level of the two others. -/
  isComplete : SatisfiesCSS Y (Fin.last 2)
  /-- The underlying category is rigid: the delooping has adjoints. -/
  hasAdjoints : HasAdjoints Y
  /-- The values on framed pictures are the graphical calculus: the homotopy right Kan extension of
  those on the operators of cells. -/
  isRightKanExtension : IsHomotopyRightKanExtension BoxCell.toFramed
    (𝟙 (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ G))
  /-- The homotopy fixed point of the rotations on rigid braided categories. -/
  fixedPoint : (homotopyFixedPoints Supplements.rotations Supplements.Brd) _⦋0⦌ :=
    Supplements.Brd.fixedPoint (cobar G) (Supplements.isCalculusFamily_constant
      toRotatedPictureExtension isKMonoidal hasAdjoints isRightKanExtension)
  /-- The diagram presents the homotopy fixed point. -/
  presents : Supplements.Presents G fixedPoint := by
    exact Supplements.presents_fixedPoint _

/-- An extension to rotated pictures is a fixed point of the rotations on rigid braided monoidal
(∞,1)-categories, and is then also called complete, when it presents a ribbon (∞,1)-category
`HigherFusion.RibbonCategory`. These are the diagrams of the homotopy fixed points for the action of
`SO(3)`: each of them presents one, and every homotopy fixed point is presented by one
(`HigherFusion.RotatedPictureExtension.exists_isFixedPoint_presents`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.16
See more: ayala-francis-cobordism-hypothesis p.23
Convention: said of the diagrams on rotated pictures that present homotopy fixed points: those whose underlying category is complete and rigid and whose values on framed pictures are its graphical calculus; the others are flagged. -/
def RotatedPictureExtension.IsFixedPoint (C : RotatedPictureExtension) : Prop :=
  ∃ D : RibbonCategory, D.toRotatedPictureExtension = C

namespace RotatedPictureExtension.IsFixedPoint

variable {C : RotatedPictureExtension}

/-- The underlying category of a fixed point is a complete 2-monoidal triple Segal space. -/
theorem isKMonoidal (hC : C.IsFixedPoint) : IsKMonoidal 2 0 C.Y := by
  obtain ⟨D, rfl⟩ := hC
  exact D.isKMonoidal

/-- The underlying category of a fixed point has adjoints. -/
theorem hasAdjoints (hC : C.IsFixedPoint) : HasAdjoints C.Y := by
  obtain ⟨D, rfl⟩ := hC
  exact D.hasAdjoints

/-- The values of a fixed point on framed pictures are the right Kan extension of those on
operators. -/
theorem isRightKanExtension (hC : C.IsFixedPoint) :
    IsHomotopyRightKanExtension BoxCell.toFramed
      (𝟙 (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ C.G)) := by
  obtain ⟨D, rfl⟩ := hC
  exact D.isRightKanExtension

/-- An extension with a complete rigid underlying category whose values on framed pictures
are right Kan extended from the operators is a fixed point. -/
theorem of_reindex (hY : IsKMonoidal 2 0 C.Y) (ha : HasAdjoints C.Y)
    (h : ∀ K : FramedPictureCell, IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op
      (yoneda.obj K ⋙ SimplicialObject.const Type) (FramedPictureCell.incl.op ⋙ C.G))) :
    C.IsFixedPoint :=
  ⟨{ C with
      isKMonoidal := hY
      isComplete := hY.1.2.2.1 (Fin.last 2) le_rfl
      hasAdjoints := ha
      isRightKanExtension := ⟨BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ C.G, 𝟙 _,
        fun _ => C.kanComplex _, fun _ => isWeakEquivalence_id _, fun K => by
          rw [Category.comp_id, coherentNat.postcomp_id, Category.comp_id]
          exact h K⟩ }, rfl⟩

end RotatedPictureExtension.IsFixedPoint

/-- A ribbon category is a fixed point. -/
theorem RibbonCategory.isFixedPoint (D : RibbonCategory) :
    D.toRotatedPictureExtension.IsFixedPoint :=
  ⟨D, rfl⟩

end HigherFusion
