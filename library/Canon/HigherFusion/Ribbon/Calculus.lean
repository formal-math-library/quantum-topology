import Canon.HigherCat.HomotopyRightKan
import Canon.HigherFusion.Ribbon.Category

/-!
# The graphical calculus of a triple simplicial space

The values of a rigid braided monoidal (∞,1)-category on cells are functorial in the operators of
cells only.  Its graphical calculus is a homotopy right Kan extension of them to framed pictures,
the pictures with rotation `1`, that extends them.  As the inclusion of cells in pictures is not
fully faithful, that there is one is a theorem, and the comparison of its restriction with the
values is data.

## Main definitions

* `HigherFusion.FramedPictureKanExtension Y`: a homotopy right Kan extension of the values of a
  triple simplicial space `Y` to framed pictures that extends them.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- A homotopy right Kan extension of the values of a triple simplicial space `Y` on cells along
the inclusion of the cells in framed pictures that extends them: a diagram `G` of Kan complexes
on framed pictures whose restriction to the operators of cells is weakly equivalent to the values
of `Y`, by a homotopy coherent natural transformation, and which is the homotopy right Kan
extension of this restriction, as exhibited by the identity.  A diagram of Kan complexes `G` is one,
for `Y` of Kan complexes, if and only if a levelwise weak equivalence exhibits `G` as the homotopy
right Kan extension, in the sense of `HigherCat.IsHomotopyRightKanExtension`, of a diagram to which
the values of `Y` have a levelwise weak equivalence
(`HigherFusion.FramedPictureKanExtension.exists_eq_iff`).  It is unique up to natural weak
equivalence: `HigherFusion.FramedPictureKanExtension.exists_terminal`.

Convention: A.2.8 for one f, F: cells into framed pictures (boxes for Θ and disks), Y's values up to a coherent map, a weak equivalence at each cell (A.2.8.8). F is G on cells: so Y is extended, as p.15 asks, not A.2.8. Y meant Kan as in Segal spaces, G is Kan; that rigid Y has one is the claim; any Y allowed. 

This is how Ayala and Francis extend a category from its cells to the disks: by right Kan
extension, from which restriction gives the category back.  Homotopy right Kan extensions of any
diagram along any functor are `HigherCat.IsHomotopyRightKanExtension`; this is their use for one
functor, for which the sources have no name of its own.

When `Y` deloops a rigid braided monoidal (∞,1)-category twice this is the graphical calculus of
that category, on which turning the frames is the action of the rotations.

See more: lurie-htt p.851
See more: ayala-francis-cobordism-hypothesis p.15
See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: lurie-htt p.852 -/
structure FramedPictureKanExtension (Y : NUpleSimplicialSpace.{0} 3) where
  /-- The values on cells with their functoriality in framed pictures. -/
  G : FramedPictureCellᵒᵖ ⥤ SSet.{0}
  /-- The values are Kan complexes. -/
  kanComplex : ∀ J, SSet.KanComplex (G.obj J)
  /-- The comparison with `Y` on the operators of cells. -/
  comparison : (coherentNat (BoxCell.toFramed.op ⋙ G) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌
  /-- The comparison is a weak equivalence at every cell: the values of `Y` are extended. -/
  isWeakEquivalence_comparison : ∀ J, IsWeakEquivalence (coherentNat.component comparison J)
  /-- The diagram is the homotopy right Kan extension of its restriction to the operators. -/
  isRightKanExtension :
    IsHomotopyRightKanExtension BoxCell.toFramed (𝟙 (BoxCell.toFramed.op ⋙ G))

end HigherFusion

end
