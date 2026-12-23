import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.TwoCell
import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.SumEquivalent

/-!
# Disjoint unions of 2-cells and bordisms with one surface

Disjoint union passes to isomorphism-isotopy classes of framed 2-bordisms. Two bordisms with the
same surface, possibly of different lengths, are isomorphic by the cylinder on that surface.

## Main definitions

* `CobordismLow.FramedTwoCell.disjUnion`: disjoint union of 2-cells.
* `CobordismLow.FramedTwoCell.shapeIso`: the isomorphism of bordisms with one surface.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

variable {X X' Y Y' : FramedPoints} {M N P : FramedBordism X Y} {M' N' : FramedBordism X' Y'}

namespace FramedTwoCell

/-- The disjoint union of 2-cells: the class of the disjoint union of representatives.

See more: pstragowski-dualizable-objects-bicategories p.60 -/
def disjUnion (x : M ⟶ N) (y : M' ⟶ N') : M.disjUnion M' ⟶ N.disjUnion N' :=
  Quotient.liftOn₂ x y (fun S T ↦ mk (S.disjUnion T)) fun _ _ _ _ hS hT ↦
    mk_eq_mk_iff.2 (FramedSurface.IsEquivalent.disjUnion hS hT)

/-- The disjoint union of two classes is the class of the union. -/
@[simp]
theorem disjUnion_mk (S : FramedTwoBordism M N) (T : FramedTwoBordism M' N') :
    (mk S).disjUnion (mk T) = mk (S.disjUnion T) :=
  rfl

/-- The disjoint union of two identities is the identity of the union. -/
theorem id_disjUnion_id (M : FramedBordism X Y) (M' : FramedBordism X' Y') :
    disjUnion (𝟙 M) (𝟙 M') = 𝟙 (M.disjUnion M') :=
  congrArg mk (FramedTwoBordism.ext rfl)

/-- The class of the cylinder on the common surface of two bordisms is invertible. -/
def shapeIso (M M' : FramedBordism X Y) (h : M.toSurface = M'.toSurface) : M ≅ M' where
  hom := mk (FramedTwoBordism.shape M M' h)
  inv := mk (FramedTwoBordism.shape M' M h.symm)
  hom_inv_id := vcomp_mk (FramedTwoBordism.isVertComp_shape_shape h h.symm)
  inv_hom_id := vcomp_mk (FramedTwoBordism.isVertComp_shape_shape h.symm h)

/-- The isomorphism of a bordism with itself is the identity. -/
@[simp]
theorem shapeIso_refl (M : FramedBordism X Y) : shapeIso M M rfl = Iso.refl M :=
  Iso.ext rfl

/-- Isomorphisms of bordisms with one surface compose. -/
@[simp]
theorem shapeIso_trans (h : M.toSurface = N.toSurface) (h' : N.toSurface = P.toSurface) :
    shapeIso M N h ≪≫ shapeIso N P h' = shapeIso M P (h.trans h') :=
  Iso.ext (vcomp_mk (FramedTwoBordism.isVertComp_shape_shape h h'))

/-- An identification of bordisms is the cylinder on their surface. -/
theorem eqToIso_eq_shapeIso (h : M = N) :
    eqToIso h = shapeIso M N (congrArg FramedBordism.toSurface h) := by
  subst h
  exact (shapeIso_refl M).symm

end FramedTwoCell

end CobordismLow
