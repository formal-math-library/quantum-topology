/-
The images of the squares of relabellings in the unoriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelUnion
import Canon.Bridge.Proofs.Bord2.Geometry.UnorientedRelabelSquare

/-!
# Squares of relabellings without orientations

For signs of any kind the image of the square of a relabelling is, without orientations, the
square of the companion system on its map of slabs.

## Main results

* `Bridge.Bord2.Unsigned.isSquare_relabellingSquare`: the image is a square.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Bridge.Bord2.Unsigned

open Canon SignedSubmanifold MooreBordism BordismPoints Unoriented Unoriented.CobBicat

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε} {f : X ⟶ X'} {g : Y ⟶ Y'}

/-- The image of the square of a relabelling is the square on its map of slabs. -/
theorem isSquare_relabellingSquare (φ : Relabelling f g) (e : X.DiffeoRep Y)
    (e' : X'.DiffeoRep Y') (h : EqOn φ.source.toFun e.toFun X.toSubmanifold.carrier)
    (h' : EqOn φ.target.toFun e'.toFun X'.toSubmanifold.carrier) :
    (companions 0).IsSquare (mx := markedSlab (arcsHom e)) (mx' := markedSlab (arcsHom e'))
      (BicatSquare.mapPseudofunctor unorientedSlabFunctor (relabellingSquare φ e e' h h') :
        unorientedSlabHom f ≫ unorientedSlabHom (arcsHom e') ≅
          unorientedSlabHom (arcsHom e) ≫ unorientedSlabHom g)
      (relabelSlab φ) := by
  refine ⟨isCellMap_relabelSlab_of_eqOn φ h h', ?_⟩
  change ((unorientedSlabCompIso f (arcsHom e')).inv ≫
      slabMap₂ (relabellingSquare φ e e' h h').hom ≫
      (unorientedSlabCompIso (arcsHom e) g).hom) ≫ (arcsSlabIso e).hom ▷ unorientedSlabHom g =
    unorientedSlabHom f ◁ (arcsSlabIso e').hom ≫ (cell (unorientedRepTight e)
      (unorientedRepTight e')
      (squareDiffeo (isCellMap_relabelSlab_of_eqOn φ h h'))).hom
  rw [slabMap₂_relabellingSquare]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => _ ≫ t) ((congrArg (fun t => _ ≫ t) (inv_hom_whiskerRight _ _)).trans
    (Category.comp_id _))

end Bridge.Bord2.Unsigned
