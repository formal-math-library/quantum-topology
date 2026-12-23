/-
The comparison of disjoint unions of slabs and squares in the oriented bordism bicategory.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelSlab
import Canon.Bridge.Proofs.Bord2.Geometry.UnionSquare
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Bordism.TensorFunctor
import Canon.Other.Proofs.TQFT.Extended.CellUnion

/-!
# Disjoint unions as squares of the companion system

The identification of the points of a disjoint union is a tight morphism, the identification of
the slab of a disjoint union of Moore bordisms lies over it, and the resulting square is natural:
the disjoint union of the classes of two 2-cells corresponds to the class of their disjoint
union.  These are the comparison of tensor products of the bordism bicategory of Moore bordisms
with the bordism bicategory, and its naturality in 2-cells.

## Main definitions

* `Bridge.Bord2.tightUnion X X'`: the tight morphism on points.
* `Bridge.Bord2.unionSquareDiffeo M M'`: the isomorphism of bordisms read through it.

## Main results

* `Bridge.Bord2.isCellMap_slabUnion`, `Bridge.Bord2.cell_unionSquare_natural`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

open Canon BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

variable {X X' Y Y' : BordismPoints ℤˣ}

/-- The points of a disjoint union, as a tight morphism. -/
def tightUnion (X X' : BordismPoints ℤˣ) :
    Tight (CobBicat.sum (CobBicat.of (orientedPoints X)) (CobBicat.of (orientedPoints X')))
      (CobBicat.of (orientedPoints (X.disjUnion X'))) :=
  ⟨pointsUnion X X', preserves_pointsUnion X X'⟩

/-- The disjoint union of two slabs lies over the identifications of the points. -/
theorem isCellMap_slabUnion (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    IsCellMap (f := (orientedSlab M).sum (orientedSlab M'))
      (g := orientedSlab (M.disjUnion M')) (tightUnion X X') (tightUnion Y Y')
      (slabUnion M M') := by
  obtain ⟨η, hη, hi⟩ := slabUnion_inCollar M M'
  obtain ⟨η', hη', ho⟩ := slabUnion_outCollar M M'
  exact ⟨slabUnion M M', fun _ => rfl, preserves_slabUnion M M', min η η', lt_min hη hη',
    fun p hp => hi p (hp.trans_le (min_le_left _ _)),
    fun p hp => ho p (hp.trans_le (min_le_right _ _))⟩

/-- The isomorphism from the disjoint union of two slabs to the slab of the disjoint union, with
the ends read through the identifications of the points. -/
def unionSquareDiffeo (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    CollarDiffeo (readOut ((orientedSlab M).sum (orientedSlab M')) (tightUnion Y Y'))
      (readIn (orientedSlab (M.disjUnion M')) (tightUnion X X')) :=
  squareDiffeo (isCellMap_slabUnion M M')

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- The disjoint union of the classes of two 2-cells corresponds to the class of their disjoint
union. -/
theorem sum_vcomp_unionSquareDiffeo (x : TwoCell M N) (y : TwoCell M' N') :
    Class.vcomp ((Class.sum (orientedSquareClass x) (orientedSquareClass y)).relabelOut
        (tightUnion Y Y')) (Class.ofDiffeo (unionSquareDiffeo N N')) =
      Class.vcomp (Class.ofDiffeo (unionSquareDiffeo M M'))
        ((orientedSquareClass (TwoCell.disjUnion x y)).relabelIn (tightUnion X X')) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨η, hη, hs, ht, hi, ho⟩ := orientedSquareUnion_collars S T
  refine mk_vcomp_ofDiffeo (unionSquareDiffeo M M') (unionSquareDiffeo N N')
    (((orientedSquare S).sum (orientedSquare T)).relabelOut (tightUnion Y Y'))
    ((orientedSquare (S.disjUnion T)).relabelIn (tightUnion X X')) (squareUnion S T)
    (preserves_squareUnion S T) hη (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (fun p hp => ?_)
  · exact (hs p.1 p.2 hp).trans (congrArg (fun z => squareSourceCollar (S.disjUnion T) (p.1, z))
      (squareDiffeo_apply (isCellMap_slabUnion M M') p.2).symm)
  · exact (ht p.1 p.2 hp).trans (congrArg (fun z => squareTargetCollar (S.disjUnion T) (p.1, z))
      (squareDiffeo_apply (isCellMap_slabUnion N N') p.2).symm)
  · obtain ⟨r, q⟩ := p
    refine (hi r q hp).trans (congrArg (fun z => squareInCollar (S.disjUnion T) (r, z)) ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ :=
      (BordismB.cylinderDiffeomorph ((orientedPoints X).sum (orientedPoints X'))).symm.surjective q
    rfl
  · obtain ⟨r, q⟩ := p
    refine (ho r (cylinderCongrDiffeomorph (tightUnion Y Y').symm.1 q) hp).trans
      (congrArg (fun z => squareOutCollar (S.disjUnion T) (r, z)) ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ :=
      (BordismB.cylinderDiffeomorph (orientedPoints (Y.disjUnion Y'))).symm.surjective q
    exact congrArg
      (fun z => (BordismB.cylinderDiffeomorph (orientedPoints (Y.disjUnion Y'))).symm (u, z))
      ((pointsUnion Y Y').apply_symm_apply x)

/-- The disjoint union of two slabs, as a 1-morphism. -/
abbrev slabSumHom (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    CobBicat.sum (CobBicat.of (orientedPoints X)) (CobBicat.of (orientedPoints X')) ⟶
      CobBicat.sum (CobBicat.of (orientedPoints Y)) (CobBicat.of (orientedPoints Y')) :=
  (orientedSlab M).sum (orientedSlab M')

/-- The comparison square of a disjoint union is natural in 2-cells. -/
theorem cell_unionSquare_natural (x : TwoCell M N) (y : TwoCell M' N') :
    Bicategory.whiskerRight
        (Class.sum (orientedSquareClass x) (orientedSquareClass y) :
          slabSumHom M M' ⟶ slabSumHom N N') (companion (tightUnion Y Y')) ≫
        (cell (tightUnion X X') (tightUnion Y Y') (unionSquareDiffeo N N')).hom =
      (cell (tightUnion X X') (tightUnion Y Y') (unionSquareDiffeo M M')).hom ≫
        Bicategory.whiskerLeft (companion (tightUnion X X'))
          (orientedSquareClass (TwoCell.disjUnion x y) :
            slabHom (M.disjUnion M') ⟶ slabHom (N.disjUnion N')) :=
  cell_natural _ _ (unionSquareDiffeo M M') (unionSquareDiffeo N N') _ _
    (sum_vcomp_unionSquareDiffeo x y)

end Bridge.Bord2
