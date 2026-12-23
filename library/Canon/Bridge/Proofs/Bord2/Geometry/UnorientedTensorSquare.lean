/-
The comparison of disjoint unions of slabs and squares in the unoriented bordism bicategory.
-/
import Canon.Bordism.Unoriented.TensorFunctor
import Canon.Bridge.Proofs.Bord2.Geometry.UnionSquare
import Canon.Lemmas.Bordism.Unoriented.Companions
import Canon.Other.Proofs.TQFT.Extended.CellUnion

/-!
# Disjoint unions as squares of the unoriented companion system

For signs of any kind the slab of a disjoint union of Moore bordisms lies, as a map of bordisms
without orientations, over the identifications of the points, and the resulting square is natural
in 2-cells.

## Main definitions

* `Bridge.Bord2.unorientedTightUnion X X'`: the tight morphism on points.
* `Bridge.Bord2.unorientedUnionSquareDiffeo M M'`: the isomorphism of bordisms read through it.

## Main results

* `Bridge.Bord2.isCellMap_unorientedSlabUnion`,
  `Bridge.Bord2.cell_unorientedUnionSquare_natural`.
-/

open CategoryTheory Bicategory
open scoped Manifold ContDiff CategoryTheory.Prod

noncomputable section

namespace Bridge.Bord2

open Canon Unoriented Unoriented.BordismB Unoriented.BordismB.TwoBordism Unoriented.CobBicat

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

/-- A set of points, as an object of the unoriented bordism bicategory. -/
abbrev unorientedPoints (X : BordismPoints ε) : CobBicat 0 :=
  pointManifold X

/-- The points of a disjoint union, as a tight morphism between unoriented manifolds. -/
abbrev unorientedTightUnion (X X' : BordismPoints ε) :
    Tight (CobBicat.sum (unorientedPoints X) (unorientedPoints X'))
      (unorientedPoints (X.disjUnion X')) :=
  pointsUnion X X'

/-- The disjoint union of two slabs lies over the identifications of the points. -/
theorem isCellMap_unorientedSlabUnion (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    IsCellMap (f := (slab M).sum (slab M')) (g := slab (M.disjUnion M'))
      (unorientedTightUnion X X') (unorientedTightUnion Y Y') (slabUnion M M') := by
  obtain ⟨η, hη, hi⟩ := slabUnion_inCollar M M'
  obtain ⟨η', hη', ho⟩ := slabUnion_outCollar M M'
  exact ⟨slabUnion M M', fun _ => rfl, min η η', lt_min hη hη',
    fun p hp => hi p (hp.trans_le (min_le_left _ _)),
    fun p hp => ho p (hp.trans_le (min_le_right _ _))⟩

/-- The isomorphism from the disjoint union of two slabs to the slab of the disjoint union, with
the ends read through the identifications of the points. -/
def unorientedUnionSquareDiffeo (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    CollarDiffeo (((slab M).sum (slab M')).relabelOut (unorientedTightUnion Y Y'))
      ((slab (M.disjUnion M')).relabelIn (unorientedTightUnion X X')) :=
  squareDiffeo (isCellMap_unorientedSlabUnion M M')

variable {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}

/-- The disjoint union of the classes of two 2-cells corresponds to the class of their disjoint
union. -/
theorem sum_vcomp_unorientedUnionSquareDiffeo (x : TwoCell M N) (y : TwoCell M' N') :
    Class.vcomp ((Class.sum (squareClass x) (squareClass y)).relabelOut
        (unorientedTightUnion Y Y')) (Class.ofDiffeo (unorientedUnionSquareDiffeo N N')) =
      Class.vcomp (Class.ofDiffeo (unorientedUnionSquareDiffeo M M'))
        ((squareClass (TwoCell.disjUnion x y)).relabelIn (unorientedTightUnion X X')) := by
  obtain ⟨S, rfl⟩ := x.exists_rep
  obtain ⟨T, rfl⟩ := y.exists_rep
  obtain ⟨η, hη, hs, ht, hi, ho⟩ := squareUnion_collars S T
  refine mk_vcomp_ofDiffeo (unorientedUnionSquareDiffeo M M') (unorientedUnionSquareDiffeo N N')
    (((square S).sum (square T)).relabelOut (unorientedTightUnion Y Y'))
    ((square (S.disjUnion T)).relabelIn (unorientedTightUnion X X')) (squareUnion S T) hη
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · exact (hs p.1 p.2 hp).trans (congrArg (fun z => squareSourceCollar (S.disjUnion T) (p.1, z))
      (squareDiffeo_apply (isCellMap_unorientedSlabUnion M M') p.2).symm)
  · exact (ht p.1 p.2 hp).trans (congrArg (fun z => squareTargetCollar (S.disjUnion T) (p.1, z))
      (squareDiffeo_apply (isCellMap_unorientedSlabUnion N N') p.2).symm)
  · obtain ⟨r, q⟩ := p
    refine (hi r q hp).trans (congrArg (fun z => squareInCollar (S.disjUnion T) (r, z)) ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ := (Unoriented.BordismB.cylinderDiffeomorph
      ((pointManifold X).sum (pointManifold X'))).symm.surjective q
    rfl
  · obtain ⟨r, q⟩ := p
    refine (ho r (cylinderCongrDiffeomorph (unorientedTightUnion Y Y').symm q) hp).trans
      (congrArg (fun z => squareOutCollar (S.disjUnion T) (r, z)) ?_)
    obtain ⟨⟨u, x⟩, rfl⟩ := (Unoriented.BordismB.cylinderDiffeomorph
      (pointManifold (Y.disjUnion Y'))).symm.surjective q
    exact congrArg
      (fun z => (Unoriented.BordismB.cylinderDiffeomorph
        (pointManifold (Y.disjUnion Y'))).symm (u, z))
      ((pointsUnion Y Y').apply_symm_apply x)

/-- The slab of a Moore bordism, as a 1-morphism of unoriented bordisms. -/
abbrev unorientedSlabHom (M : MooreBordism X Y) :
    (unorientedPoints X) ⟶ (unorientedPoints Y) :=
  slab M

/-- The disjoint union of two slabs, as a 1-morphism of unoriented bordisms. -/
abbrev unorientedSlabSumHom (M : MooreBordism X Y) (M' : MooreBordism X' Y') :
    CobBicat.sum (unorientedPoints X) (unorientedPoints X') ⟶
      CobBicat.sum (unorientedPoints Y) (unorientedPoints Y') :=
  (slab M).sum (slab M')

/-- The comparison square of a disjoint union is natural in 2-cells. -/
theorem cell_unorientedUnionSquare_natural (x : TwoCell M N) (y : TwoCell M' N') :
    Bicategory.whiskerRight
        (Class.sum (squareClass x) (squareClass y) :
          unorientedSlabSumHom M M' ⟶ unorientedSlabSumHom N N')
        (companion (unorientedTightUnion Y Y')) ≫
        (cell (unorientedTightUnion X X') (unorientedTightUnion Y Y')
          (unorientedUnionSquareDiffeo N N')).hom =
      (cell (unorientedTightUnion X X') (unorientedTightUnion Y Y')
          (unorientedUnionSquareDiffeo M M')).hom ≫
        Bicategory.whiskerLeft (companion (unorientedTightUnion X X'))
          (squareClass (TwoCell.disjUnion x y) :
            unorientedSlabHom (M.disjUnion M') ⟶ unorientedSlabHom (N.disjUnion N')) :=
  cell_natural _ _ (unorientedUnionSquareDiffeo M M') (unorientedUnionSquareDiffeo N N') _ _
    (sum_vcomp_unorientedUnionSquareDiffeo x y)

end Bridge.Bord2
