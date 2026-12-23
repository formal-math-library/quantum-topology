/-
The factorization homology of the unit algebra of the sets with products.
-/
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.Models.TypeProductsUnit
import Canon.Lemmas.FactorizationHomology.SurfaceDisksOver
import Canon.Lemmas.FactorizationHomology.SurfaceHomologyFunctor

/-!
# The factorization homology of the unit algebra of sets

In the sets with the cartesian product, a symmetric monoidal ∞-category that is not a poset,
the one-point set is the unit.  The functor on surfaces that is constant at the one-point set
restricts to a disk algebra, the unit algebra, and it is the factorization homology with
coefficients in this algebra: the colimit over the disks over a surface of the constant
diagram at the one-point set is the one-point set.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.unitOfTypeProd s`: the functor constant at the one-point set.
* `FactorizationHomology.isDiskAlgebra_unitOfTypeProd`: its restriction to disks is a disk
  algebra.
* `FactorizationHomology.isSurfaceFactorizationHomology_unitOfTypeProd`: it is the
  factorization homology with coefficients in this disk algebra.
* `FactorizationHomology.exists_equiv_punit_of_isSurfaceFactorizationHomology_unitOfTypeProd`:
  every factorization homology with coefficients in this disk algebra sends the surfaces with
  a small set of points to one-point sets.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable (s : Bool)

/-- The functor from the ∞-category of surfaces to the sets with products that is constant at
the one-point set: it sends a family of `n` surfaces to the family of `n` one-point sets. -/
noncomputable def Mfld2Op.unitOfTypeProd : (Mfld2Op.{0} s).1 ⟶ nerve TypeProd :=
  (Mfld2Op.{0} s).2 ≫ TypeProd.unitMap

/-- The functor constant at the one-point set lies over the nerve of pointed finite sets. -/
theorem Mfld2Op.unitOfTypeProd_comp_proj :
    Mfld2Op.unitOfTypeProd s ≫ TypeProd.proj = (Mfld2Op.{0} s).2 := by
  unfold Mfld2Op.unitOfTypeProd
  rw [Category.assoc, TypeProd.unitMap_comp_proj, Category.comp_id]

/-- The unit algebra: the restriction to disks of the functor constant at the one-point set is
a disk algebra in the sets with products, since it sends every edge to a coCartesian edge. -/
theorem isDiskAlgebra_unitOfTypeProd (b : Bool) :
    IsDiskAlgebra s b TypeProd.proj ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s) :=
  ⟨TypeProd.isSymmetricMonoidal_proj, by
    rw [Category.assoc, Mfld2Op.unitOfTypeProd_comp_proj], fun _ _ =>
    TypeProd.isCoCartesianEdge_unitMap _⟩

/-- Between the underlying ∞-categories, the functor constant at the one-point set is the
constant map at the one-point set. -/
theorem Mfld2Op.underlyingMap_unitOfTypeProd :
    underlyingMap (Mfld2Op.unitOfTypeProd s) (Mfld2Op.unitOfTypeProd_comp_proj s) =
      const (TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm PUnit)) := by
  rw [← cancel_mono (underlying TypeProd.proj).ι, underlyingMap_ι, const_comp]
  unfold Mfld2Op.unitOfTypeProd
  rw [← Category.assoc, fibre_ι_comp, const_comp]
  exact congrArg const TypeProd.unitMap_app_pt_one

/-- The functor constant at the one-point set sends the vertex of a surface to the one-point
set. -/
theorem Mfld2Op.unitOfTypeProd_app_pt (M : Surface.{0} s) :
    (Mfld2Op.unitOfTypeProd s).app _ (Mfld2Op.pt M) =
      nerveEquiv.symm (TypeProd.single.obj PUnit) := by
  change TypeProd.unitMap.app _ ((Mfld2Op.{0} s).2.app _ (Mfld2Op.pt M)) = _
  rw [Mfld2Op.proj_pt]
  exact ComposableArrows.ext₀ rfl

/-- The functor constant at the one-point set is a left Kan extension of its restriction to
disks. -/
theorem isLeftKanExtendedFromDisk2_unitOfTypeProd (b : Bool) :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeProd.proj (Mfld2Op.unitOfTypeProd s) :=
  isLeftKanExtendedFromDisk2_of_underlyingMap_eq_const TypeProd.underlyingIso b _
    (Mfld2Op.unitOfTypeProd_comp_proj s) _ (Mfld2Op.underlyingMap_unitOfTypeProd s)

/-- The factorization homology of the unit algebra of the sets with products is the functor
constant at the one-point set. -/
theorem isSurfaceFactorizationHomology_unitOfTypeProd (b : Bool) :
    IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s)
      (underlyingMap (Mfld2Op.unitOfTypeProd s) (Mfld2Op.unitOfTypeProd_comp_proj s)) :=
  ⟨isDiskAlgebra_unitOfTypeProd s b, preimage_ι_comp_underlyingMap _ _,
    (isLeftKanExtendedFromDisk2_iff b _ (Mfld2Op.unitOfTypeProd_comp_proj s)).1
      (isLeftKanExtendedFromDisk2_unitOfTypeProd s b)⟩

/-- With coefficients in the unit algebra of the sets with products, the factorization
homology of a surface with a small set of points is a one-point set: the values of two
factorization homologies with the same coefficients are joined by an invertible edge, and an
invertible edge of the nerve of the families of sets ends at a one-member family only if it
starts at a one-member family whose member is in bijection with that of its end. -/
theorem exists_equiv_punit_of_isSurfaceFactorizationHomology_unitOfTypeProd {b : Bool}
    {F : (underlying (Mfld2Op.{0} s).2 : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (hF : IsSurfaceFactorizationHomology.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s) F) (M : Surface.{0} s)
    [hM : Small.{v} M] :
    ∃ T : Type, (F.app _ (Mfld2Op.vertex M)).1 = nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ PUnit.{1}) := by
  have hG := isSurfaceFactorizationHomology_unitOfTypeProd.{v} s b
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isColimitCocone_subcomplexOverCocone
    (Mfld2Op.vertex M) hF.2.1 hG.2.1 (hF.2.2 M hM) (hG.2.2 M hM)
  have he' := he.map (underlying TypeProd.proj).ι
  exact TypeProd.exists_eq_single_of_isInvertibleEdge
    (Edge.mk (e.map (underlying TypeProd.proj).ι).edge
      (e.map (underlying TypeProd.proj).ι).src_eq
      ((e.map (underlying TypeProd.proj).ι).tgt_eq.trans (Mfld2Op.unitOfTypeProd_app_pt s M)))
    (isInvertibleEdge_of_edge_eq rfl he')

end FactorizationHomology
