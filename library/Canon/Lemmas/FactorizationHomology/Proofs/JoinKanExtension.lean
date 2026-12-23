import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.DiscDescentProof
import Canon.Lemmas.InfinityFoundations.Proofs.JoinDiagram
import Canon.Lemmas.Links3.Proofs.InfinityCat.ExtendedFromPart

/-!
# Left Kan extensions from disks by joins

Let `C⁰` be a full subcategory of an ∞-category `C`.  In Lurie, *Higher topos theory*, Definition
4.3.2.2, a functor `F : C ⟶ E` is a left Kan extension of its restriction to `C⁰` at an object `x`
when the diagram `(C⁰_{/x}) ⋆ Δ[0] ⟶ C ⟶ E` is a colimit diagram, where `C⁰_{/x}` is the fibre
product of `C⁰` and the slice `C_{/x}`.  The library forms the colimit over the part of the fat
slice that lies over `C⁰`, and its cocones are maps out of a product with the interval.  The two
conditions agree.

## Main results

* `InfinityCat.isLeftKanExtendedAt_iff_isColimitVertex`: at one object.
* `FactorizationHomology.isLeftKanExtendedFromDisk2_iff_isColimitVertex`: for surfaces and disks.
-/

universe u v

open CategoryTheory Simplicial Limits SSet InfinityCat

namespace InfinityCat

variable {P V : SSet.{u + 1}} {p : P ⟶ NFin.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  [Quasicategory (underlying p : SSet.{u + 1})] [Quasicategory (underlying q : SSet.{u + 1})]

/-- **Left Kan extensions at one object by joins.** A functor `F` is at the object `x` a left Kan
extension of its restriction to `D` exactly when the diagram on the join of the objects of `D` over
`x` with a point is a colimit diagram. -/
theorem isLeftKanExtendedAt_iff_isColimitVertex (D : P.Subcomplex)
    [Quasicategory (D.preimage (underlying p).ι : SSet.{u + 1})] (F : P ⟶ V) (hF : F ≫ q = p)
    (x : (underlying p : SSet.{u + 1}) _⦋0⦌) :
    IsLeftKanExtendedAt q p D F x ↔ IsColimitVertex (InfinityFoundations.joinDiagram
      (pullback.snd (D.preimage (underlying p).ι).ι (Export.sliceOverVertexForget x))
      (underlyingMap F hF)) := by
  rw [InfinityFoundations.isColimitVertex_joinDiagram_iff]
  exact (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone D F hF x).trans
    (Published3.Links.ExtendedFromPart.isColimitCocone_slice_iff _ x _ _).symm

end InfinityCat

namespace FactorizationHomology

/-- **Left Kan extensions from disks by joins.** A functor `F` on surfaces is a left Kan extension
of its restriction to disks exactly when for every surface `M` the diagram
`(Disk_{/M}) ⋆ Δ[0] ⟶ Surfaces ⟶ V` is a colimit diagram in the underlying ∞-category of `V`. -/
theorem isLeftKanExtendedFromDisk2_iff_isColimitVertex {s b : Bool} {V : SSet.{u + 1}}
    {q : V ⟶ NFin.{u + 1}} [Quasicategory (underlying q : SSet.{u + 1})]
    {F : (Mfld2Op.{u} s).1 ⟶ V} (hF : F ≫ q = (Mfld2Op.{u} s).2) :
    IsLeftKanExtendedFromDisk2.{u, v} s b q F ↔ ∀ M : Surface.{u} s, Small.{v} M →
      IsColimitVertex (InfinityFoundations.joinDiagram
        (pullback.snd ((Disk2Op s b).preimage (underlying (Mfld2Op.{u} s).2).ι).ι
          (Export.sliceOverVertexForget (Mfld2Op.vertex M))) (underlyingMap F hF)) := by
  have := Mfld2Op.quasicategory_underlying.{u} s
  have h : (Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι =
      InfinityCat.fullSubcomplex (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1})
        {S | ∀ i, Surface.IsDiskUnion b ((OperadicNerve.family S.1).2 i)} := rfl
  have : Quasicategory ((Disk2Op.{u} s b).preimage (underlying (Mfld2Op.{u} s).2).ι :
      SSet.{u + 1}) := by
    rw [h]
    infer_instance
  exact forall_congr' fun M ↦ forall_congr' fun _ ↦
    isLeftKanExtendedAt_iff_isColimitVertex (Disk2Op s b) F hF (Mfld2Op.vertex M)

end FactorizationHomology
