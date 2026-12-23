/-
The extension to marked surfaces is their factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Products.Segal
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscRestrict
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedExtensionSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedKanExtension
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSinglesMap

/-!
# The factorization homology of marked surfaces

* `isLeftKanExtendedAt_of_covered`: left Kan extensions from marked discs by colimit cocones in
  the nerve of the covering embeddings.
* `FamPseudoOn.isLeftKanExtendedAt_markedExtension`: at a small marked surface the map of the
  extension is a left Kan extension from the marked discs.
* `FamPseudoOn.isMarkedSurfaceFactorizationHomology_markedExtension`: the map of the extension is
  a factorization homology of marked surfaces.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

/-- A map that makes a colimit cocone on the marked discs over a marked surface, in the nerve of
the covering embeddings, is there a left Kan extension from the marked discs. -/
theorem isLeftKanExtendedAt_of_covered {V : SSet.{w + 2}} {q : V ⟶ NFin.{w + 2}}
    (F : (Mkd2Op.{w + 1}).1 ⟶ V) (X : CoveredSurface.{w + 1})
    {Φ : (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}) ⟶ (underlying q : SSet.{w + 2})}
    (hΦ : Φ ≫ (underlying q).ι = coveredToMarked ≫ (underlying (Mkd2Op.{w + 1}).2).ι ≫ F)
    (hc : IsColimitCocone (subcomplexOverCocone
      (proj CoveredSurface.forget CoveredSurface.continuous_comp)
        (fullSubcomplex _ coveredDiscs) (coveredVertex X) ≫ Φ)
      (Φ.app (op ⦋0⦌) (coveredVertex X))) :
    IsLeftKanExtendedAt q (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1} F (Mkd2Op.vertex X.marked) :=
  (isLeftKanExtendedAt_marked_iff q F X).2 ⟨_, _, by rw [Category.assoc, hΦ], by
    rw [← coveredToMarked_vertex X]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋0⦌)) (coveredVertex X), hc⟩

namespace FamPseudoOn

variable {k : Type w}

/-- At a small marked surface the map of the extension is a left Kan extension of its restriction
to the marked discs. -/
theorem isLeftKanExtendedAt_markedExtension [CommRing k]
    {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
    (hV : V.HasMarkedProjections) (S : MarkedPointSurface.{w + 1}) [Small.{w} S.surface] :
    IsLeftKanExtendedAt (PrOp.proj k) (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1}
      ((markedExtension hV).toMkd2Map fun _ => trivial) (Mkd2Op.vertex S) :=
  isLeftKanExtendedAt_of_covered _ ⟨S⟩
    ((LinearData.toUnderlying_ι _).trans (coveredToMarked_comp_toMkd2Map _).symm)
    (isColimitCocone_markedExtension hV ⟨S⟩ rfl)

/-- **The map of the extension is a factorization homology of marked surfaces.** -/
theorem isMarkedSurfaceFactorizationHomology_markedExtension [Field k]
    {V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion}
    (hV : V.HasMarkedProjections) (hF : V.IsMarkedFusing) :
    IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrOp.proj k)
      ((markedExtension hV).toMkd2Map fun _ => trivial) :=
  have h := markedExtension_isSymMonFunctor hV hF
  ⟨isSymmetricMonoidal_proj k, isSymMonFunctor_restrict_markedDiscs h, h,
    fun S _ => isLeftKanExtendedAt_markedExtension hV S⟩

end FamPseudoOn

end FactorizationHomology.Bridge

end
