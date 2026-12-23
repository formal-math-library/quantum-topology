import Canon.Bridge.Proofs.FactorizationHomology.Reading.Determined
import Canon.Bridge.Proofs.FactorizationHomology.Value.QCoh

/-!
# The sheaves on the character stack as a value, through the reading of an algebra

The functor read from a disk algebra is strict on identities and has the triangles of the
algebra, so the sheaves on the character stack are a value of factorization homology with
coefficients in the algebra once its reading has the colimit property on slices and sends
bicolimits of the representations of powers to universal cocones.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor DiskFunctor LinearStructure

/-- A factorization homology functor with coefficients in an algebra has the quasi-coherent
sheaves on the character stack as its value at a punctured surface, given the colimit property
of the slices and the universality at the surface of the bicolimits of representations. -/
theorem exists_homology_qcoh_of_diskReading {k : Type w} [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    (hcolim : ∀ (pick : ∀ M, (diskReadingLinear hA).Pick IsLargeSurface.{w + 1, w} M),
      (∀ M : {M : Surface.{w + 1} false // M.IsDiskUnion false},
        pick M.1 = Pick.taut M (not_isLargeSurface_of_isDiskUnion M.2)) →
      ∀ M : Surface.{w + 1} false, Small.{w} M →
        IsColimitCocone
          (subcomplexOverCocone (Mfld2Op.{w + 1} false).2 (Disk2Op.{w + 1} false false)
              (Mfld2Op.vertex M) ≫
            (linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
              (Surface.forget.{w + 1} false))
          (((linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
              (Surface.forget.{w + 1} false)).app _ (Mfld2Op.vertex M)))
    {S : Surface.{w + 1} false} (hS : S.IsPunctured)
    (huniv : ∀ [Small.{w} S] [BoundarylessManifold S.corners S]
      {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
      {hobj : ∀ U : Canon.DiscOpens 2 (Shrink.{w} S), IsLocallyPresentable.{w}
        (Canon.AlgebraicRep (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components))}
      {hmap : ∀ ⦃U V : Canon.DiscOpens 2 (Shrink.{w} S)⦄ (h : U ≤ V),
        PreservesColimitsOfSize.{w, w}
          (Canon.discRestrict (Canon.affineGroupPoints k H) 2 (Shrink.{w} S) h)}
      {σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 (Shrink.{w} S) hobj hmap ⟶
        Canon.constPseudofunctor _ D},
      Canon.IsBicolimit σ →
        ∃ K : (diskReading hA).PathCocone S D.carrier, (diskReadingLinear hA).IsUniversal K) :
    ∃ (Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w + 1} k),
      IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A Φ ∧
        (Φ.app _ (Mfld2Op.vertex S)).1 = PrOp.pt C ∧
        Nonempty ((CharacterStack k H S).QCoh ≌ C.carrier) :=
  exists_homology_qcoh_of_reading H hA (diskReadingLinear hA) (isStrictId_diskReading hA)
    (imageTri_eq_sideTriangle_diskReading hA) hcolim hS huniv

end FactorizationHomology.Bridge

end
