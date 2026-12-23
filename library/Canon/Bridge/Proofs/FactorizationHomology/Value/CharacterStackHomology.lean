/-
Assembly of the character stack of a punctured surface as factorization homology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.Equivalence
import Canon.Bridge.Proofs.FactorizationHomology.Value.QCohReading
import Canon.FactorizationHomology.Coefficient

/-!
# Sheaves on the character stack as factorization homology: assembly

The representations of a group form a locally presentable category.  So, once they underlie a
disk algebra, the sheaves on the character stack of a punctured surface are the factorization
homology of the surface with coefficients in them, provided that the reading of every such
algebra has the colimit property on slices and sends bicolimits of the representations of powers
to universal cocones.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor DiskFunctor LinearStructure

/-- The representations of a group are the coefficients of a factorization homology whose value at
a punctured surface is the category of sheaves on its character stack, given a disk algebra on
them, the colimit property of the slices and the universality of the bicolimits of representations
for the reading of such an algebra. -/
theorem exists_surfaceHomology_qcoh (k : Type w) [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] (S : Surface.{w + 1} false) (hS : S.IsPunctured)
    (halg : ∀ [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)],
      ∃ 𝔸, IsDiskAlgebra false false (PrOp.proj k) 𝔸 ∧
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _))
    (hcolim : ∀ (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k)
      (hA : IsDiskAlgebra false false (PrOp.proj k) A)
      (pick : ∀ M, (diskReadingLinear hA).Pick IsLargeSurface.{w + 1, w} M),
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
    (huniv : ∀ [IsLocallyPresentable.{w} (Comod.{w, w, w} k H)]
      (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k)
      (hA : IsDiskAlgebra false false (PrOp.proj k) A),
      IsDiskAlgebraOf A ⟨Comod.{w, w, w} k H⟩ (Iso.refl _) →
      ∀ [Small.{w} S] [BoundarylessManifold S.corners S]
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
    ∃ _ : IsLocallyPresentable.{w} (Comod.{w, w, w} k H),
      (∃ 𝔸, IsDiskAlgebra false false (PrOp.proj k) 𝔸 ∧
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _)) ∧
      ∀ 𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k,
        IsDiskAlgebra false false (PrOp.proj k) 𝔸 →
        IsDiskAlgebraOf 𝔸 ⟨Comod.{w, w, w} k H⟩ (Iso.refl _) →
        ∃ (Φ : (InfinityCat.underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
            (InfinityCat.underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w+1} k),
          IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) 𝔸 Φ ∧
            (Φ.app _ (Mfld2Op.vertex S)).1 = PrOp.pt C ∧
            Nonempty ((CharacterStack k H S).QCoh ≌ C.carrier) := by
  have := isLocallyPresentable_comod k H
  exact ⟨inferInstance, halg, fun A hA hAof =>
    exists_homology_qcoh_of_diskReading H hA (hcolim A hA) hS
      (@fun _ _ D hobj hmap σ hσ => huniv A hA hAof hσ)⟩

end FactorizationHomology.Bridge

end
