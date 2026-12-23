import Canon.Bridge.Proofs.FactorizationHomology.Extension.Assembly
import Canon.Bridge.Proofs.FactorizationHomology.Value.Punctured
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues

/-!
# The sheaves on the character stack as a value of factorization homology

Let a functor on disks read a disk algebra and send every bicolimit of the disc algebra of
representations over a copy of a punctured surface to a universal cocone at the surface.  Then a
factorization homology functor has at the surface a value equivalent to the quasi-coherent sheaves
on its character stack.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor DiskFunctor LinearStructure

/-- A factorization homology functor of an algebra that reads as the representations of an affine
group has the quasi-coherent sheaves on the character stack as its value at a punctured
surface. -/
theorem exists_homology_qcoh_of_reading {k : Type w} [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebra false false (PrOp.proj k) A)
    {F : DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
      (Surface.IsDiskUnion false)} (L : F.LinearStructure k) (hF : F.IsStrictId)
    (hread : ∀ σ : (disksInSurfaces.{w} : SSet.{w + 2}) _⦋2⦌,
      imageTri ((Disk2Op.{w + 1} false false).fromPreimage _ ≫ A) σ (i := 0) (j := 1) (l := 2)
          (by decide) (by decide) =
        sideTriangle (D := ⟨_, mem_disks_vertexMember σ ⟨0⟩⟩)
          (D' := ⟨_, mem_disks_vertexMember σ ⟨1⟩⟩)
          (Pick.taut (L := L) (Large := IsLargeSurface.{w + 1, w})
            ⟨_, mem_disks_vertexMember σ ⟨2⟩⟩ (not_isLargeSurface_of_isDiskUnion
              (mem_disks_vertexMember σ ⟨2⟩)))
          ((isUnarySimplex_simplexFunctor (disksInSurfaces.ι.app (op ⦋2⦌) σ)).triangleClass
            (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (show (0 : Fin 3) ≤ 1 by decide))
            (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (show (1 : Fin 3) ≤ 2 by decide))))
    (hcolim : ∀ (pick : ∀ M, L.Pick IsLargeSurface.{w + 1, w} M),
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
      Canon.IsBicolimit σ → ∃ K : F.PathCocone S D.carrier, L.IsUniversal K) :
    ∃ (Φ : (underlying (Mfld2Op.{w + 1} false).2 : SSet.{w + 2}) ⟶
        (underlying (PrOp.proj.{w} k) : SSet.{w + 2})) (C : Pr.{w, w, w + 1} k),
      IsSurfaceFactorizationHomology.{w + 1, w} false false (PrOp.proj k) A Φ ∧
        (Φ.app _ (Mfld2Op.vertex S)).1 = PrOp.pt C ∧
        Nonempty ((CharacterStack k H S).QCoh ≌ C.carrier) := by
  classical
  have hsmall := Stack.small_of_isPunctured hS
  have := boundarylessManifold_of_isPunctured hS
  obtain ⟨hobj, hmap, D₀, σ, hσ, ⟨E⟩⟩ := exists_isBicolimit_repDisc k H hS
  obtain ⟨K, hK⟩ := huniv hσ
  have key : ∀ M : Surface.{w + 1} false, ¬ M.IsDiskUnion false → Small.{w} M →
      ∃ (D : Canon.PresentableLinearCategory.{w, w, w + 1} k) (G : F.PathCocone M D.carrier),
        L.IsUniversal G ∧ (M = S → Nonempty ((CharacterStack k H S).QCoh ≌ D.carrier)) := by
    intro M hM hs
    by_cases h : M = S
    · subst h
      exact ⟨D₀, K, hK, fun _ => ⟨E⟩⟩
    · obtain ⟨D, G, hG⟩ := exists_universal_of_small L M
      exact ⟨D, G, hG, fun h' => absurd h' h⟩
  choose D G hG hQ using key
  obtain ⟨pick, hpick, hval⟩ := exists_pick_of_universal L D G hG
  refine ⟨(linearData (fun {_ _} => isLargeSurface_of_hom) pick).toUnderlying
      (Surface.forget.{w + 1} false), (pick S).value,
    ⟨hA, restrict_toUnderlying_eq hF pick hpick A hread, hcolim pick hpick⟩,
    toUnderlying_app_vertex _ S, ?_⟩
  by_cases hP : S.IsDiskUnion false
  · rw [show pick S = Pick.taut ⟨S, hP⟩ (not_isLargeSurface_of_isDiskUnion hP) from
      hpick ⟨S, hP⟩]
    obtain ⟨e⟩ := hK.nonempty_equivalence (isUniversal_tautCocone (L := L) ⟨S, hP⟩)
    exact ⟨E.trans e⟩
  · rw [hval S hP hsmall]
    exact hQ S hP hsmall rfl

end FactorizationHomology.Bridge

end
