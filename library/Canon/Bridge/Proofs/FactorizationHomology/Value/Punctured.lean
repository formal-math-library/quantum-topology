import Canon.Bridge.Proofs.FactorizationHomology.Stack.Punctured
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepUniversal

/-!
# The disc algebra of representations at a punctured surface

The disc algebra of representations over the unions of discs of a punctured surface has a
bicolimit, whose vertex is equivalent to the quasi-coherent sheaves on the character stack.
-/

open CategoryTheory Limits TopologicalSpace
open scoped Manifold Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

variable {S : Surface.{w + 1} false}

/-- A punctured surface has no boundary. -/
theorem boundarylessManifold_of_isPunctured (hS : S.IsPunctured) :
    BoundarylessManifold S.corners S := by
  obtain ⟨N, _, e, _, _, _, -, -⟩ := hS
  exact ⟨fun x => ((e.2.1.2 x).isInteriorPoint_iff (by simp)).2
    BoundarylessManifold.isInteriorPoint⟩

/-- The disc algebra of representations of an affine group over the unions of discs in a copy of
a punctured surface has a bicolimit with vertex equivalent to the quasi-coherent sheaves on the
character stack of the surface. -/
theorem exists_isBicolimit_repDisc (k : Type w) [Field k] (H : Type w) [CommRing H]
    [HopfAlgebra k H] [Small.{w} S] (hS : S.IsPunctured) :
    ∃ (hobj : ∀ U : Canon.DiscOpens 2 (Shrink.{w} S), IsLocallyPresentable.{w}
        (Canon.AlgebraicRep (Canon.groupFunctorPi k (Canon.affineGroupPoints k H) U.components)))
      (hmap : ∀ ⦃U V : Canon.DiscOpens 2 (Shrink.{w} S)⦄ (h : U ≤ V),
        PreservesColimitsOfSize.{w, w}
          (Canon.discRestrict (Canon.affineGroupPoints k H) 2 (Shrink.{w} S) h))
      (D : Canon.PresentableLinearCategory.{w, w, w + 1} k)
      (σ : Canon.repDiscPseudofunctor (Canon.affineGroupPoints k H) 2 (Shrink.{w} S) hobj hmap ⟶
        Canon.constPseudofunctor _ D),
      Canon.IsBicolimit σ ∧ Nonempty ((CharacterStack k H S).QCoh ≌ D.carrier) := by
  have := Stack.pathConnectedSpace_of_isPunctured hS
  have := Stack.isHausdorffLocallyEuclidean_shrink hS
  have hpc : PathConnectedSpace (Shrink.{w} S) :=
    (Shrink.homeomorph S).surjective.pathConnectedSpace (Shrink.homeomorph S).continuous
  obtain ⟨y⟩ := hpc.nonempty
  obtain ⟨D, ⟨hobj, hmap, σ, hσ⟩, ⟨E⟩⟩ :=
    Canon.exists_isRepFactorizationHomology_characterStackQCoh k H 2 (Shrink.{w} S) y
  obtain ⟨E'⟩ := Stack.nonempty_qcoh_equivalence_of_isPunctured k H hS y
  exact ⟨hobj, hmap, D, σ, hσ, ⟨E'.trans E.symm⟩⟩

end FactorizationHomology.Bridge

end
