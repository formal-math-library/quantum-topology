import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.StructureGroup.Proofs.XManifolds
import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete

/-!
# Field theories form complete n-fold Segal spaces

The functor categories out of the framed bordisms, and out of the bordisms with an
`(X, ζ)`-structure when the target has duals, are essentially constant by the cobordism
hypothesis and have Kan complexes as levels. So they are complete n-fold Segal spaces.

## Main results

* `HigherBord.isCompleteNFoldSegal_symmMonoidalFun_pBordFrGamma`
* `HigherBord.isCompleteNFoldSegal_symmMonoidalFun_pBordStrGamma`
-/

open CategoryTheory HigherCat Bundle

namespace HigherBord

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- An essentially constant functor category with a complete target is a complete n-fold Segal
space. -/
theorem isCompleteNFoldSegal_symmMonoidalFun (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    (hC : IsSymmetricMonoidalComplete C) (h : IsEssentiallyConstant (symmMonoidalFun A C)) :
    IsCompleteNFoldSegal (symmMonoidalFun A C) :=
  h.isCompleteNFoldSegal fun _ => Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop

/-- The framed field theories form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_symmMonoidalFun_pBordFrGamma (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) :
    IsCompleteNFoldSegal (symmMonoidalFun (PBordFrGamma n n) C) ∧
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) :=
  have h := ((cobordism_hypothesis_framed_proved n C hC).1 hn).1
  ⟨isCompleteNFoldSegal_symmMonoidalFun _ hC h, h⟩

/-- The field theories on bordisms with an `(X, ζ)`-structure with values in a category with
duals form a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_symmMonoidalFun_pBordStrGamma (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsCompleteNFoldSegal
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsEssentiallyConstant
        (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) :=
  have h := (exists_isWeakEquivalence_symmMonoidalFun_equivariantHom_proved n C hC hd E).1
  ⟨isCompleteNFoldSegal_symmMonoidalFun _ hC h, h⟩

end HigherBord
