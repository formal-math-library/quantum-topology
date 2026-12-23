import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.HigherCat.NFold
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismLow.Equivariant.Target

/-!
# Structured theories form an ∞-groupoid when restriction is an equivalence at every cell

Restriction along the frames is natural in the multi-index of the walking cell.  The framed
theories with values in a category with duals form an `∞`-groupoid, so do the equivariant maps
from the free space of frames into them, and with them the structured theories.

## Main results

* `CobordismLow.restrictionAt_naturality`
* `CobordismLow.isEssentiallyConstant_of_restrictionAt`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord

namespace CobordismLow

-- The instance that the statements elaborate to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {n : ℕ} (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The maps of the space of framed theories in the multi-index are equivariant. -/
instance isModHom_symmMonoidalFun_map {k k' : (Fin n → SimplexCategory)ᵒᵖ} (u : k ⟶ k') :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        ((symmMonoidalFun (PBordFrGamma n n) C).map u) := by
  refine (isModHom_iff_smulApp
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    _ _ _).2 fun c g φ => Subtype.ext ?_
  funext m σ
  rfl

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Restriction along the frames commutes with the maps of walking cells. -/
theorem restrictionAt_naturality {k k' : (Fin n → SimplexCategory)ᵒᵖ} (u : k ⟶ k') :
    restrictionAt E C k ≫ equivariantPostcomp
        (G := (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Bundle.OrthonormalFrameB n E))
        ((symmMonoidalFun (PBordFrGamma n n) C).map u) =
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).map u ≫
        restrictionAt E C k' := by
  refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  refine Functor.HomObj.ext (funext fun d => funext fun b => ?_)
  ext s
  refine Subtype.ext ?_
  funext m σ
  rfl

/-- If restriction along the frames is a weak homotopy equivalence at every multi-index and the
framed theories form an `∞`-groupoid, then so do the structured ones. -/
theorem isEssentiallyConstant_of_restrictionAt
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ k, IsWeakEquivalence (restrictionAt E C k))
    (hfr : IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C)) :
    IsEssentiallyConstant
      (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) := by
  intro k
  have hK : ∀ j, SSet.KanComplex ((symmMonoidalFun (PBordFrGamma n n) C).obj j) := fun j =>
    Bridge.kanComplex_coherentNat _ (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have := hK (op (zeroIndex n))
  have := hK (op k)
  refine (h (op k)).of_comp_right ?_
  rw [← restrictionAt_naturality]
  exact (h (op (zeroIndex n))).comp
    (isWeakEquivalence_equivariantPostcomp (smulApp_frames_injective E) _ (hfr k))

end CobordismLow
