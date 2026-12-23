import Canon.CobordismLurie.FibrewiseAction
import Canon.CobordismLurie.LiftedTangential.Proofs.BoundedSquare
import Canon.CobordismLurie.LiftedTangential.Proofs.Mapping
import Canon.CobordismLurie.LiftedTangential.Proofs.Theories

/-!
# Restriction along frames of lifted fibrewise bounded theories

The inclusion of the bordisms bounded over whole extended simplices among the fibrewise bounded
ones commutes with the rotations and with the pairings with frames, and so does its lift to the
universe of the target.  Hence, with duals, restriction of the theories on lifted fibrewise
bounded `(X, E)`-bordisms along the lifted frames is a weak equivalence onto the equivariant maps
from the frames to the theories on lifted fibrewise bounded framed bordisms.

## Main results

* `CobordismLurie.LiftedTangential.isModHom_toFib`: the inclusion is equivariant.
* `CobordismLurie.LiftedTangential.toFib_frame`: it commutes with the pairings with frames.
* `CobordismLurie.LiftedTangential.isWeakEquivalence_curry_pair_fibFrame`: the weak equivalence.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

noncomputable section

namespace CobordismLurie.LiftedTangential

/-- The lifts of two pairings form a square with the lifts of two maps if the pairings do with
the maps. -/
theorem pairing_square {A B A' B' S : SSet.{0}} {f : A ⟶ A'} {g : B ⟶ B'} {j : A ⊗ S ⟶ B}
    {j' : A' ⊗ S ⟶ B'} (h : f ▷ S ≫ j' = j ≫ g) :
    liftSSet.map.{w} f ▷ liftSSet.{w} S ≫ liftSSet.pairing j' =
      liftSSet.pairing j ≫ liftSSet.map g := by
  ext c p
  exact congrArg ULift.up (congrArg (fun k => k.app c (ULift.down p.1, ULift.down p.2)) h)

variable {n d : ℕ}

/-- The inclusion of the framed bordisms among the fibrewise bounded ones commutes with the
rotations of the framings. -/
theorem isModHom_toFib (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (((PBordFrGamma.toFib n d).app m).app K) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => Subtype.ext rfl

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The inclusions of the bounded bordisms commute with the pairings with frames. -/
theorem toFib_frame (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordFrGamma.toFib n d).app m).app K ▷ _ ≫ PBordFrFibGamma.frame E m K =
      PBordFrGamma.frame E m K ≫
        ((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n d).app m).app K := by
  ext c p
  exact Subtype.ext rfl

variable [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- With duals, restriction of the theories on lifted fibrewise bounded `(X, E)`-bordisms along
the lifted frames, given as any family `j` equal to the lifts of the pairings, is a weak
equivalence onto the equivariant maps. -/
theorem isWeakEquivalence_curry_pair_fibFrame (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      ((liftGamma.{w} (PBordFrFibGamma n n)).obj m).obj K ⊗
          liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace) ⟶
        ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).obj K}
    (hj : ∀ m K, j m K = liftSSet.pairing (PBordFrFibGamma.frame E m K))
    {hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
      ((liftGamma.{w} (PBordFrFibGamma n n)).obj m).map g ▷ _ ≫ j m K' =
        j m K ≫ ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).map g}
    {happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
      ((liftGamma.{w} (PBordFrFibGamma n n)).map f).app K ▷ _ ≫ j m' K =
        j m K ≫ ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f).app K}
    (hp : ∀ (c : SimplexCategoryᵒᵖ)
      (T : (symmMonoidalFun
        (liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.obj c)
      (g : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ))).obj c)
      (s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c),
      (symmMonoidalFun.pair j hmap happ C).app c (T, smulApp _ _ g s) =
        smulApp _ (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core g
          ((symmMonoidalFun.pair j hmap happ C).app c (T, s))) :
    IsWeakEquivalence (equivariantHom.curry
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)))
      (symmMonoidalFun.pair j hmap happ C) hp) := by
  have hα : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)))
        (((liftMap.{w} (PBordFrGamma.toFib n n)).app m).app K) := fun m K => by
    have := isModHom_toFib (n := n) m K
    exact liftSSet.isModHom_map (((PBordFrGamma.toFib n n).app m).app K)
  have := isModHom_funPrecompCore _ _ hα C
  have := kanComplex_core_symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) hC
  have := kanComplex_core_symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) hC
  exact isWeakEquivalence_curry_pair_of_free _ (liftMap.{w} (PBordFrGamma.toFib n n))
    (liftMap.{w} (PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n))
    (fun m K => by rw [hj m K]; exact pairing_square (toFib_frame E m K)) C _ hp
    (isLevelwiseFree_frames E)
    (Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise _
      (isWeakEquivalence_liftMap_toFib_framed n) hC _)
    (Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise _
      (isWeakEquivalence_liftMap_toFib_structured E) hC _)
    (AnyUniverse.isWeakEquivalence_liftedEvalFrames E hC hd)

end CobordismLurie.LiftedTangential

end
