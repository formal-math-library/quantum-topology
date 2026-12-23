import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.FibrewiseAction
import Canon.CobordismLurie.FunctorMaps

/-!
# Restriction along frames for targets in any universe

The fibrewise bounded bordisms are lifted to the universe of the target. The functors out of a
category built from those with an `(X, E)`-structure, such as a completion, restrict along the
orthonormal frames of `E` to equivariant families of framed theories.

## Main definitions

* `CobordismLurie.liftedFibFramedAction n C`: the action of `O(n)` on the lifted fibrewise
  bounded framed theories.
* `CobordismLurie.liftedEvalFramesAlong n E k hk C`: restriction along a completion `k` and along
  the frames.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherBord

namespace CobordismLurie

/-- The action of `O(n)` on the space `F` of theories on the lifted fibrewise bounded framed
bordisms: the lift of a simplex `g` of the group sends a theory `Z` to `M ↦ Z (g⁻¹ • M)`, the
group changing the framings of `M`.

See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the group acts on the left through its lifted singular simplicial group; theories form level zero of the functor space, on the uncompleted lifted fibrewise bounded framed bordisms in place of a completion; C is any Γ-object. -/
noncomputable abbrev liftedFibFramedAction (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core :=
  symmMonoidalFun.modObj
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrFibGamma n n)) C (op (zeroIndex n))

/-- The orthogonal group acts on the space of lifted fibrewise bounded framed theories. -/
noncomputable instance liftedFibFramedAction.instCore (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ModObj
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core :=
  liftedFibFramedAction n C

section Frames

variable (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The lifted pairing of fibrewise bounded framed bordisms with frames. -/
noncomputable def liftedFibFrame (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrFibGamma n n)).obj m).obj K ⊗
        liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace) ⟶
      ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).obj K :=
  liftSSet.pairing (PBordFrFibGamma.frame (n := n) (d := n) E m K)

/-- The lifted pairing commutes with the simplicial structure maps. -/
theorem liftedFibFrame_map (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K') :
    ((liftGamma.{w} (PBordFrFibGamma n n)).obj m).map g ▷ _ ≫ liftedFibFrame n E m K' =
      liftedFibFrame n E m K ≫
        ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).map g := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f => f.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrFibGamma.frame_map (E := E) m g))

/-- The lifted pairing commutes with the maps induced by pointed maps. -/
theorem liftedFibFrame_app (m m' : SegalGamma) (f : m ⟶ m')
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrFibGamma n n)).map f).app K ▷ _ ≫ liftedFibFrame n E m' K =
      liftedFibFrame n E m K ≫
        ((liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f).app K := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f' => f'.app c (ULift.down p.1, ULift.down p.2))
    (PBordFrFibGamma.frame_app (E := E) f K))

/-- The lifted pairing does not change when the group acts on both arguments. -/
theorem liftedFibFrame_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))).obj c)
    (x : (((liftGamma.{w} (PBordFrFibGamma n n)).obj m).obj K).obj c)
    (s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c) :
    (liftedFibFrame n E m K).app c (smulApp _ _ g x, smulApp _ _ g s) =
      (liftedFibFrame n E m K).app c (x, s) :=
  congrArg ULift.up
    (PBordFrFibGamma.frame_smulApp m K c (ULift.down g) (ULift.down x) (ULift.down s))

/-- The map of Remark 2.4.19 on the bordism category `B`: the map `k` from the lifted fibrewise
bounded `(X, E)`-bordisms exhibits `B` as a completion of them, or, before completion, as these
bordisms up to levelwise weak equivalence. A functor out of `B` is restricted along `k`, and then
along each orthonormal frame of `E` to the framed bordisms. A simplex `T` goes to the equivariant
family that sends a simplex `β` of lifted frames to `M ↦ T (k (M, β))`, the framed bordism `M`
getting its structure from `β`. That it is a weak equivalence is part of the statement
`tangential_cobordism_hypothesis_any_universe`.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the map of Remark 2.4.19 alone, no equivalence asserted, on spaces of objects; Bord^(X,E)_n is any completion B of fibrewise bounded bordisms, or these uncompleted up to levelwise equivalence; C∼ is the framed theories with their action; C is any Γ-object; frames by extended simplices. -/
noncomputable def liftedEvalFramesAlong {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (_hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun B C).core ⟶
      (equivariantHom
          (liftSSet.{w}
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
          (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace))
          (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core).toSSet :=
  (funPrecomp k C).app (op (zeroIndex n)) ≫ equivariantHom.curry
    (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (symmMonoidalFun.pair (liftedFibFrame n E) (liftedFibFrame_map n E) (liftedFibFrame_app n E) C)
    fun c T g β => symmMonoidalFun.pair_smulApp
      (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
      (liftedFibFrame n E) (liftedFibFrame_map n E) (liftedFibFrame_app n E)
      (liftedFibFrame_smulApp n E) C c T g β

end Frames

end CobordismLurie
