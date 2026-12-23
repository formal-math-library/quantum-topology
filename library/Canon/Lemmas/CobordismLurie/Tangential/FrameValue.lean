import Canon.Bordism.Higher.FrameEvaluation
import Canon.Bordism.Higher.PointEvaluation
import Canon.Lemmas.Bordism.Higher.FrameRestriction

/-!
# The value at the point of the restriction of a field theory at a frame

A simplex of field theories on bordisms with an `(X, E)`-structure, restricted to the framed
bordisms at a constant frame and then evaluated at the point, is that simplex evaluated at the
point with the structure of the frame.

## Main results

* `CobordismLurie.evalPoint_evalFrames_const`: this equation in every simplicial degree.
-/

open CategoryTheory Simplicial Bundle HigherCat HigherBord

namespace CobordismLurie

/-- A simplex of field theories with an `(X, E)`-structure, sent to the equivariant maps from
the frames, read at the constant frame `b` over `x` and evaluated at the framed point, is its
value at the point with the structure of that frame. -/
theorem evalPoint_evalFrames_const {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (b : OrthonormalFrameB n E)
    (k : SimplexCategoryᵒᵖ)
    (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k) :
    (PBordFrGamma.evalPoint n C).app k
        (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
          (ContinuousMap.const _ b)) =
      (PBordStrGamma.evalPoint b.proj b.basis C).app k T := by
  let s : (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)) _⦋0⦌ :=
    ContinuousMap.const _ b
  have hβ : (SSet.yonedaEquiv.symm
      ((ContinuousMap.const _ b : C(ExtSimplex k.unop.len, OrthonormalFrameB n E)) :
        (ContinuousMap.yonedaPresheaf extSimplexTop (OrthonormalFrameB n E)).obj k) :
      SSet.stdSimplex.obj k.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  change (symmMonoidalFun.evalObj C (PBordFrGamma.point n)).app k
      ((symmMonoidalFun.pair (PBordFrGamma.frame E)
        (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
        C).app k
        ((symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.map (𝟙 k) T,
          _)) = (symmMonoidalFun.evalObj C (PBordStrGamma.point b.proj b.basis)).app k T
  rw [Functor.map_id_apply, symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  refine congrArg SSet.yonedaEquiv ?_
  refine
    (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β T.1)) hβ).trans ?_
  refine (CoherentFamily.evalAt_pair_const _ s _ _ T.1).trans ?_
  exact congrArg (fun p => CoherentFamily.evalAt _ p T.1)
    (Prod.ext (StableStrTuple.frame_point b) rfl)

end CobordismLurie
