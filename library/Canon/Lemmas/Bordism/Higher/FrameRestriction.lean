/-
Lemmas on the restriction of field theories along frames.
-/
import Canon.Bordism.Higher.FrameRestriction
import Canon.Bordism.Higher.FramedPoint

/-!
# Lemmas on the restriction of field theories along frames

The framed point with the structure of a frame is the point with the `(X, E)`-structure of
that frame; the standard frame of the trivial bundle over a point changes nothing, so that
the restriction of a framed field theory at the standard frame is the field theory itself;
and the value of the restriction of a field theory at a frame on a framed bordism is the
value of the field theory on that bordism with the structure of the frame.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle

namespace HigherBord

open HigherCat

variable {n d l m : ℕ} {k : Fin d → ℕ}

section Standard

/-- The standard frame of the trivial bundle with fibre `ℝ^n` over a point. -/
noncomputable def standardFrame (n : ℕ) :
    OrthonormalFrameB n (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
  OrthonormalFrameB.mk PUnit.unit (EuclideanSpace.basisFun (Fin n) ℝ)

/-- The family of maps of the constant family at the standard frame is the identity. -/
theorem frameTotal_standardFrame :
    frameTotal (fun _ : ExtSimplex l => standardFrame n) = fun p => p.2 := by
  funext p
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change (EuclideanSpace.basisFun (Fin n) ℝ).repr.symm p.2.snd = p.2.snd
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  exact (EuclideanSpace.basisFun_repr (Fin n) ℝ p.2.snd i).symm

/-- The constant simplex at the standard frame does not change a simplex of framed
bordisms. -/
theorem StableStrTuple.frame_standardFrame
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n d m k l) :
    p.frame (ContinuousMap.const (ExtSimplex l) (standardFrame n)) = p :=
  (StableStrTuple.postcomp_congr frameTotal_standardFrame _ isFibrewiseIso_snd p).trans
    (StableStrTuple.postcomp_snd p)

/-- The restriction of a framed field theory along the frames of the trivial bundle over a
point is, at the standard frame, the field theory itself. -/
theorem PBordStrGamma.restrictFrames_app_standardFrame
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordFrGamma n n) A).Obj) :
    (PBordStrGamma.restrictFrames
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) Z).app (op ⦋0⦌)
        (ContinuousMap.const _ (standardFrame n)) = Z :=
  symmMonoidalFun.restrict_app_of_id
    (PBordFrGamma.frame (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K) Z
    (ContinuousMap.const _ (standardFrame n))
    (fun _ _ _ x => StableStrTuple.frame_standardFrame x)

end Standard

section Values

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The value on a framed bordism `x` of the restriction of a field theory `Z` at a frame
`b` is the value of `Z` on `x` with the `(X, E)`-structure of the frame `b`. -/
theorem PBordStrGamma.evalAt_restrictFrames {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (b : C(ExtSimplex 0, OrthonormalFrameB n E)) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    (symmMonoidalFun.evalAt A K x).app (op ⦋0⦌)
        ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) b) =
      (symmMonoidalFun.evalAt A K (StableStrTuple.frame b x)).app (op ⦋0⦌) Z :=
  symmMonoidalFun.evalAt_restrict (PBordFrGamma.frame E)
    (fun m _ _ g => PBordFrGamma.frame_map m g) (fun _ _ f K => PBordFrGamma.frame_app f K)
    Z b K x

/-- The framed point with the structure of a frame `b` is the point with the
`(X, E)`-structure of `b`. -/
theorem StableStrTuple.frame_point (b : OrthonormalFrameB n E) :
    StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) b) (PBordFrGamma.point n) =
      PBordStrGamma.point b.proj b.basis := by
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact (Set.range_comp _ _).symm

/-- The value at the point of the restriction of a field theory `Z` at a frame `b` is the
value of `Z` at the point with the `(X, E)`-structure of `b`. -/
theorem PBordStrGamma.evalObj_restrictFrames {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) A).Obj)
    (b : OrthonormalFrameB n E) :
    (symmMonoidalFun.evalObj A (PBordFrGamma.point n)).app (op ⦋0⦌)
        ((PBordStrGamma.restrictFrames Z).app (op ⦋0⦌) (ContinuousMap.const _ b)) =
      (symmMonoidalFun.evalObj A (PBordStrGamma.point b.proj b.basis)).app (op ⦋0⦌) Z := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq, ← StableStrTuple.frame_point]
  exact PBordStrGamma.evalAt_restrictFrames Z (ContinuousMap.const _ b) (op (zeroIndex n))
    (PBordFrGamma.point n)

end Values

end HigherBord
