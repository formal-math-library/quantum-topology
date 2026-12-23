import Canon.CobordismLurie.LiftedFramed
import Canon.CobordismLurie.LiftedTangential
import Canon.Lemmas.Bordism.Higher.FrameRestriction
import Canon.Lemmas.Bordism.Higher.FramedAction
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentPairing
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.MonoidalFunEval

/-!
# Values of lifted theories on fibrewise bounded bordisms at the framed point

The value at the framed point of a rotated theory, and of the restriction of a theory along a
frame, for theories on lifted fibrewise bounded bordisms.

## Main results

* `CobordismLurie.liftedEvalFibPoint_smul`: a rotated theory takes at the point the value
  of the theory at the point with the inverse rotation of the framing.
* `CobordismLurie.liftedEvalFibPoint_evalFramesAlong`: at a frame, restriction along the
  frames takes at the point the value at the point with the structure of that frame.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace CobordismLurie

variable {n : ℕ}

/-- Restricting along `k` and evaluating at an object is evaluating at the image of the object. -/
theorem evalObj_comp_funPrecomp {A B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (k : A ⟶ B)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (p : (A.obj (1 : ℕ)).Obj) :
    (funPrecomp k C).app (op (zeroIndex n)) ≫ symmMonoidalFun.evalObj C p =
      symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ)) p) := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt (Functor.uncurry.map k ▷ _) _ _

/-- The translate of a lifted theory by a matrix `g` takes at the framed point the value of the
theory at the point with its framing changed by `g⁻¹`. -/
theorem liftedEvalFibPoint_smul (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (Δ : SimplexCategoryᵒᵖ)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordFrFibGamma n n)) C).core.obj Δ) :
    (liftedEvalFibPoint _ C).app Δ
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Matrix.orthogonalGroup (Fin n) ℝ))) _ (ULift.up (ContinuousMap.const _ g)) Z) =
      (symmMonoidalFun.evalObj (A := liftGamma.{w} (PBordFrFibGamma n n)) C
        (ULift.up (FibStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
          (objMap ((PBordFrGamma.toFib n n).app (1 : ℕ))
            (HigherBord.PBordFrGamma.point n))))).app Δ Z :=
  symmMonoidalFun.evalObj_smul
    (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))
    (liftGamma.{w} (PBordFrFibGamma n n)) C (ULift.up (ContinuousMap.const _ g)) _ Δ Z

/-- A matrix other than the unit moves the value at the point of the identity theory. -/
theorem liftedEvalFibPoint_smul_id_ne {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ≠ 1) :
    (liftedEvalFibPoint _
        (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
        (smulApp (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
            (Matrix.orthogonalGroup (Fin n) ℝ))) _
          (ULift.up (ContinuousMap.const _ g)) (symmMonoidalFun.ofNatTrans (𝟙 _))) ≠
      (liftedEvalFibPoint _
        (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 _)) := by
  intro h
  have h1 := liftedEvalFibPoint_smul (liftGamma.{w} (PBordFrFibGamma n n)) g (op ⦋0⦌)
    (symmMonoidalFun.ofNatTrans (𝟙 _))
  have h2 := (symmMonoidalFun.evalObj_app_ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma n n)))
    (ULift.up (FibStrTuple.rotate (ContinuousMap.const (ExtSimplex 0) g⁻¹)
      (objMap ((PBordFrGamma.toFib n n).app (1 : ℕ))
        (HigherBord.PBordFrGamma.point n))))).symm.trans
    ((h1.symm.trans h).trans (symmMonoidalFun.evalObj_app_ofNatTrans _ _))
  exact PBordFrGamma.rotate_point_ne n (inv_ne_one.2 hg)
    (Subtype.ext (congrArg Subtype.val (congrArg ULift.down h2) :))

variable {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- At a constant frame `b`, the restriction of a theory along the frames takes at the framed
point the value of the theory at the point with the structure of `b`. -/
theorem liftedEvalFibPoint_evalFramesAlong {B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (b : Bundle.OrthonormalFrameB n E)
    (c : SimplexCategoryᵒᵖ) (T : (symmMonoidalFun B C).core.obj c) :
    (liftedEvalFibPoint _ C).app c
        (((liftedEvalFramesAlong n E k hk C).app c T).1.app c (𝟙 c)
          (ULift.up (ContinuousMap.const _ b))) =
      (symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ))
        (ULift.up (objMap
          ((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ))
          (HigherBord.PBordStrGamma.point b.proj b.basis))))).app c T := by
  let s : (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
      (Bundle.orthonormalFrameBundle n E).TotalSpace)) _⦋0⦌ :=
    ULift.up (ContinuousMap.const _ b)
  let p : ((liftGamma.{w} (PBordFrFibGamma n n)).obj (1 : ℕ)).Obj :=
    ULift.up (objMap ((PBordFrGamma.toFib n n).app (1 : ℕ)) (HigherBord.PBordFrGamma.point n))
  have hβ : (SSet.yonedaEquiv.symm
      ((ULift.up (ContinuousMap.const _ b)) :
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop
          (Bundle.orthonormalFrameBundle n E).TotalSpace)).obj c) :
      SSet.stdSimplex.obj c.unop ⟶ _) = SSet.const s := by
    apply SSet.yonedaEquiv.injective
    exact (Equiv.apply_symm_apply _ _).trans rfl
  have hp : (liftedFibFrame.{w} n E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌) (p, s) =
      ULift.up (objMap ((PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n).app (1 : ℕ))
        (HigherBord.PBordStrGamma.point b.proj b.basis)) :=
    congrArg ULift.up (Subtype.ext (congrArg Subtype.val (StableStrTuple.frame_point b) :))
  change (liftedEvalFibPoint _ C).app c
        ((symmMonoidalFun.pair (liftedFibFrame n E)
    (liftedFibFrame_map n E) (liftedFibFrame_app n E) C).app c
    ((symmMonoidalFun (liftGamma.{w}
      (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.map (𝟙 c)
        (((funPrecomp k C).app (op (zeroIndex n))).app c T), _)) = _
  erw [Functor.map_id_apply]
  have eW := symmMonoidalFun.evalObj_eq (A := liftGamma.{w} (PBordFrFibGamma n n)) C p
  have eV := symmMonoidalFun.evalObj_eq
    (A := liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)) C
    ((liftedFibFrame.{w} n E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌) (p, s))
  refine Eq.trans ?_ (congrArg
    (fun q => (symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ)) q)).app c T) hp)
  refine Eq.trans ?_ (congrArg (fun f => f.app c T) (evalObj_comp_funPrecomp k C _))
  change (symmMonoidalFun.evalObj C p).app c _ =
    (symmMonoidalFun.evalObj C ((liftedFibFrame.{w} n E (1 : ℕ) (op (zeroIndex n))).app (op ⦋0⦌)
      (p, s))).app c (((funPrecomp k C).app (op (zeroIndex n))).app c T)
  rw [eW, eV]
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (fun β => CoherentFamily.evalAt _ _ (CoherentFamily.pair _ β _)) hβ).trans ?_
  exact CoherentFamily.evalAt_pair_const _ s _ _ _

end CobordismLurie
