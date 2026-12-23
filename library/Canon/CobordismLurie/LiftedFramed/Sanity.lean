import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.FramedPoint.Sanity
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismLurie.Completion.Sanity
import Canon.CobordismLurie.Framed
import Canon.CobordismLurie.LiftedFramed
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismLurie.LiftedStructureGroup.Values
import Canon.Lemmas.HigherCat.KanReplacement
import Canon.Lemmas.HigherCat.MonoidalFunEval

/-!
# Tests for the evaluations at the framed point for targets in any universe

* Before completion the evaluation is restriction to the lifted uniformly bounded framed bordisms
  followed by evaluation at their point, gives on the identity theory the lifted point with its
  standard framing, not with the opposite one, and in the lowest universe is the evaluation of
  small theories.
* On a completion, given by `k`, it is restriction along `k` followed by the evaluation before
  completion, is natural in the category and in the target, and sends a strict theory to the
  image of the point; in the lowest universe it is the evaluation of small theories.
* The choice of the completion is harmless: two completions are compared by a levelwise weak
  equivalence that respects the evaluations. For `n = 0` a completion exists in every universe.
* With values in a constant category every simplex of the space is the value of a theory; for the
  one-point target, a symmetric monoidal `(∞, n)`-category with duals, both evaluations are weak
  equivalences.
-/

namespace CobordismLurie.LiftedFramedSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

universe w

variable {n : ℕ} {B B' C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- In the lowest universe the map to the lift is a levelwise weak equivalence. -/
theorem isWeakEquivalence_up (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((AnyUniverseSanity.up A).app m).app K) :=
  haveI : IsIso (((AnyUniverseSanity.up A).app m).app K) :=
    inferInstanceAs (IsIso (AnyUniverseSanity.liftSSetIso ((A.obj m).obj K)).inv)
  isWeakEquivalence_of_isIso _

/-- In the lowest universe the map from the lift is a levelwise weak equivalence. -/
theorem isWeakEquivalence_down (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((AnyUniverseSanity.down A).app m).app K) :=
  haveI : IsIso (((AnyUniverseSanity.down A).app m).app K) :=
    inferInstanceAs (IsIso (AnyUniverseSanity.liftSSetIso ((A.obj m).obj K)).hom)
  isWeakEquivalence_of_isIso _

/-- The inclusion of the lifted bounded bordisms among the lifted fibrewise bounded ones. -/
noncomputable def liftToFib (n : ℕ) :
    liftGamma.{w} (PBordFrGamma n n) ⟶ liftGamma.{w} (PBordFrFibGamma n n) :=
  Functor.whiskerRight (CobordismLurie.PBordFrGamma.toFib n n)
    ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w, 0})

/-! ### Before completion -/

/-- In the lowest universe evaluation before completion is the small evaluation along the map to
the lift. -/
theorem liftedEvalFibPoint_eq_small {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : IsSymmetricMonoidalComplete C) :
    liftedEvalFibPoint n C =
      evalFramedPointAlong (AnyUniverseSanity.up (PBordFrFibGamma n n))
        (Or.inr (isWeakEquivalence_up _)) C hC :=
  rfl

/-- Evaluation before completion is restriction to the lifted uniformly bounded framed bordisms
followed by evaluation at their lifted point. -/
theorem precomp_liftedEvalPoint_eq_liftedEvalFibPoint :
    (symmMonoidalFun.precomp (liftToFib.{w} n) C).app (op (zeroIndex n)) ≫ liftedEvalPoint n C =
      liftedEvalFibPoint n C := by
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := liftGamma.{w} (PBordFrFibGamma n n)) C
    _).symm
  refine (congrArg ((symmMonoidalFun.precomp (liftToFib.{w} n) C).app
      (op (zeroIndex n)) ≫ ·) (symmMonoidalFun.evalObj_eq
        (A := liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (PBordFrGamma.point n)))).trans ?_
  exact coherentNat.precomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- The theory of a natural transformation `F` takes at the point before completion the image of
the lifted point under `F`. -/
theorem liftedEvalFibPoint_ofNatTrans (F : liftGamma.{w} (PBordFrFibGamma n n) ⟶ C) :
    (liftedEvalFibPoint n C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      objMap (F.app (1 : ℕ)) (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
        (HigherBord.PBordFrGamma.point n))) :=
  symmMonoidalFun.evalObj_app_ofNatTrans F _

/-- The value of the identity theory of the lifted bordisms is the lift of a bordism with the
same intervals and the same graph as the framed point. -/
theorem down_liftedEvalFibPoint_id (n : ℕ) :
    (ULift.down ((liftedEvalFibPoint n (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma n n)))))).1 =
      (HigherBord.PBordFrGamma.point n).1 := by
  rw [liftedEvalFibPoint_ofNatTrans]
  rfl

/-- In dimension one the value of the identity theory at the point sends the tangent vector `1`
over the middle of the interval to `1`. -/
theorem mem_liftedEvalFibPoint_id_one :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
      ⟨PUnit.unit, WithLp.toLp 2 fun _ => 1⟩) : GraphInf (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) ∈
      (ULift.down ((liftedEvalFibPoint 1 (liftGamma.{w} (PBordFrFibGamma 1 1))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma 1 1)))))).1.2 0 := by
  rw [down_liftedEvalFibPoint_id]
  exact (HigherBord.PBordFrGamma.mem_point_graph 1 _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩

/-- In dimension two the value of the identity theory at the point sends the first coordinate
vector over the centre of the square to itself: the coordinates keep their order. -/
theorem mem_liftedEvalFibPoint_id_two :
    ((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, ![1, 0])),
      ⟨PUnit.unit, WithLp.toLp 2 ![1, 0]⟩) : GraphInf (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) ∈
      (ULift.down ((liftedEvalFibPoint 2 (liftGamma.{w} (PBordFrFibGamma 2 2))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma 2 2)))))).1.2 0 := by
  rw [down_liftedEvalFibPoint_id]
  exact (HigherBord.PBordFrGamma.mem_point_graph 2 _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩

/-- The value is not the lifted point with the opposite framing. -/
theorem liftedEvalFibPoint_id_ne_neg :
    (liftedEvalFibPoint 1 (liftGamma.{w} (PBordFrFibGamma 1 1))).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma 1 1)))) ≠
      ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib 1 1).app (1 : ℕ))
        (HigherBord.PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          PUnit.unit
          ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ)))) := by
  intro h
  have hz := mem_liftedEvalFibPoint_id_one.{w}
  rw [h] at hz
  have hz' := (HigherBord.PBordStrGamma.mem_point_graph _ _ _).1 hz
  have h4 := congrArg (fun e : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) => e.2 0) hz'.2.2.2
  simp at h4
  norm_num at h4

/-- In every dimension the value is not the empty bordism. -/
theorem down_liftedEvalFibPoint_id_nonempty (n : ℕ) :
    ((ULift.down ((liftedEvalFibPoint n (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma n n)))))).1.2 0).Nonempty := by
  rw [down_liftedEvalFibPoint_id]
  exact FramedPointSanity.point_nonempty n

/-- In every positive dimension the graph of the value is not the unit cube with the opposite
framing. -/
theorem down_liftedEvalFibPoint_id_ne_opposite (n : ℕ) (hn : 1 ≤ n) :
    (ULift.down ((liftedEvalFibPoint n (liftGamma.{w} (PBordFrFibGamma n n))).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (𝟙 (liftGamma.{w} (PBordFrFibGamma n n)))))).1.2 0 ≠
      (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
        (fun _ : Fin n => IntSimplex.unitFamily 0 0) PUnit.unit
        ((LinearEquiv.neg ℝ).trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)).graphInf := by
  rw [down_liftedEvalFibPoint_id]
  exact fun h => FramedPointSanity.point_ne_opposite n hn h.symm

/-! ### On a completion -/

/-- For `n = 0` a completion of the lifted fibrewise bounded bordisms exists in every universe. -/
theorem exists_completion_zero :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} 0)
      (k : liftGamma.{w} (PBordFrFibGamma 0 0) ⟶ B), IsCompletionOfGamma k :=
  let ⟨B, i, hi⟩ := exists_isCompletion_app_zero (liftGamma.{w} (PBordFrFibGamma 0 0))
  ⟨B, i, _, 𝟙 _, i, Category.id_comp i, fun _ _ => isWeakEquivalence_id _, hi⟩

/-- Evaluation on a completion is evaluation at the image of the lifted point. -/
theorem liftedEvalFramedPointAlong_eq_evalObj (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) :
    liftedEvalFramedPointAlong k hk C = symmMonoidalFun.evalObj C (objMap (k.app (1 : ℕ))
      (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
        (HigherBord.PBordFrGamma.point n)))) :=
  evalObj_comp_funPrecomp k C _

/-- Evaluating along `k` is restricting a theory to the lifted framed bordisms along `k` and
evaluating at the lifted point. -/
theorem precomp_liftedEvalPoint_eq (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) :
    (symmMonoidalFun.precomp (liftToFib.{w} n ≫ k) C).app (op (zeroIndex n)) ≫
        liftedEvalPoint n C =
      liftedEvalFramedPointAlong k hk C := by
  rw [liftedEvalFramedPointAlong_eq_evalObj]
  refine Eq.trans ?_ (symmMonoidalFun.evalObj_eq (A := B) C _).symm
  refine (congrArg ((symmMonoidalFun.precomp (liftToFib.{w} n ≫ k) C).app
      (op (zeroIndex n)) ≫ ·) (symmMonoidalFun.evalObj_eq
        (A := liftGamma.{w} (PBordFrGamma n n)) C (ULift.up (PBordFrGamma.point n)))).trans ?_
  exact coherentNat.precomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- In the lowest universe evaluation along `k` is the small evaluation along the restriction of
`k` to the small bordisms. -/
theorem liftedEvalFramedPointAlong_eq_small {B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (k : liftGamma.{0} (PBordFrFibGamma n n) ⟶ B) (hk : IsCompletionOfGamma k)
    (hC : IsSymmetricMonoidalComplete C) :
    liftedEvalFramedPointAlong k hk C =
      evalFramedPointAlong (AnyUniverseSanity.up (PBordFrFibGamma n n) ≫ k)
        (Or.inl (CompletionSanity.of_levelwise_comp _ (isWeakEquivalence_up _) hk)) C hC := by
  rw [liftedEvalFramedPointAlong_eq_evalObj]
  unfold evalFramedPointAlong
  exact congrArg (symmMonoidalFun.evalObj C) rfl

/-- In the lowest universe the small evaluation along a completion `k` is the lifted evaluation
along the composite of `k` with the isomorphism from the lifted bordisms. -/
theorem evalFramedPointAlong_eq_lifted {B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (k : PBordFrFibGamma n n ⟶ B) (hk : IsCompletionOfGamma k)
    (hC : IsSymmetricMonoidalComplete C) :
    evalFramedPointAlong k (Or.inl hk) C hC =
      liftedEvalFramedPointAlong (AnyUniverseSanity.down (PBordFrFibGamma n n) ≫ k)
        (CompletionSanity.of_levelwise_comp _ (isWeakEquivalence_down _) hk) C := by
  rw [liftedEvalFramedPointAlong_eq_evalObj]
  unfold evalFramedPointAlong
  exact congrArg (symmMonoidalFun.evalObj C) rfl

/-- Evaluation is natural in the category of bordisms: along `k ≫ g` it is restriction along `g`
followed by evaluation along `k`. -/
theorem precomp_liftedEvalFramedPointAlong (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) (g : B ⟶ B') (hkg : IsCompletionOfGamma (k ≫ g)) :
    (symmMonoidalFun.precomp g C).app (op (zeroIndex n)) ≫ liftedEvalFramedPointAlong k hk C =
      liftedEvalFramedPointAlong (k ≫ g) hkg C := by
  rw [liftedEvalFramedPointAlong_eq_evalObj, liftedEvalFramedPointAlong_eq_evalObj,
    symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- Evaluation is natural in the target. -/
theorem postcomp_liftedEvalFramedPointAlong (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) (G : C ⟶ C') :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun B C).core ⟶ (symmMonoidalFun B C').core) ≫
        liftedEvalFramedPointAlong k hk C' =
      liftedEvalFramedPointAlong k hk C ≫ (G.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [liftedEvalFramedPointAlong_eq_evalObj, liftedEvalFramedPointAlong_eq_evalObj,
    symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  exact coherentNat.postcomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- The choice of the completion is harmless: a map over the bordisms between two completions is
a weak equivalence at every level, and evaluation along the first is restriction along it followed
by evaluation along the second. -/
theorem liftedEvalFramedPointAlong_completion_unique
    (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B) (hk : IsCompletionOfGamma k)
    (k' : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B') (hk' : IsCompletionOfGamma k')
    (f : B ⟶ B') (hf : k ≫ f = k') :
    (∀ m K, IsWeakEquivalence ((f.app m).app K)) ∧
      (symmMonoidalFun.precomp f C).app (op (zeroIndex n)) ≫
          liftedEvalFramedPointAlong k hk C =
        liftedEvalFramedPointAlong k' hk' C := by
  refine ⟨CompletionSanity.isWeakEquivalence_between hk hk' f hf, ?_⟩
  subst hf
  exact precomp_liftedEvalFramedPointAlong k hk f hk'

/-- The functor of a natural transformation `F` takes at the framed point the image of the lifted
point under `k` and `F`. -/
theorem liftedEvalFramedPointAlong_ofNatTrans (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) (F : B ⟶ C) :
    (liftedEvalFramedPointAlong k hk C).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      objMap (F.app (1 : ℕ)) (objMap (k.app (1 : ℕ))
        (ULift.up (objMap ((CobordismLurie.PBordFrGamma.toFib n n).app (1 : ℕ))
          (HigherBord.PBordFrGamma.point n)))) := by
  rw [liftedEvalFramedPointAlong_eq_evalObj]
  exact symmMonoidalFun.evalObj_app_ofNatTrans F _

/-- With values in the constant category on a space `K` of the universe `w`, the constant theory
at a simplex of `K` takes that simplex as its value at the framed point: every object, and every
loop at an object such as an automorphism, is the value of a theory. -/
theorem constMap_liftedEvalFramedPointAlong (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B)
    (hk : IsCompletionOfGamma k) (K : SSet.{w}) :
    symmMonoidalFun.constMap B K ≫ liftedEvalFramedPointAlong k hk (constSSetGamma n K) = 𝟙 K := by
  rw [liftedEvalFramedPointAlong_eq_evalObj, symmMonoidalFun.evalObj_eq]
  ext q x
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply x)
  rfl

/-- For the one-point target, a symmetric monoidal `(∞, n)`-category with duals, evaluation at
the framed point, before completion and along a completion, is a weak equivalence. -/
theorem isWeakEquivalence_liftedEval_point
    (k : liftGamma.{w} (PBordFrFibGamma n n) ⟶ B) (hk : IsCompletionOfGamma k) :
    IsSymmetricMonoidalComplete (AnyUniverseSanity.pointTarget.{w} n) ∧
      HasDuals (AnyUniverseSanity.pointTarget.{w} n) ∧
        IsWeakEquivalence (liftedEvalFibPoint n (AnyUniverseSanity.pointTarget.{w} n)) ∧
        IsWeakEquivalence
          (liftedEvalFramedPointAlong k hk (AnyUniverseSanity.pointTarget.{w} n)) := by
  refine ⟨(AnyUniverseSanity.isWeakEquivalence_liftedEvalPoint_point n).1,
    (AnyUniverseSanity.isWeakEquivalence_liftedEvalPoint_point n).2.1, ?_, ?_⟩
  · have : IsIso (liftedEvalFibPoint n (AnyUniverseSanity.pointTarget.{w} n)) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
      rw [isIso_iff_bijective]
      exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
        ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
          Subsingleton.elim (α := PUnit.{w + 1}) _ _⟩⟩
    exact isWeakEquivalence_of_isIso _
  · have : IsIso (liftedEvalFramedPointAlong k hk (AnyUniverseSanity.pointTarget.{w} n)) := by
      refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
      rw [isIso_iff_bijective]
      exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
        ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
          Subsingleton.elim (α := PUnit.{w + 1}) _ _⟩⟩
    exact isWeakEquivalence_of_isIso _

end CobordismLurie.LiftedFramedSanity
