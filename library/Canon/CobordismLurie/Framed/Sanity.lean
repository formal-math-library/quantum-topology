import Canon.CobordismLurie.Framed
import Canon.Bordism.Higher.BoundaryTheory
import Canon.CobordismLurie.AnyUniverse.Sanity
import Canon.CobordismLurie.Completion.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.CobordismLurie.Framed.Indiscrete
import Canon.Lemmas.HigherCat.GammaMonoidComplete

/-!
# Tests for the evaluation at the framed point along a map of bordisms

The evaluation is the library's evaluation of framed field theories after restriction along `k`,
is natural in the category and in the target; on the identity theory of a completion it gives
the image of the point. With values in indiscrete categories, which tell any two objects apart,
the object evaluated is the point with its standard framing, not with the opposite one and with
the coordinates in their order, every object is a value, and into the one-point category with
duals it is a weak equivalence.  In every dimension the object evaluated is exactly the open unit
cube at the origin of `ℝ^∞`, framed by its coordinates, and nothing else.  The choice of the
bordism category is harmless: two completions are compared by a levelwise weak equivalence that
respects the evaluations, and a presentation before completion gives, followed by a completion,
the evaluation on a completion.
-/

namespace CobordismLurie.FramedSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

variable {n : ℕ} {B B' C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Evaluating along `k` is restricting a theory to the framed bordisms along `k` and evaluating
at the point. -/
theorem precomp_evalPoint_eq_evalFramedPointAlong (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun.precomp (CobordismLurie.PBordFrGamma.toFib n n ≫ k) C).app
        (op (zeroIndex n)) ≫ HigherBord.PBordFrGamma.evalPoint n C =
      evalFramedPointAlong k hk C hC := by
  rw [evalFramedPointAlong, HigherBord.PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- Evaluation is natural in the category of bordisms: along `k ≫ g` it is restriction along `g`
followed by evaluation along `k`. -/
theorem precomp_evalFramedPointAlong (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) (g : B ⟶ B')
    (hkg : IsCompletionOfGamma (k ≫ g) ∨ ∀ m K, IsWeakEquivalence (((k ≫ g).app m).app K))
    (hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun.precomp g C).app (op (zeroIndex n)) ≫ evalFramedPointAlong k hk C hC =
      evalFramedPointAlong (k ≫ g) hkg C hC := by
  rw [evalFramedPointAlong, evalFramedPointAlong, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact coherentNat.precomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- The choice of the completion is harmless: a map over the bordisms between two completions is
a weak equivalence at every level, and evaluation along the first is restriction along it followed
by evaluation along the second. -/
theorem evalFramedPointAlong_completion_unique (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k) (k' : PBordFrFibGamma n n ⟶ B') (hk' : IsCompletionOfGamma k')
    (f : B ⟶ B') (hf : k ≫ f = k') (hC : IsSymmetricMonoidalComplete C) :
    (∀ m K, IsWeakEquivalence ((f.app m).app K)) ∧
      (symmMonoidalFun.precomp f C).app (op (zeroIndex n)) ≫
          evalFramedPointAlong k (Or.inl hk) C hC =
        evalFramedPointAlong k' (Or.inl hk') C hC := by
  refine ⟨CompletionSanity.isWeakEquivalence_between hk hk' f hf, ?_⟩
  subst hf
  exact precomp_evalFramedPointAlong k (Or.inl hk) f (Or.inl hk') hC

/-- The presentation before completion is harmless: followed by a completion it is a completion,
on which evaluation is restriction followed by the evaluation before completion. -/
theorem evalFramedPointAlong_completion_after (k : PBordFrFibGamma n n ⟶ B)
    (hk : ∀ m K, IsWeakEquivalence ((k.app m).app K)) (i : B ⟶ B') (hi : IsCompletionOfGamma i)
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ h : IsCompletionOfGamma (k ≫ i),
      (symmMonoidalFun.precomp i C).app (op (zeroIndex n)) ≫
          evalFramedPointAlong k (Or.inr hk) C hC =
        evalFramedPointAlong (k ≫ i) (Or.inl h) C hC :=
  ⟨CompletionSanity.of_levelwise_comp k hk hi,
    precomp_evalFramedPointAlong k (Or.inr hk) i _ hC⟩

/-- Evaluation is natural in the target. -/
theorem postcomp_evalFramedPointAlong (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) (G : C ⟶ C')
    (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C') :
    (coherentNat.postcomp _ (Functor.uncurry.map G) :
        (symmMonoidalFun B C).core ⟶ (symmMonoidalFun B C').core) ≫
        evalFramedPointAlong k hk C' hC' =
      evalFramedPointAlong k hk C hC ≫ (G.app (1 : ℕ)).app (op (zeroIndex n)) := by
  rw [evalFramedPointAlong, evalFramedPointAlong, symmMonoidalFun.evalObj_eq,
    symmMonoidalFun.evalObj_eq]
  exact coherentNat.postcomp_evalAt _ (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) _

/-- The functor of a natural transformation `F` takes at the framed point the image of the point
under the inclusion, `k` and `F`. -/
theorem evalFramedPointAlong_ofNatTrans (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) (F : B ⟶ C)
    (hC : IsSymmetricMonoidalComplete C) :
    (evalFramedPointAlong k hk C hC).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      objMap (F.app (1 : ℕ))
        (objMap ((CobordismLurie.PBordFrGamma.toFib n n ≫ k).app (1 : ℕ))
          (HigherBord.PBordFrGamma.point n)) := by
  rw [evalFramedPointAlong, symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- On a completion `B` of the bordisms, the identity theory of `B` takes at `∗` the image of the
framed point in `B`. -/
theorem evalFramedPointAlong_id_of_completion (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k) (hB : IsSymmetricMonoidalComplete B) :
    (evalFramedPointAlong k (Or.inl hk) B hB).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 B)) =
      objMap ((CobordismLurie.PBordFrGamma.toFib n n ≫ k).app (1 : ℕ))
        (HigherBord.PBordFrGamma.point n) :=
  evalFramedPointAlong_ofNatTrans k (Or.inl hk) (𝟙 B) hB

/-- In dimension one the object evaluated sends the tangent vector `1` over the middle of the
interval to `1`: a theory into the indiscrete category on propositions that says of every object
whether it does so exists and takes at `∗` the value true. -/
theorem evalFramedPointAlong_tangent_one :
    ∃ Z : (symmMonoidalFun (PBordFrFibGamma 1 1) (constSSetGamma 1 (nerve (Codiscrete Prop)))).Obj,
      (∀ p,
        (symmMonoidalFun.evalObj (constSSetGamma 1 (nerve (Codiscrete Prop))) p).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk
          (((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
          ⟨PUnit.unit, WithLp.toLp 2 fun _ => 1⟩) : GraphInf (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) ∈ p.1.2 0))) ∧
      (evalFramedPointAlong (𝟙 (PBordFrFibGamma 1 1))
        (Or.inr fun _ _ => isWeakEquivalence_id _) (constSSetGamma 1 (nerve (Codiscrete Prop)))
        (isSymmetricMonoidalComplete_indiscrete 1 Prop)).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk True) := by
  obtain ⟨Z, hZ⟩ := exists_indiscreteTheory (PBordFrFibGamma 1 1) (T := Prop) fun p =>
    (((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)),
      ⟨PUnit.unit, WithLp.toLp 2 fun _ => 1⟩) : GraphInf (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) ∈ p.1.2 0)
  refine ⟨Z, hZ, (hZ _).trans (congrArg (fun P => nerveEquiv.symm (Codiscrete.mk P)) (eq_true ?_))⟩
  exact (HigherBord.PBordFrGamma.mem_point_graph 1 _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩

/-- In dimension two the object evaluated sends the first coordinate vector over the centre of
the square to itself: the coordinates keep their order. -/
theorem evalFramedPointAlong_tangent_two :
    ∃ Z : (symmMonoidalFun (PBordFrFibGamma 2 2) (constSSetGamma 2 (nerve (Codiscrete Prop)))).Obj,
      (∀ p,
        (symmMonoidalFun.evalObj (constSSetGamma 2 (nerve (Codiscrete Prop))) p).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk (((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, ![1, 0])),
          ⟨PUnit.unit, WithLp.toLp 2 ![1, 0]⟩) : GraphInf (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) ∈ p.1.2 0))) ∧
      (evalFramedPointAlong (𝟙 (PBordFrFibGamma 2 2))
        (Or.inr fun _ _ => isWeakEquivalence_id _) (constSSetGamma 2 (nerve (Codiscrete Prop)))
        (isSymmetricMonoidalComplete_indiscrete 2 Prop)).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk True) := by
  obtain ⟨Z, hZ⟩ := exists_indiscreteTheory (PBordFrFibGamma 2 2) (T := Prop) fun p =>
    (((((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, ![1, 0])),
      ⟨PUnit.unit, WithLp.toLp 2 ![1, 0]⟩) : GraphInf (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) 2 0) ∈ p.1.2 0)
  refine ⟨Z, hZ, (hZ _).trans (congrArg (fun P => nerveEquiv.symm (Codiscrete.mk P)) (eq_true ?_))⟩
  exact (HigherBord.PBordFrGamma.mem_point_graph 2 _).2 ⟨rfl, fun _ => by norm_num, rfl, rfl⟩

/-- In every dimension the object evaluated is the open unit cube at the origin of `ℝ^∞`, framed
by its coordinates, and nothing else: a theory into the indiscrete category on propositions that
says of every object whether it is this cube takes at `∗` the value true. -/
theorem evalFramedPointAlong_cube (n : ℕ) :
    ∃ Z : (symmMonoidalFun (PBordFrFibGamma n n) (constSSetGamma n (nerve (Codiscrete Prop)))).Obj,
      (∀ p,
        (symmMonoidalFun.evalObj (constSSetGamma n (nerve (Codiscrete Prop))) p).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk (∀ z : GraphInf (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0, z ∈ p.1.2 0 ↔
          z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
            z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩))) ∧
      (evalFramedPointAlong (𝟙 (PBordFrFibGamma n n))
        (Or.inr fun _ _ => isWeakEquivalence_id _) (constSSetGamma n (nerve (Codiscrete Prop)))
        (isSymmetricMonoidalComplete_indiscrete n Prop)).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk True) := by
  obtain ⟨Z, hZ⟩ := exists_indiscreteTheory (PBordFrFibGamma n n) (T := Prop) fun p =>
    ∀ z : GraphInf (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n 0, z ∈ p.1.2 0 ↔
      z.1.1.1 = 0 ∧ (∀ i, 0 < z.1.1.2.1 i ∧ z.1.1.2.1 i < 1) ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨PUnit.unit, WithLp.toLp 2 z.1.2.2⟩
  refine ⟨Z, hZ, (hZ _).trans (congrArg (fun P => nerveEquiv.symm (Codiscrete.mk P)) (eq_true ?_))⟩
  exact fun z => HigherBord.PBordFrGamma.mem_point_graph n z

/-- The object evaluated is not the point with the opposite framing: some theory takes another
value there. -/
theorem exists_evalFramedPointAlong_ne_opposite :
    ∃ Z : (symmMonoidalFun (PBordFrFibGamma 1 1) (constSSetGamma 1 (nerve (Codiscrete Prop)))).Obj,
      (evalFramedPointAlong (𝟙 (PBordFrFibGamma 1 1))
        (Or.inr fun _ _ => isWeakEquivalence_id _) (constSSetGamma 1 (nerve (Codiscrete Prop)))
        (isSymmetricMonoidalComplete_indiscrete 1 Prop)).app (op ⦋0⦌) Z ≠
      (symmMonoidalFun.evalObj (constSSetGamma 1 (nerve (Codiscrete Prop)))
        (objMap ((CobordismLurie.PBordFrGamma.toFib 1 1).app (1 : ℕ))
          (HigherBord.PBordStrGamma.point (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
            PUnit.unit
            ((EuclideanSpace.basisFun (Fin 1) ℝ).map (LinearIsometryEquiv.neg ℝ))))).app
        (op ⦋0⦌) Z := by
  obtain ⟨Z, hZ, hv⟩ := evalFramedPointAlong_tangent_one
  refine ⟨Z, fun h => ?_⟩
  rw [hv, hZ] at h
  have hz := of_eq_true (congrArg Codiscrete.as (nerveEquiv.symm.injective h)).symm
  have hz' := (HigherBord.PBordStrGamma.mem_point_graph _ _ _).1 hz
  have h4 := congrArg (fun e : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) => e.2 0) hz'.2.2.2
  simp at h4
  norm_num at h4

/-- With values in an indiscrete category the constant theory at a simplex takes that simplex as
its value at the framed point: every object, and every loop at an object such as an automorphism,
is the value of a theory. -/
theorem constMap_evalFramedPointAlong (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) (T : Type)
    [Nonempty T] :
    symmMonoidalFun.constMap B (nerve (Codiscrete T)) ≫
        evalFramedPointAlong k hk (constSSetGamma n (nerve (Codiscrete T)))
          (isSymmetricMonoidalComplete_indiscrete n T) = 𝟙 _ := by
  rw [evalFramedPointAlong, symmMonoidalFun.evalObj_eq]
  ext q x
  refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply x)
  rfl

/-- The one-point category is symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_pointTarget (n : ℕ) :
    IsSymmetricMonoidalComplete (AnyUniverseSanity.pointTarget.{0} n) :=
  (AnyUniverseSanity.isWeakEquivalence_liftedEvalPoint_point n).1

/-- The one-point category is symmetric monoidal complete and has duals, and evaluation along
every `k` into it is a weak homotopy equivalence. -/
theorem isWeakEquivalence_evalFramedPointAlong_point (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) :
    HasDuals (AnyUniverseSanity.pointTarget.{0} n) ∧
      IsWeakEquivalence (evalFramedPointAlong k hk (AnyUniverseSanity.pointTarget.{0} n)
        (isSymmetricMonoidalComplete_pointTarget n)) := by
  refine ⟨(AnyUniverseSanity.isWeakEquivalence_liftedEvalPoint_point n).2.1, ?_⟩
  have : IsIso (evalFramedPointAlong k hk (AnyUniverseSanity.pointTarget.{0} n)
        (isSymmetricMonoidalComplete_pointTarget n)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun q => ?_)
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => (AnyUniverseSanity.subsingleton_core_pointTarget _ q).elim a b, fun y =>
      ⟨(symmMonoidalFun _ _).core.map (q.unop.const ⦋0⦌ 0).op (AnyUniverseSanity.pointTheory _),
        Subsingleton.elim (α := PUnit.{1}) _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

/-- The theory that sends everything to `0` in the symmetric monoidal category with objects the
integers and only identities. -/
def zeroIntegerTheory (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (symmMonoidalFun B ((gammaConst n).obj (AddCommMonCat.of ℤ))).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun m =>
        { app := fun _ => SSet.const (Y := discrete.obj (Fin (show ℕ from m) → ℤ)) fun _ => 0 }
      naturality := fun m m' f => by
        ext K q x
        refine funext fun j => ?_
        change (0 : ℤ) = gammaPush f.hom.toFun (fun _ => 0) j
        simp [gammaPush] }

/-- Into the integers with only identities, a symmetric monoidal complete target whose objects
lie in different components, the zero theory takes at `∗` the object `0`, which is not
equivalent to `1`. -/
theorem evalFramedPointAlong_zeroIntegerTheory (k : PBordFrFibGamma n n ⟶ B)
    (hk : IsCompletionOfGamma k ∨ ∀ m K, IsWeakEquivalence ((k.app m).app K)) :
    (evalFramedPointAlong k hk ((gammaConst n).obj (AddCommMonCat.of ℤ))
        (isSymmetricMonoidalComplete_gammaConst n ℤ)).app (op ⦋0⦌) (zeroIntegerTheory B) =
      gammaConst.ofElement n (op (zeroIndex n)) (0 : ℤ) ∧
    SSet.π₀.mk (gammaConst.ofElement n (op (zeroIndex n)) (0 : ℤ)) ≠
      SSet.π₀.mk (gammaConst.ofElement n (op (zeroIndex n)) (1 : ℤ)) := by
  refine ⟨(evalFramedPointAlong_ofNatTrans k hk _ _).trans rfl, fun h => ?_⟩
  have h1 := congrFun (congrArg (π₀DiscreteEquiv (Fin 1 → ℤ)) h) 0
  exact zero_ne_one h1

end CobordismLurie.FramedSanity
