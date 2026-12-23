import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationPairs
import Canon.Lemmas.StatementNotions.SpectralLocalisation.PushEvaluation

/-!
# Constant maps in the mapping object

A map `T ⟶ mappingFibration N W` has at a simplex of `N` the value of the map of pairs that it
comes from.  So for a left fibration `W` every point of `W` gives a constant map, and a constant map
stays constant along a map of bases.

## Main results

* `InfinityCat.mappingFibration.evalSimplex_uncurry`
* `InfinityCat.mappingFibration.exists_constantMap`
* `InfinityCat.mappingFibration.evalSimplex_pushSimplex_of_forall_eq`
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T : Over S}

/-- The value of a map to the mapping object at a simplex of `N` is that of the map of pairs. -/
theorem evalSimplex_uncurry (e : T ⟶ mappingFibration N W) {n : SimplexCategoryᵒᵖ}
    (p : (pullback T.hom N.hom).obj n) {P : T.left.obj n} {Q : N.left.obj n}
    (hP : (pullback.fst T.hom N.hom).app n p = P) (hQ : (pullback.snd T.hom N.hom).app n p = Q)
    (h : SSet.yonedaEquiv.symm Q ≫ N.hom =
      MappingSimplex.base (N := N) (W := W) (e.left.app n P)) :
    evalSimplex (N := N) (W := W) (e.left.app n P) (SSet.yonedaEquiv.symm Q) h =
      (uncurry e).left.app n p := by
  subst hP hQ
  let l := pullback.lift (f := (mappingFibration N W).hom) (g := N.hom)
    (pullback.fst T.hom N.hom ≫ e.left) (pullback.snd T.hom N.hom)
    (by rw [Category.assoc, Over.w e, pullback.condition])
  have hl' : l ≫ pullback.fst (mappingFibration N W).hom N.hom = pullback.fst _ _ ≫ e.left :=
    pullback.lift_fst _ _ _
  have hr' : l ≫ pullback.snd (mappingFibration N W).hom N.hom = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hl : (pullback.fst (mappingFibration N W).hom N.hom).app n (l.app n p) =
      e.left.app n ((pullback.fst T.hom N.hom).app n p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hl' n) p
  have hr : (pullback.snd (mappingFibration N W).hom N.hom).app n (l.app n p) =
      (pullback.snd T.hom N.hom).app n p :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hr' n) p
  have key : (uncurry e).left.app n p = evalSimplex (pairLeft (l.app n p)) (pairRight (l.app n p))
    (pairRight_hom _) := rfl
  exact (evalSimplex_congr hl.symm (congrArg SSet.yonedaEquiv.symm hr.symm)
    (h' := pairRight_hom _)).trans key.symm

/-- For a left fibration `W` every simplex of `W` gives a map from `N` with this value. -/
theorem exists_constantMap (N : Over S) (hW : SSet.leftFibrations W.hom) :
    ∃ c : W ⟶ mappingFibration N W, ∀ (n : SimplexCategoryᵒᵖ) (w : W.left.obj n)
      (Q : N.left.obj n) (h : SSet.yonedaEquiv.symm Q ≫ N.hom =
        MappingSimplex.base (N := N) (W := W) (c.left.app n w)),
      evalSimplex (N := N) (W := W) (c.left.app n w) (SSet.yonedaEquiv.symm Q) h = w := by
  obtain ⟨c, hc⟩ := exists_uncurry_eq (N := N) (W := W) hW
    (Over.homMk (pullback.fst W.hom N.hom) pullback.condition)
  refine ⟨c, fun n w Q h => ?_⟩
  have hQ := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hQ
  obtain ⟨p, hp, hp'⟩ := ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback W.hom
    N.hom).map ((evaluation _ _).obj n))).2.2 w Q
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w c) n) w).symm.trans hQ.symm)
  refine (evalSimplex_uncurry c p hp hp' h).trans ?_
  rw [hc]
  exact hp

/-- A constant map keeps its value along a map of bases. -/
theorem evalSimplex_pushSimplex_of_forall_eq {S' : SSet.{u}} {s : S' ⟶ S}
    (hs : IsDiscreteLeftFibration s) {N' W' : Over S'} (g : (Over.pullback s).obj N ⟶ N')
    (w : (Over.map s).obj W' ⟶ W) {n : SimplexCategoryᵒᵖ} {x : MappingSimplex N' W' n}
    {v : W'.left.obj n} (hx : ∀ Q h, evalSimplex x (SSet.yonedaEquiv.symm Q) h = v)
    (Q : N.left.obj n) (h : SSet.yonedaEquiv.symm Q ≫ N.hom = x.base ≫ s) :
    evalSimplex (pushSimplex hs g w x) (SSet.yonedaEquiv.symm Q) h = w.left.app n v := by
  have h' : (pullback.lift (SSet.yonedaEquiv.symm Q) x.base h ≫ g.left) ≫ N'.hom = x.base :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w g)).trans (pullback.lift_snd _ _ _))
  refine (evalSimplex_pushSimplex hs g w x _ h h').trans (congrArg (w.left.app n) ?_)
  have e := Equiv.symm_apply_apply SSet.yonedaEquiv
    (pullback.lift (SSet.yonedaEquiv.symm Q) x.base h ≫ g.left)
  exact (evalSimplex_congr rfl e.symm).trans (hx _ ((congrArg (· ≫ N'.hom) e).trans h'))

end InfinityCat.mappingFibration

end
