import Canon.CobordismSingularities.Proofs.Assembly.Pairs
import Canon.CobordismSingularities.Reduction.Proofs.Transport
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# One arrow out of the unit, and a smaller source

Suppose that functors out of `A` are classified by pairs of a functor out of `B` and a family of
arrows out of the unit over an index with one element. If `f : B' ⟶ B` is a weak equivalence at
every level and the closed cell of `B` is the image of one of `B'`, then functors out of `A` are
classified by pairs of a functor out of `B'` and one arrow out of the unit, with no product.

## Main results

* `CobordismSingularities.Reduction.isWeakEquivalence_lift_eval_single`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat

noncomputable section

namespace CobordismSingularities.Reduction

variable {n : ℕ} {A B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {ι : B ⟶ A} {i : Fin n}
  {J : Type} [Unique J] {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
  {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn (p j)}
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
  {hq : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (q j)}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Evaluation at a closed cell after restriction is evaluation at its image. -/
theorem coreRestrict_loopObjectsEval (f : B' ⟶ B)
    {q' : ((B'.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
    (hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q')
    {q₁ : ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
    (hq₁ : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q₁)
    (e : cellImage f q' = q₁) :
    coreRestrict f C ≫ loopObjectsEval i q' hq' C = loopObjectsEval i q₁ hq₁ C := by
  subst e
  show coreRestrict f C ≫ UnitPart.eval _ _ hq' C = UnitPart.eval _ _ hq₁ C
  rw [eval_eq_precomp, eval_eq_precomp, ← Category.assoc, precomp_coreToCoherentNat,
    Category.assoc, ← coherentNat.precomp_comp, cellNat_comp]

/-- **One arrow out of the unit over a smaller source.** A classification of functors out of `A`
by pairs over `B` and an index with one element gives one by pairs over a levelwise equivalent
`B'` and one arrow. -/
theorem isWeakEquivalence_lift_eval_single (hC : IsSymmetricMonoidalComplete C)
    {h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j)}
    (hw : IsWeakEquivalence
      (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)))
    (f : B' ⟶ B) (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    {q' : ((B'.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
    (hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn q')
    (j : J) (e : cellImage f q' = q j)
    (w' : coreRestrict (f ≫ ι) C ≫ loopObjectsEval i q' hq' C =
      loopUnitArrowsEval i (p j) (hp j) C ≫ loopTarget i C) :
    IsWeakEquivalence (hoPullback.lift w') := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) := kanComplex_uncurry_obj hC
  have := kanComplex_symmMonoidalFun_obj (A := B) hC (op (zeroIndex n))
  have := kanComplex_symmMonoidalFun_obj (A := B') hC (op (zeroIndex n))
  have : SSet.KanComplex (loopObjects i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (loopUnitArrows i C) := Bridge.kanComplex_coherentNat _ hK
  have : SSet.KanComplex (∏ᶜ fun _ : J => loopObjects i C) := kanComplex_pi _
  have : SSet.KanComplex (∏ᶜ fun _ : J => loopUnitArrows i C) := kanComplex_pi _
  have ha : coreRestrict (f ≫ ι) C = coreRestrict ι C ≫ coreRestrict f C :=
    NatTrans.congr_app (precomp_comp (C := C) f ι) (op (zeroIndex n))
  have w₁ : (coreRestrict ι C ≫ coreRestrict f C) ≫ loopObjectsEval i q' hq' C =
      (Pi.lift (fun j => loopUnitArrowsEval i (p j) (hp j) C) ≫ Pi.π _ j) ≫ loopTarget i C := by
    rw [← ha, Pi.lift_π, w']
  rw [hoPullback.lift_congr w' ha (Pi.lift_π (fun j => loopUnitArrowsEval i (p j) (hp j) C) j).symm]
  exact (isWeakEquivalence_hoPullback_lift_comp_iff (isWeakEquivalence_precomp_core f hf hC)
    (isWeakEquivalence_pi_π _ j) (isWeakEquivalence_pi_π _ j)
    ((Pi.lift_π _ j).trans (coreRestrict_loopObjectsEval f hq' (hq j) e).symm)
    (Limits.Pi.map_π _ j) (coreRestrict_evalCells h) w₁).2 hw

end CobordismSingularities.Reduction

end
