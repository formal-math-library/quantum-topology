/-
A factorizable anomaly-free BP Hopf algebra with a braiding that is not symmetric.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.CrossingOrientation
import Canon.Lemmas.CategoryTheory.BPHopf.FactorizableUniversal

/-!
# A factorizable, anomaly-free model with a braiding that is not symmetric

The pairs in relations between crossed sets are factorizable and anomaly-free.  So the quotient of
the free category by `(f)` and `(n)` does not identify the crossing with its inverse.

## Main results

* `CategoryTheory.CrossedSetRel.pairBP_isFactorizable`, `pairBP_isAnomalyFree`: the model.
* `CategoryTheory.FreeFactorizableBPHopfCat.braiding_gen_ne_inv`: the braiding of the quotient is
  not symmetric.
* `CategoryTheory.FreeFactorizableBPHopfCat.copairing_integral_ne_one`: the left hand side of `(f)`
  is not the unit in the quotient.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

namespace CrossedSetRel

variable (G : Type) [Group G]

/-- Evaluating the form on the copairing gives the element. -/
theorem pairBP_isFactorizable : (pairBP G).IsFactorizable := by
  show pairCopairing ≫ pairForm ▷ pairs G ≫ (λ_ (pairs G)).hom = pairElement
  ext ⟨⟩ ⟨c, d⟩
  simp
  constructor
  · intro e
    have := congrArg (fun z => d⁻¹ * z * d) e
    group at this
    simpa using this.symm
  · rintro rfl
    group

/-- The form takes the value one on the twisted unit. -/
theorem pairBP_isAnomalyFree : (pairBP G).IsAnomalyFree := by
  show pairOne ≫ pairRibbon.hom ≫ pairForm = 𝟙 (𝟙_ (CrossedSetRel G))
  ext ⟨⟩ ⟨⟩
  simp

end CrossedSetRel

open PROB PROB.Presented FreeBPHopfCat in
/-- The braiding of the generator of the quotient is not its own inverse. -/
theorem FreeFactorizableBPHopfCat.braiding_gen_ne_inv :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (.braid 1 1) : (⟨2⟩ : FreeBPHopfCat) ⟶ ⟨2⟩) ≠
      FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (.braidInv 1 1) : (⟨2⟩ : FreeBPHopfCat) ⟶ ⟨2⟩) := fun h => by
  let H := CrossedSetRel.pairBP (Equiv.Perm (Fin 3))
  let Φ := liftOfInterp H.interp_relation
  have e := congrArg (CategoryTheory.Quotient.lift (HomRel.WhiskerClosure FactorizableRelation) Φ
    fun _ _ _ _ h => H.map_whiskerClosure (CrossedSetRel.pairBP_isFactorizable _)
      (CrossedSetRel.pairBP_isAnomalyFree _) h).map h
  replace e : Word.interp _ H.opInterp (.braid 1 1) = Word.interp _ H.opInterp (.braidInv 1 1) := e
  rw [BPHopfObj.interp_braid_one, BPHopfObj.interp_braidInv_one] at e
  exact CrossedSetRel.pairs_braiding_ne_inv ((cancel_mono _).1 ((cancel_epi _).1 e))

open PROB PROB.Presented FreeBPHopfCat in
/-- In the quotient the form applied to the copairing is not the unit. -/
theorem FreeFactorizableBPHopfCat.copairing_integral_ne_one :
    FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) ≠
      FreeFactorizableBPHopfCat.quotientFunctor.map
        (homMk ηw : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) := fun h => by
  let H := CrossedSetRel.pairBP (Equiv.Perm (Fin 3))
  let Φ := liftOfInterp H.interp_relation
  rw [show FreeFactorizableBPHopfCat.quotientFunctor.map
      (homMk (ww.comp (lamw.tensor iw)) : (⟨0⟩ : FreeBPHopfCat) ⟶ ⟨1⟩) =
      FreeFactorizableBPHopfCat.quotientFunctor.map (homMk Lamw) from
    CategoryTheory.Quotient.sound _ (.of .factorizable)] at h
  have e := congrArg (CategoryTheory.Quotient.lift (HomRel.WhiskerClosure FactorizableRelation) Φ
    fun _ _ _ _ h => H.map_whiskerClosure (CrossedSetRel.pairBP_isFactorizable _)
      (CrossedSetRel.pairBP_isAnomalyFree _) h).map h
  replace e : CrossedSetRel.pairElement ≫ (λ_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3)))).inv =
    CrossedSetRel.pairOne ≫ (λ_ (CrossedSetRel.pairs (Equiv.Perm (Fin 3)))).inv := e
  have e' := congrArg (fun r => CrossedSetRel.Hom.rel r PUnit.unit
    ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1)) ((cancel_mono _).1 e)
  simp at e'

end CategoryTheory
