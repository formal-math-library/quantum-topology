import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.ConstantTargets
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignSpace

/-!
# A field theory with values in the sign Picard groupoid

The sign `Γ`-space gives a constant target with duals, so by the cobordism hypothesis some framed
field theory sends the point to the component of the letter.

## Main results

* `CobordismGeneral.exists_theory_signNerveGamma`: that field theory.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherCat.NUpleSimplicialSpace

namespace CobordismGeneral

/-- Every object of the sign target is invertible. -/
theorem isInvertibleObj_signNerveGamma (x : ((constTarget 0 signNerveGamma).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constTarget 0 signNerveGamma) x := by
  have := kanComplex_signNerveGamma_obj 1
  obtain ⟨z, hx, hf⟩ := exists_inverse_signNerveGamma x
  have key : ∀ {a b : (signNerveGamma.obj (1 : ℕ)) _⦋0⦌}, SSet.π₀.mk a = SSet.π₀.mk b →
      IsEquivalentObj ((constTarget 0 signNerveGamma).obj (1 : ℕ)) a b := fun hab =>
    isEquivalentObj_of_nonempty_edge _ 
      (nonempty_edge_of_π₀_mk_eq (signNerveGamma.obj (1 : ℕ)) hab :)
  refine ⟨(signNerveGamma.map (SegalGamma.segalMorphism 2 1)).app (op ⦋0⦌) z, z,
    signVertex (⟨[]⟩ : SignWord 0), key hx, key rfl, ?_⟩
  have hfold : TensorCat.foldMorphism = SegalGamma.fold := SegalGamma.hom_ext (by decide)
  have hunit : TensorCat.unitMorphism = SegalGamma.fromZero := SegalGamma.hom_ext (by decide)
  rw [hfold, hunit]
  exact key (hf _)

/-- The constant sign target is symmetric monoidal and complete. -/
theorem isSymmetricMonoidalComplete_signTarget (n : ℕ) :
    IsSymmetricMonoidalComplete (constTarget n signNerveGamma) :=
  isSymmetricMonoidalComplete_constTarget n signNerveGamma kanComplex_signNerveGamma_obj
    isWeakEquivalence_segal_signNerveGamma

/-- Some framed field theory with values in the constant sign target sends the point to the
component of the letter. -/
theorem exists_theory_signNerveGamma (n : ℕ) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma n n) (constTarget n signNerveGamma)).Obj,
      (SSet.π₀.mk ((PBordFrGamma.evalPoint n (constTarget n signNerveGamma)).app (op ⦋0⦌) Z) :
          SSet.π₀ (signNerveGamma.obj (1 : ℕ))) =
        SSet.π₀.mk (signVertex (⟨[0]⟩ : SignWord 1)) := by
  have hd : HasDuals (constTarget n signNerveGamma) :=
    hasDuals_constTarget n signNerveGamma kanComplex_signNerveGamma_obj
      isWeakEquivalence_segal_signNerveGamma isInvertibleObj_signNerveGamma
  obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ ((cobordism_hypothesis_framed_proved n _
    (isSymmetricMonoidalComplete_signTarget n)).2 hd).2).2
      (SSet.π₀.mk (signVertex (⟨[0]⟩ : SignWord 1)))
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨Z, hc⟩

end CobordismGeneral
