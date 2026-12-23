import Canon.Lemmas.ComplementaryLemmas.InducedAction.UnitLinear
import Canon.Lemmas.ComplementaryLemmas.InducedAction.UnitNatural
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitLaw

/-!
# The induced action on the tensor product with the unit module

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  The tensor product
of `M` and `A` over `A` is `M`, and the action of `B` on it that is induced by the action on `M` is
the action on `M`.

## Main results

* `ComplementaryLemmas.InducedAction.exists_isInducedModuleAction`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas.InducedAction

/-- Maps to a fibre over `[0]` are naturally equivalent if they are as maps to the total space. -/
theorem areNaturallyEquivalent_of_comp_ι {K X : SSet.{u}} {g : X ⟶ NDelta.{u} 1}
    {f f' : K ⟶ (fibre g (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    (h : AreNaturallyEquivalent (f ≫ (fibre g _).ι) (f' ≫ (fibre g _).ι)) :
    AreNaturallyEquivalent f f' := by
  have key : ∀ {Z : X.Subcomplex} {V : Set (X _⦋0⦌)}, Z = InfinityCat.fullSubcomplex X V →
      ∀ {f f' : K ⟶ (Z : SSet.{u})}, AreNaturallyEquivalent (f ≫ Z.ι) (f' ≫ Z.ι) →
        AreNaturallyEquivalent f f' := by
    rintro _ _ rfl f f' h
    exact InfinityCat.areNaturallyEquivalent_of_comp_ι h
  exact key (fibre_eq_fullSubcomplex g) h

variable {A B M : SSet.{w + 1}} {q : B ⟶ NDelta.{w + 1} 1} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A}

/-- **The induced action on the tensor product with the unit module.**  Let `A` act cocontinuously
from the right on `M` and let `B` act on `M`, commuting with `A`.  Then `M` is the tensor product of
`M` and `A` over `A`, and the action of `B` on `M` is induced along `(m, a) ↦ m a`. -/
theorem exists_isInducedModuleAction
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (c : ActionOnModule q p r) :
    ∃ P : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶
        (tensoredUnderlying p r : SSet.{w + 1}),
      FurtherTheory.IsRelativeTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P ∧
        IsInducedModuleAction c P ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft) := by
  have hp := isDeltaMonoidal_of_isRightTensored hr.tensored
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp
    ⟨Category.id_comp p, fun _ he => he⟩
  have := (FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored).1
  have : Quasicategory (tensoredUnderlying p c.toRight : SSet.{w + 1}) := quasicategory_fibre _ _
  obtain ⟨P, σ, hP, hloc, hσ, hPT⟩ := FurtherTheory.exists_isRelativeTensor_unit hr
  obtain ⟨P', σ', hloc', hσ', hσ₁, -, hPT'⟩ :=
    FurtherTheory.UnitBar.exists_unitFunctor c.isRightTensored
  obtain ⟨F', D', T', hF', hD', hT', hTc⟩ := exists_action c
  obtain ⟨F, D, T, hF, hD, hT, hTT'⟩ := exists_action_module c hr.tensored hF' hD' hT'
  obtain ⟨S, hS, -⟩ :=
    exists_isEquivalence_tensoredUnderlying_source hp hp
      (Category.id_comp p)
  have hi := fun e he => FurtherTheory.isInvertibleEdge_of_isLocalization hloc' (e := e) he
  obtain ⟨Q, hQ, hPQ⟩ := exists_isLinearFunctor c hl hloc' hσ' hσ₁ fun e he =>
    isCoCartesianEdge_balanced c hl hi hTc (hPT' hF' hD' hT' hS) he
  obtain ⟨e, he, heι⟩ := exists_isEquivalence_underlying c
    (FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored)
  refine ⟨P, hP, isLeftTensored_underlying c, Q, hQ, e, he, areNaturallyEquivalent_of_comp_ι ?_⟩
  have h := (hPQ.symm.comp_left (c.barUnderlying _ ≫ (tensoredUnderlying q _).ι)).trans
    (areNaturallyEquivalent_unit c hr.tensored hl hloc hσ hi
      (areNaturallyEquivalent_pairs c (hPT hF hD hT hS) (hPT' hF' hD' hT' hS) hTT'))
  rw [Category.assoc P, heι]
  exact h

end ComplementaryLemmas.InducedAction
