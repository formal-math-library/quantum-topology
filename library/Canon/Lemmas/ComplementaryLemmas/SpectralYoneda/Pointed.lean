import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf.RestrictedYoneda
import Canon.Lemmas.ComplementaryLemmas.CatEx.PointedInitial
import Canon.Lemmas.ComplementaryLemmas.CatPerf.Yoneda
import Canon.Lemmas.ComplementaryLemmas.CatPerf.ZeroObject
import Canon.Lemmas.ComplementaryLemmas.YonedaFields.Value
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.InfinityCat.ContractibleSpaces
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Stable.FunctorCofibres
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The pointed form of a restricted Yoneda embedding

A Yoneda embedding takes a final object to a presheaf with contractible values, which is terminal,
and this remains so after restriction to a part of the ∞-category.  If the object is also initial,
then the restricted Yoneda embedding lifts to pointed presheaves, because a map out of an ∞-category
with an initial object lifts along a left fibration when its value at that object does.

## Main results

* `ComplementaryLemmas.isHomTerminal_restrictedYoneda`: the presheaf of a final object.
* `ComplementaryLemmas.exists_pointedRestrictedYoneda`: the pointed form for `SSet.catPerf`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open SSet hiding fullSubcomplex
open InfinityCat hiding IsRightExact

noncomputable section

namespace ComplementaryLemmas

/-- A Kan complex equivalent to a contractible simplicial set of a larger universe is
contractible. -/
theorem isHomotopyEquivalence_toUnit_of_ulift {H : SSet.{u + 1}} {V : SSet.{u}} [KanComplex V]
    (hH : trivialFibrations (toUnit H)) {f : H ⟶ SSet.uliftFunctor.{u + 1, u}.obj V}
    (hf : SSet.IsWeakEquivalence f) : IsHomotopyEquivalence (toUnit V) := by
  have h₁ := (HigherCat.isWeakEquivalence_toUnit_iff
    ((Ulift.isWeakEquivalence_iff_higherCat f).1 hf)).1
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (SSet.isWeakEquivalence_of_trivialFibrations hH))
  have : IsIso (toUnit (SSet.uliftFunctor.{u + 1, u}.obj (𝟙_ SSet.{u}))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim (α := ULift PUnit) _ _, fun _ => ⟨⟨PUnit.unit⟩, rfl⟩⟩
  have h₂ : HigherCat.IsWeakEquivalence (SSet.uliftFunctor.{u + 1, u}.map (toUnit V)) :=
    (HigherCat.isWeakEquivalence_of_isIso (toUnit _)).of_comp_right
      ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp h₁)
  have : IsIso (Limits.terminal.from (𝟙_ SSet.{u})) :=
    Limits.isIso_of_isTerminal isTerminalTensorUnit Limits.terminalIsTerminal _
  have : KanComplex (𝟙_ SSet.{u}) := inferInstance
  exact isHomotopyEquivalence_of_isWeakEquivalence ((Ulift.isWeakEquivalence_iff_higherCat _).1
    ((Ulift.isWeakEquivalence_map_iff _).1 ((Ulift.isWeakEquivalence_iff_higherCat _).2 h₂)))

/-- The presheaf that a final object represents is terminal, also on a part of the ∞-category. -/
theorem isHomTerminal_restrictedYoneda {C : SSet.{u + 1}} [Quasicategory C]
    {j : C ⟶ presheaves.{u} C} (hj : InfinityFoundations.IsYonedaEmbedding j) (D : C.Subcomplex)
    {z : C _⦋0⦌} (hz : IsHomTerminal C z) :
    IsHomTerminal (presheaves.{u} (D : SSet.{u + 1}))
      ((j ≫ (pre (opFunctor.map D.ι)).app kanComplexNerve.{u}).app _ z) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  refine isHomTerminal_of_evalAt fun B' => ?_
  obtain ⟨B, rfl⟩ := opObjEquiv.symm.surjective B'
  refine (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_contractible ?_)
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_homSpace_value hj B.1 z
  exact @isHomotopyEquivalence_toUnit_of_ulift _ _ (ObjectProperty.FullSubcategory.property _)
    (hz _) f hf

/-- **Every Yoneda embedding of `catPerf` has a pointed form on every part of it.** -/
theorem exists_pointedRestrictedYoneda (Y : YonedaEmbedding.{u} (catPerf.{u} : SSet.{u + 1}))
    (D : (catPerf.{u} : SSet.{u + 1}).Subcomplex) :
    ∃ φ : PointedRestrictedYoneda D, φ.yoneda = Y := by
  have := quasicategory_catPerf.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hz := isZeroVertex_catPerfZero.{u}
  let X := presheaves.{u} (D : SSet.{u + 1})
  let t := terminalPresheaf (D : SSet.{u + 1})
  have hy := isHomTerminal_restrictedYoneda (j := Y.yo)
    ⟨SatakeTheory.leftFibrations_twistedDiagonal _, Y.classifies⟩ D hz.2
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hy).nonempty_edge t
  obtain ⟨σ, hσ, hσe⟩ := exists_isIso_underObjects_to_comma (𝟙 X) t
  obtain ⟨f, hf, -⟩ := (underObjects.leftFibrations_base (𝟙 X) t).exists_map_of_isStronglyInitial
    (Y.yo ≫ (pre (opFunctor.map D.ι)).app kanComplexNerve.{u})
    (isStronglyInitial_of_isHomInitial hz.1) (underObjects.ofEdge (G := 𝟙 X) e)
    (underObjects.base_ofEdge (G := 𝟙 X) e)
  refine ⟨⟨Y, f ≫ σ, ?_⟩, rfl⟩
  rw [← hf, Category.assoc]
  refine congrArg (f ≫ ·) ?_
  rw [pointedPresheaves.forget, pointedObjects.forget, reassoc_of% hσe, lift_snd]

end ComplementaryLemmas
