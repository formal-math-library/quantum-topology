import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.Projection
import Canon.Lemmas.FoundationalLemmas.Cofinal.OppositeCommas
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Functors with contractible categories of structured arrows

Quillen's Theorem A: a functor is cofinal if its categories of structured arrows have weakly
contractible nerves.  To see that they have, one looks for adjoint functors to categories whose
nerves are known to be contractible.

## Main results

* `SSet.isContractible_iff_isWeakEquivalence_toUnit`
* `InfinityCat.isCofinal_nerveMap_of_isContractible`
* `InfinityCat.isContractible_nerve_of_adjunction`
-/

universe v u

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

noncomputable section

/-- A simplicial set is weakly contractible if and only if its map to the unit is a weak
equivalence. -/
theorem SSet.isContractible_iff_isWeakEquivalence_toUnit {X : SSet.{u}} :
    X.IsContractible ↔ HigherCat.IsWeakEquivalence (toUnit X) := by
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    (stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit).isIso_hom
  rw [← toUnit_unique (stdSimplex.isTerminalObj₀.from X ≫ toUnit _) (toUnit X)]
  exact (Ulift.isWeakEquivalence_iff_higherCat _).trans
    ⟨fun h => h.comp (HigherCat.isWeakEquivalence_of_isIso _),
      (HigherCat.isWeakEquivalence_of_isIso _).of_comp_right⟩

namespace InfinityCat

/-- **Quillen's Theorem A.**  A functor whose categories of structured arrows have weakly
contractible nerves has a cofinal nerve. -/
theorem isCofinal_nerveMap_of_isContractible {I J : Type (max u v)} [Category.{v} I]
    [Category.{v} J] (F : I ⥤ J) (h : ∀ d : J, (nerve (StructuredArrow d F)).IsContractible) :
    InfinityCat.IsCofinal (nerveMap F) := by
  let Ψ : ULiftHom.{max u v} I ⥤ ULiftHom.{max u v} J := ULiftHom.down ⋙ F ⋙ ULiftHom.up
  have hI : (ULiftHom.down : ULiftHom.{max u v} I ⥤ I).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_inverse
  have hJ : (ULiftHom.up : J ⥤ ULiftHom.{max u v} J).IsEquivalence :=
    ULiftHom.equiv.isEquivalence_functor
  have hΨ : IsCofinal (nerveMap Ψ) :=
    FoundationalLemmas.Cofinal.isLeftCofinal_nerveMap_of_isWeakEquivalence Ψ fun y => by
      let e : StructuredArrow y Ψ ≌ ULiftHom.{max u v} (StructuredArrow (ULiftHom.down.obj y) F) :=
        (StructuredArrow.pre y ULiftHom.down (F ⋙ ULiftHom.up)).asEquivalence.trans
          ((StructuredArrow.post (ULiftHom.down.obj y) F ULiftHom.up).asEquivalence.symm.trans
            ULiftHom.equiv)
      have he := (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence e.functor).comp
        (HigherCat.isWeakEquivalence_of_isIso
          (nerveLiftHomsIso.{max u v, v, u} (StructuredArrow (ULiftHom.down.obj y) F)).inv)
      exact (Ulift.isWeakEquivalence_iff_higherCat _).1
        (isContractible_iff_isWeakEquivalence_toUnit.2
          ((HigherCat.isWeakEquivalence_toUnit_iff he).2
            (isContractible_iff_isWeakEquivalence_toUnit.1 (h _))))
  have w : nerveMap F = (nerveLiftHomsIso.{max u v, v, u} I).hom ≫ nerveMap Ψ ≫
      (nerveLiftHomsIso.{max u v, v, u} J).inv := rfl
  rw [w]
  exact (isCofinal_iso_comp_iff _ _).2
    ((isCofinal_comp_iso_iff _ (nerveLiftHomsIso.{max u v, v, u} J).symm).2 hΨ)

/-- A category has a weakly contractible nerve if a functor from it to such a category has a left
adjoint. -/
theorem isContractible_nerve_of_adjunction {J : Type} [SmallCategory J] {C : Type u}
    [Category.{0} C] {L : J ⥤ C} {R : C ⥤ J} (adj : L ⊣ R)
    (h : HigherCat.IsWeakEquivalence (toUnit (nerve J))) : (nerve C).IsContractible := by
  have he := (HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint
    ((ULiftHomULiftCategory.equiv.{0, u} J).symm.toAdjunction.comp adj)).comp
      (HigherCat.isWeakEquivalence_of_isIso
        (ComplementaryLemmas.OperatorNerve.liftedNerveIso.{0, u} J).hom)
  have h' := (Ulift.isWeakEquivalence_map_iff.{u} _).2
    (isContractible_iff_isWeakEquivalence_toUnit.2 h)
  let e := Ulift.simplexIso.{u, 0} ⦋0⦌ ≪≫
    stdSimplex.isTerminalObj₀.uniqueUpToIso isTerminalTensorUnit
  refine isContractible_iff_isWeakEquivalence_toUnit.2 ((HigherCat.isWeakEquivalence_toUnit_iff
    (he.comp ((Ulift.isWeakEquivalence_iff_higherCat _).1 h'))).2 ?_)
  rw [toUnit_unique (toUnit _) e.hom]
  exact HigherCat.isWeakEquivalence_of_isIso _

end InfinityCat
