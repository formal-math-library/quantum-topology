import Canon.AlgebraicTopology.Quasicategory.Enriched.FibreArrows
import Canon.Lemmas.ComplementaryLemmas.EnrichedPresheaf.Classified
import Canon.Lemmas.InfinityCat.PresentableTensor.ArrowFamily

/-!
# The arrows between two families of objects

The arrows in the fibres of a relative nerve from the values of `s` to the values of `t` are a left
fibration over the source of `s` if the source of `t` is a left fibration over the base. If the
diagram and the source of `t` are small, a functor to spaces classifies it.

## Main results

* `ComplementaryLemmas.leftFibrations_arrowsBetween_fst`: the left fibration.
* `ComplementaryLemmas.exists_isClassifiedBySpaces_arrowsBetween`: the functor to spaces.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat.Monadicity ComplementaryLemmas.FibreArrows
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {S T : SSet.{u}}

/-- The arrows in the values of a diagram are left fibrations over their sources and targets. -/
theorem leftFibrations_arrowEnds (hF : ∀ i, Quasicategory (F.obj i)) (i : I) :
    leftFibrations (lift ((Functor.whiskerLeft F arrowSource).app i)
      ((Functor.whiskerLeft F arrowTarget).app i)) := by
  have h : lift ((Functor.whiskerLeft F arrowSource).app i)
      ((Functor.whiskerLeft F arrowTarget).app i) = (F.obj i).twistedDiagonal :=
    lift_comp_fst_snd _
  exact h ▸ TwistedArrow.leftFibrations_twistedDiagonal (F.obj i)

/-- **The arrows in the fibres with target in a space over the base are a left fibration** over
their sources. -/
theorem leftFibrations_arrowsBetween_fst (hF : ∀ i, Quasicategory (F.obj i))
    (s : S ⟶ relativeNerve (F ⋙ opFunctor)) {t : T ⟶ relativeNerve F}
    (ht : leftFibrations (t ≫ relativeNerve.proj F)) : leftFibrations (arrowsBetween.fst s t) :=
  leftFibrations_source (leftFibrations_arrowEnds hF) ht (IsPullback.of_hasPullback _ _)

end

/-- **A functor to spaces classifies the arrows in the fibres with target in a small space**, for a
small diagram. -/
theorem exists_isClassifiedBySpaces_arrowsBetween {I : Type (w + 1)} [SmallCategory I]
    [Small.{w} I] [LocallySmall.{w} I] {F : I ⥤ SSet.{w + 1}} {S T : SSet.{w + 1}}
    (hF : ∀ i, Quasicategory (F.obj i)) (hF' : ∀ i n, Small.{w} ((F.obj i).obj n))
    [Quasicategory S] (s : S ⟶ relativeNerve (F ⋙ opFunctor)) {t : T ⟶ relativeNerve F}
    (ht : leftFibrations (t ≫ relativeNerve.proj F)) (hT : ∀ n, Small.{w} (T.obj n)) :
    ∃ Φ : S ⟶ kanComplexNerve.{w},
      InfinityFoundations.IsClassifiedBySpaces (arrowsBetween.fst s t) Φ :=
  exists_isClassifiedBySpaces_source (leftFibrations_arrowEnds hF) (fun i _ => hF' i _) ht hT
    (t := s) (IsPullback.of_hasPullback _ _)

end ComplementaryLemmas

end
