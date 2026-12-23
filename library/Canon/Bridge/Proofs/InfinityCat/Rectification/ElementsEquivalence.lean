/-
The comparisons of slice sections along functors with relative nerves are categorical
equivalences.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongEquivalence
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsLifts
import Canon.Bridge.Proofs.InfinityCat.Rectification.GammaPowers

/-!
# Slice sections along functors and relative nerves

Simplices of the relative nerve of the rectified diagram lift to simplices with slice sections up
to vertical homotopy.  So the same holds along every functor into the base, and the comparisons
there are categorical equivalences.

## Main results

* `InfinityCat.Rectification.hasVerticalLifts_alongToRelativeNerve`
* `InfinityCat.Rectification.isCategoricalEquivalence_alongToRelativeNerve`
* `InfinityCat.Rectification.isCategoricalEquivalence_alongToRelativeNerve_deltaN`
* `InfinityCat.Rectification.isCategoricalEquivalence_gammaToRelative`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

variable {A : Type u} [Category.{0} A]

/-- Lifts up to vertical homotopy along a functor into the base. -/
theorem hasVerticalLifts_alongToRelativeNerve (hp : IsCoCartesianFibration p) (G : A ⥤ I) :
    HasVerticalLifts (alongToRelativeNerve p G) (relativeNerveBase (G ⋙ straighten p)) := by
  refine (hasVerticalLifts_elementsToRelativeNerve hp).of_isPullback (gX := alongElements p G) ?_
    (isPullback_nerveAlong G (straighten p)) (alongToRelativeNerve_nerveAlong G)
  rw [alongToRelativeNerve_base, elementsToRelativeNerve_base]
  exact isPullback_alongElements p G

/-- Slice sections along a functor form a quasicategory. -/
theorem quasicategory_sectionsAlong (hp : IsCoCartesianFibration p) (G : A ⥤ I) :
    Quasicategory (sectionsAlong p G : SSet.{u}) := by
  have sq : IsPullback (pullback.fst p (nerveMap G)) (pullback.snd p (nerveMap G)) p (nerveMap G) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨e, -, -, he⟩ := exists_trivialFibration_sectionsAlong (G := G) hp sq
  have : InnerFibration (pullback.snd p (nerveMap G)) :=
    ⟨MorphismProperty.of_isPullback sq hp.1.mem⟩
  have : Quasicategory (pullback p (nerveMap G)) :=
    quasicategory_of_innerFibration (pullback.snd p (nerveMap G))
  exact quasicategory_of_rlp he

/-- For a coCartesian fibration and a functor into its base, slice sections along the functor map
to the relative nerve of the restricted rectified diagram by a categorical equivalence. -/
theorem isCategoricalEquivalence_alongToRelativeNerve (hp : IsCoCartesianFibration p)
    (G : A ⥤ I) [Quasicategory (Canon.relativeNerve (G ⋙ straighten p))] :
    IsCategoricalEquivalence_o (alongToRelativeNerve p G) :=
  have := quasicategory_sectionsAlong hp G
  (hasVerticalLifts_alongToRelativeNerve hp G).isCategoricalEquivalence

/-- A diagram of quasicategories on `(Δⁿ)ᵒᵖ` has a quasicategory as relative nerve. -/
theorem quasicategory_relativeNerve_deltaN {n : ℕ} (F : (DeltaN.{u} n)ᵒᵖ ⥤ SSet.{u})
    (hF : ∀ a, Quasicategory (F.obj a)) : Quasicategory (Canon.relativeNerve F) :=
  have := Canon.RelativeNerve.quasicategory_relativeNerve ((DeltaN.lift.{u} n).op ⋙ F)
    fun _ ↦ hF _
  quasicategory_of_rlp (p := (HigherCat.Bridge.reindexIso F).inv)
    fun _ _ _ _ ↦ inferInstance

/-- For a coCartesian fibration and a functor from `(Δⁿ)ᵒᵖ` into its base, slice sections
along the functor map to the relative nerve by a categorical equivalence. -/
theorem isCategoricalEquivalence_alongToRelativeNerve_deltaN (hp : IsCoCartesianFibration p)
    {n : ℕ} (G : (DeltaN.{u} n)ᵒᵖ ⥤ I) :
    IsCategoricalEquivalence_o (alongToRelativeNerve p G) :=
  have := quasicategory_relativeNerve_deltaN (G ⋙ straighten p) fun a ↦
    quasicategory_straightenObj hp (G.obj a)
  isCategoricalEquivalence_alongToRelativeNerve hp G

/-- Slice sections along smash products give the relative nerves of the rectified diagrams up to
categorical equivalence. -/
theorem isCategoricalEquivalence_gammaToRelative {D : SSet.{u}} {q : D ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) (n : ℕ) (m : HigherCat.SegalGamma) :
    IsCategoricalEquivalence_o ((gammaToRelative q n).app m) :=
  have h := isCategoricalEquivalence_alongToRelativeNerve_deltaN hq ((gammaIndex n).obj m)
  have := quasicategory_relativeNerve_deltaN ((gammaIndex n).obj m ⋙ straighten q) fun _ ↦
    quasicategory_straightenObj hq _
  have := quasicategory_sectionsAlong hq ((gammaIndex n).obj m)
  have : Quasicategory ((HigherCat.Bridge.diagramFamily (gammaDiagrams q n)).obj m) :=
    Canon.RelativeNerve.quasicategory_relativeNerve ((gammaDiagrams q n).obj m)
      fun _ ↦ quasicategory_straightenObj hq _
  h.comp (isCategoricalEquivalence_of_rlp
    (p := (HigherCat.Bridge.reindexIso ((gammaIndex n).obj m ⋙ straighten q)).inv)
    fun _ _ _ _ ↦ inferInstance)

end

end InfinityCat.Rectification
