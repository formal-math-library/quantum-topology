/-
Slice sections along the smash products with the cut functor.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveFamily
import Canon.Bridge.Proofs.HigherCat.Morita.Reindexing
import Canon.Bridge.Proofs.InfinityCat.Rectification.AlongSections
import Canon.Lemmas.HigherCat.DeltaPowerMap

/-!
# The powers of a symmetric monoidal infinity-category and relative nerves

For `⟨m⟩` in Segal's category the slice sections along the smash product of `⟨m⟩` with the cut
functor map naturally in `⟨m⟩`, over the base, to the `m`-th power, by a categorical equivalence,
and to the relative nerve of the rectified diagram on that smash product.

## Main definitions and results

* `InfinityCat.Rectification.gammaSections`, `gammaToPower`, `gammaToRelative`.
* `InfinityCat.Rectification.isCategoricalEquivalence_gammaToPower`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Rectification

noncomputable section

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) (n : ℕ)

/-- The smash products with the cut functor, natural in the first factor. -/
def gammaIndex : HigherCat.SegalGamma ⥤ (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u} :=
  Functor.curry.obj (FinPtd.ofGamma.{u}.prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash)

/-- The smash product of a pointed map out of `⟨m⟩` with the cells. -/
def gammaArrow (m : HigherCat.SegalGamma) :
    CategoryTheory.Prod.snd (Under (FinPtd.ofGamma.{u}.obj m)) (DeltaN.{u} n)ᵒᵖ ⋙
        (gammaIndex n).obj m ⟶
      (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash where
  app y := FinPtd.smash.map (Prod.mkHom y.1.hom (𝟙 ((DeltaN.cut.{u} n).obj y.2)))
  naturality y y' g := by
    show FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map (𝟙 m))
        ((DeltaN.cut.{u} n).map g.2)) ≫ _ =
      _ ≫ FinPtd.smash.map (Prod.mkHom g.1.right ((DeltaN.cut.{u} n).map g.2))
    refine ((FinPtd.smash.map_comp _ _).symm.trans ?_).trans (FinPtd.smash.map_comp _ _)
    refine congrArg FinPtd.smash.map (Prod.ext ?_ ?_)
    · exact ((congrArg (· ≫ y'.1.hom) (FinPtd.ofGamma.{u}.map_id m)).trans
        (Category.id_comp _)).trans (Under.w g.1).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Slice sections along the smash products with the cut functor, as a functor on Segal's
category. -/
def gammaSections : HigherCat.SegalGamma ⥤ SSet.{u} :=
  gammaIndex.{u} n ⋙ alongFunctor q

/-- Their projection to the base. -/
abbrev gammaSections.proj (m : HigherCat.SegalGamma) :
    (gammaSections q n).obj m ⟶ NDelta.{u} n :=
  alongBase q ((gammaIndex n).obj m)

/-- The projections are natural. -/
theorem gammaSections_map_proj {m m' : HigherCat.SegalGamma} (f : m ⟶ m') :
    (gammaSections q n).map f ≫ gammaSections.proj q n m' = gammaSections.proj q n m :=
  alongMap_alongBase _

/-- Slice sections along a smash product give sections of the power. -/
def gammaToPower : gammaSections q n ⟶ deltaPowerFunctor q n where
  app m := alongToSections q (gammaArrow n m)
  naturality m m' f := by
    refine (cancel_mono (deltaPower q n m').ι).1 ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (_ ≫ ·) (deltaPowerMap_ι q n f).symm).trans (Category.assoc _ _ _).symm))
    exact alongMap_alongToSections (Under.map (FinPtd.ofGamma.{u}.map f)) ((gammaIndex n).map f)
      (gammaArrow n m) (gammaArrow n m') fun x a => by
        refine (FinPtd.smash.map_comp _ _).symm.trans (congrArg FinPtd.smash.map (Prod.ext rfl ?_))
        exact (Category.comp_id _).trans ((DeltaN.cut.{u} n).map_id a)

/-- It lies over the base. -/
theorem gammaToPower_proj (m : HigherCat.SegalGamma) :
    (gammaToPower q n).app m ≫ deltaPower.proj q n m = gammaSections.proj q n m :=
  alongToSections_base (gammaArrow n m)

/-- It is a categorical equivalence at every `⟨m⟩`. -/
theorem isCategoricalEquivalence_gammaToPower (hq : IsCoCartesianFibration q)
    (m : HigherCat.SegalGamma) :
    IsCategoricalEquivalence_o ((gammaToPower q n).app m) := by
  have hG : (gammaIndex n).obj m = Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj
      (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))) (𝟭 _) ⋙
        (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun a b g => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      show FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.{u}.map (𝟙 m))
          ((DeltaN.cut.{u} n).map g)) =
        FinPtd.smash.map (Prod.mkHom (𝟙 (FinPtd.ofGamma.{u}.obj m)) ((DeltaN.cut.{u} n).map g))
      exact congrArg FinPtd.smash.map (Prod.ext (FinPtd.ofGamma.{u}.map_id m) rfl)
  refine isCategoricalEquivalence_alongToSections hq Under.mkIdInitial (gammaArrow n m) hG
    fun a => ?_
  exact FinPtd.smash.map_id _

/-- The rectified diagrams on the smash products with the cut functor. -/
def gammaDiagrams : HigherCat.SegalGamma ⥤ (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u} :=
  gammaIndex.{u} n ⋙ (Functor.whiskeringRight _ _ _).obj (straighten q) ⋙
    (Functor.whiskeringLeft _ _ _).obj (DeltaN.lift.{u} n).op

/-- Slice sections along a smash product give simplices of the relative nerve. -/
def gammaToRelative :
    gammaSections q n ⟶ HigherCat.Bridge.diagramFamily (gammaDiagrams q n) where
  app m := alongToRelativeNerve q ((gammaIndex n).obj m) ≫
    (HigherCat.Bridge.reindexIso ((gammaIndex n).obj m ⋙ straighten q)).inv
  naturality m m' f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (alongMap_alongToRelativeNerve ((gammaIndex n).map f))).trans ?_)
    rfl

/-- It lies over the base. -/
theorem gammaToRelative_diagramBase (m : HigherCat.SegalGamma) :
    (gammaToRelative q n).app m ≫ HigherCat.Bridge.diagramBase ((gammaDiagrams q n).obj m) =
      gammaSections.proj q n m :=
  alongToRelativeNerve_base (p := q) (G := (gammaIndex n).obj m)

end

end InfinityCat.Rectification
