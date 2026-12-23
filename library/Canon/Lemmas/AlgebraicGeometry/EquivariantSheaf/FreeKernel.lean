/-
Derived functors of sheaves on free modules.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductFree
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardPoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleObjects
import Canon.Lemmas.Algebra.Homology.TwoSidedBar.DerivedFree

/-!
# Derived functors of sheaves on free modules

The derived pullback of a free module is free when the opens whose image lies in the generating
open have a largest one, in the same weight; the derived tensor product of free modules on one open
is free there in the sum of the weights; and the derived pushforward from a single chart of a
module is its sections over the chart.

## Main results

* `GradedRingDiagram.derivedPullbackFreeIso`
* `GradedRingDiagram.derivedTensorFreeIso`
* `GradedRingDiagram.homologyPushforwardSingleIso`
-/

open CategoryTheory CategoryTheory.Linear Opposite ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The derived external product of modules in degree zero. -/
def derivedExternalProductPairIso (M : X.Modules) (N : Y.Modules) :
    ((derivedExternalProduct X Y).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M)).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj N) ≅
      (DerivedCategory.singleFunctor (X.prod Y).Modules 0).obj
        (((externalProduct X Y).obj M).obj N) :=
  ((Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (HomologicalComplex.quasiIso Y.Modules (up ℤ))
      (externalTotal X Y ⋙ (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q)
      (Localization.lift₂ _ (isInvertedBy₂_externalTotal X Y) DerivedCategory.Q
        DerivedCategory.Q)).app _).app _ ≪≫
    DerivedCategory.Q.mapIso (externalTotalSingleIso M N)

/-- If the opens mapped into `A.pos` are those inside `U`, the bimodule at `A` is free on `U`. -/
def Map.bimoduleFreeIso (φ : Map X Y) (A : Y.Site) (U : P)
    (h : ∀ V, A.pos ≤ φ.base V ↔ U ≤ V) :
    φ.bimodule.obj (op A) ≅ RightModule.corep ℂ (⟨U, A.wt⟩ : X.Site) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun B => LinearEquiv.toModuleIso
      { toFun := fun f => (⟨f.1, f.2.1, fun hn => f.2.2 fun h' => hn ((h _).1 h')⟩ :
          (⟨U, A.wt⟩ : X.Site) ⟶ B)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨f.1, f.2.1, fun hn => f.2.2 fun h' => hn ((h _).2 h')⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun {B B'} g => ModuleCat.hom_ext <| LinearMap.ext fun f => Subtype.ext <| by
      show Map.resMul g f.1 = Site.compVal (⟨U, A.wt⟩ : X.Site) f.1 g.1
      by_cases hB : B.pos ≤ B'.pos
      · rw [Map.resMul_apply g hB,
          Site.compVal_eq (fun hn => f.2.2 fun h' => hn ((h _).1 h')) _ hB]
      · rw [Map.resMul, dif_neg hB, Site.compVal_of_not_le _ g hB]
        rfl

/-- **The derived pullback of a free module** is free, in the same weight. -/
def derivedPullbackFreeIso (φ : Map X Y) (A : Y.Site) (U : P)
    (h : ∀ V, A.pos ≤ φ.base V ↔ U ≤ V) :
    (derivedPullback φ).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj (RightModule.corep ℂ A)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj
        (RightModule.corep ℂ (⟨U, A.wt⟩ : X.Site)) :=
  RightModule.derivedFreeIso φ.bimodule A ≪≫
    (DerivedCategory.singleFunctor X.Modules 0).mapIso (φ.bimoduleFreeIso A U h)

/-- **The derived tensor product of free modules on one open**: the weights add up. -/
def derivedTensorFreeIso (U : P) (a b : ℤ) :
    ((derivedTensor X).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (RightModule.corep ℂ (⟨U, a⟩ : X.Site)))).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj
          (RightModule.corep ℂ (⟨U, b⟩ : X.Site))) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj
        (RightModule.corep ℂ (⟨U, a + b⟩ : X.Site)) :=
  (derivedPullback (Map.diagonal X)).mapIso
      (derivedExternalProductPairIso _ _ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          (externalFreeIso (⟨U, a⟩ : X.Site) (⟨U, b⟩ : X.Site)).symm) ≪≫
    derivedPullbackFreeIso (Map.diagonal X) (⟨(U, U), a + b⟩ : (X.prod X).Site) U
      fun _ => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

section Pushforward

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Unique ι]
  (Z : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- The pushforward from a single chart of a module in degree zero is in degree zero. -/
def derivedPushforwardSingleIso (M : (Z.prod Y).Modules) :
    (derivedPushforwardSnd Z Y).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj
        ((RightModule.restrict (k := ℂ) (sndSite Z Y (chartPos {default}))).obj M) :=
  (derivedPushforwardSndUniqueIso Z Y).app _ ≪≫
    ((RightModule.restrict (k := ℂ) (sndSite Z Y
      (chartPos {default}))).mapDerivedCategorySingleFunctor 0).app M

/-- **Its sections** are those over the chart, of the same weight. -/
def homologyPushforwardSingleIso (M : (Z.prod Y).Modules) (B : Y.Site) :
    ((DerivedCategory.homologyFunctor Y.Modules 0).obj
      ((derivedPushforwardSnd Z Y).obj ((DerivedCategory.singleFunctor _ 0).obj M))).obj.obj B ≅
      M.obj.obj (⟨(chartPos {default}, B.pos), B.wt⟩ : (Z.prod Y).Site) :=
  (ObjectProperty.ι _ ⋙ (evaluation _ _).obj B).mapIso
    ((DerivedCategory.homologyFunctor Y.Modules 0).mapIso (derivedPushforwardSingleIso Z Y M) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso Y.Modules 0).app _)

omit [LinearOrder ι] in
/-- The chart lies in every open. -/
theorem chartPos_default_le (S : {s : Finset ι // s.Nonempty}) : chartPos {default} ≤ S := by
  rw [chartPos_of_nonempty (Finset.singleton_nonempty _)]
  obtain ⟨i, hi⟩ := S.2
  exact Finset.singleton_subset_iff.2 (Subsingleton.elim i default ▸ hi)

end Pushforward

end AlgebraicGeometry.GradedRingDiagram

end
