/-
Transforms at the structure sheaf.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Convolution
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeKernel
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackUnit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TensorUnit

/-!
# Transforms at the structure sheaf

The value of a Fourier–Mukai transform at the structure sheaf is the pushforward of its kernel, as
pullback keeps the structure sheaf and tensoring with it does nothing.  From a factor with one
chart the value of a sheaf in degree zero is its restriction to the opens over the chart.

## Main results

* `GradedRingDiagram.fourierMukaiUnitIso`
* `GradedRingDiagram.fourierMukaiUnitSingleIso`
-/

open CategoryTheory CategoryTheory.Linear

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] {Q : Type} [Preorder Q]

section General

variable [Nonempty ι] (X : GradedRingDiagram {s : Finset ι // s.Nonempty})
  (Y : GradedRingDiagram Q)

/-- **The value of a transform at the structure sheaf** is the pushforward of the kernel. -/
def fourierMukaiUnitIso :
    fourierMukai X Y ⋙ (evaluation _ _).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)) ≅
      derivedPushforwardSnd X Y :=
  Functor.isoWhiskerRight
      ((derivedTensor (X.prod Y)).mapIso (derivedPullbackUnitIso (Map.fst X Y)) ≪≫
        derivedTensorUnitIso (X.prod Y)) (derivedPushforwardSnd X Y) ≪≫
    Functor.leftUnitor _

end General

section OneChart

variable [Unique ι] (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)

/-- At the structure sheaf of a single chart the transform of a sheaf is that sheaf, read on the
second factor. -/
def fourierMukaiUnitSingleIso (M : (X.prod Y).Modules) :
    ((fourierMukai X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M)).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj (unitSheaf X)) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj
        ((RightModule.restrict (k := ℂ) (sndSite X Y (chartPos {default}))).obj M) :=
  (fourierMukaiUnitIso X Y).app _ ≪≫ derivedPushforwardSingleIso X Y M

end OneChart

end AlgebraicGeometry.GradedRingDiagram

end
