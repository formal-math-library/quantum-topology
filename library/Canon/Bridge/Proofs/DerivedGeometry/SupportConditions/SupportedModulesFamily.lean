import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EssentiallySmall
import Canon.Bridge.Proofs.InfinityCat.DoubleDual.FibrewiseExistence
import Canon.Lemmas.DerivedGeometry.SupportConditions.SupportedFamily

/-!
# The fibrewise Ind-completion of the family of supported coherent modules

The coherent modules with singular support in a conical support condition, over the affines smooth
over a prestack, form a coCartesian fibration with essentially small fibres, and such a family has
a fibrewise Ind-completion.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Corollary 7.2.2.

## Main results

* `DerivedGeometry.Prestack.exists_isFibrewiseIndCompletion_supportedModules`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k) (N : SupportCondition Y)

/-- **The supported coherent modules over the affines smooth over a prestack have a fibrewise
Ind-completion**, for a support condition compatible with smooth maps. -/
theorem exists_isFibrewiseIndCompletion_supportedModules
    (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ)) :
    ∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i :=
  InfinityCat.exists_isFibrewiseIndCompletion.{u, u + 1}
    (isCoCartesianFibration_supportedModulesProj Y N hN hnoeth hfin hrel)
    fun y => exists_small_equivalence_supportedModules Y N y

end DerivedGeometry.Prestack
