import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohPullbackColimits
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.StableSheaves.BaseChange
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective

/-!
# Pullback of quasi-coherent sheaves over a field of characteristic zero is exact

The modules over a semifree algebra are presentable, the shifts of the algebra being compact and
detecting invertible edges. So quasi-coherent sheaves form stable categories, and an arrow to a
pullback that is universal in the homotopy categories is strongly initial.

## Main results

* `DerivedGeometry.Prestack.isStableCategory_qcoh`: quasi-coherent sheaves are stable.
* `DerivedGeometry.Prestack.isStronglyInitial_underObjects_underlyingPullback`: universal
  arrows to pullbacks, from the homotopy category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

namespace Prestack

/-- **Quasi-coherent sheaves over a field of characteristic zero form a stable category.** -/
theorem isStableCategory_qcoh (X : Prestack k) : IsStableCategory (QCoh X : SSet.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange X).1

/-- Pullback preserves small colimits. -/
theorem preservesSmallColimits_underlyingPullback_field {X Y : Prestack k} (f : X ⟶ Y) :
    SSet.PreservesSmallColimits.{u} (underlyingPullback f) :=
  have := quasicategory_dgAlgebra k
  preservesSmallColimits_underlyingPullback (isCoCartesianFamily_moduleFamilyProj k) f fun Z =>
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange Z).2.2

/-- **An arrow to a pullback that is universal in the homotopy categories is strongly initial.** -/
theorem isStronglyInitial_underObjects_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    {c : (QCoh X : SSet.{u + 1}) _⦋0⦌} {d : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (η : Edge c ((underlyingPullback f).app _ d))
    (hsurj : ∀ (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (δ : Edge c ((underlyingPullback f).app _ x)),
      ∃ e : Edge d x, HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (e.map (underlyingPullback f)).toTruncated =
          HomotopyCategory.homMk δ.toTruncated)
    (hend : ∀ e : Edge d d, HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (e.map (underlyingPullback f)).toTruncated =
          HomotopyCategory.homMk η.toTruncated →
      IsIso (HomotopyCategory.homMk e.toTruncated))
    {v : (underObjects (underlyingPullback f) c) _⦋0⦌}
    (hb : (underObjects.base (underlyingPullback f) c).app _ v = d)
    (hv : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      underObjects.homotopy (SSet.yonedaEquiv.symm v) = SSet.yonedaEquiv.symm η.edge) :
    IsStronglyInitial v := by
  have hX := isStableCategory_qcoh X
  have hY := isStableCategory_qcoh Y
  have := hX.quasicategory
  have := hY.quasicategory
  have hf := preservesSmallColimits_underlyingPullback_field f
  have h₂₀ : InfinityCat.PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (underlyingPullback f) :=
    (preservesSmallColimits_iff _).1 hf _ (small_horn_two 0)
  exact isStronglyInitial_underObjects_of_homMk hY hX (underlyingPullback f)
    (fun z hz => isZeroVertex_app_of_preservesSmallColimits hf hX.exists_zero hz)
    (fun w hw => isPushoutSquare_comp_of_preserves h₂₀ hw) η hsurj hend hb hv

end Prestack

end DerivedGeometry
