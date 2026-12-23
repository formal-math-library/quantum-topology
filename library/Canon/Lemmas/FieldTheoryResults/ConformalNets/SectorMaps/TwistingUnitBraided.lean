/-
Units and counits of twisted standard sectors are monoidal.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistUnitTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TwistingBraided

/-!
# The units and counits are monoidal

For a family of twisted standard spaces compatible with tensor products, the unit and the counit
respect the comparisons: the vertical composite of the comparisons of the sectors and of the
inverse sectors followed by the unit of a tensor product is the vertical interchange followed by
the tensor product of the units and the comparisons of vacuum sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.Twisting.unit_tensor`,
  `FieldTheoryResults.ConformalNets.Operations.Twisting.counit_tensor`: the two equalities.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory instHomCoe ConformalNet.instElementsCoe
  ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

variable {O : Operations}

namespace Twisting

open Functor.LaxMonoidal (μ)

variable {T : O.Twisting} [T.pairFunctor.Braided] (hT : T.IsTensorCompatible) (X Y : DefectObj)
include hT

/-- **The unit is monoidal.** -/
theorem unit_tensor
    {k : SectorHom ⟨_, _, (DefectObj.tensor (T.pairFunctor.obj X) (T.pairFunctor.obj Y)).defect,
        (DefectObj.tensor (T.pairFunctor.obj X) (T.pairFunctor.obj Y)).defect,
        O.vertical (SectorObj.tensor (T.obj X) (T.obj Y)).sector
          (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector⟩
      ⟨_, _, (T.pairFunctor.obj (DefectObj.tensor X Y)).defect,
        (T.pairFunctor.obj (DefectObj.tensor X Y)).defect,
        O.vertical (T.sector (DefectObj.tensor X Y).defect)
          (T.inverse (DefectObj.tensor X Y).defect)⟩}
    (hku : upperFunctor.map k = μ T.pairFunctor X Y)
    (hkl : lowerFunctor.map k = μ T.pairFunctor X Y)
    (hk : O.IsVerticalValue (comparison hT X Y) (inverseComparison hT X Y) k.toCLM)
    {Θ : (⟨_, _, (DefectObj.tensor (T.pairFunctor.obj X) (T.pairFunctor.obj Y)).defect,
        (DefectObj.tensor (T.pairFunctor.obj X) (T.pairFunctor.obj Y)).defect,
        O.vertical (SectorObj.tensor (T.obj X) (T.obj Y)).sector
          (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector⟩ : SectorObj) ⟶
      SectorObj.tensor
        ⟨X.src, X.tgt, T.pair X.defect, T.pair X.defect,
          O.vertical (T.sector X.defect) (T.inverse X.defect)⟩
        ⟨Y.src, Y.tgt, T.pair Y.defect, T.pair Y.defect,
          O.vertical (T.sector Y.defect) (T.inverse Y.defect)⟩}
    (hΘu : upperFunctor.map Θ = 𝟙 _) (hΘl : lowerFunctor.map Θ = 𝟙 _)
    (hΘ : IsVerticalInterchange (O.verticalFusion (T.sector X.defect) (T.inverse X.defect))
      (O.verticalFusion (T.sector Y.defect) (T.inverse Y.defect))
      (O.verticalFusion (SectorObj.tensor (T.obj X) (T.obj Y)).sector
        (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector)
      (O.tensorStandardIso X Y) (SectorObj.space (T.obj X) (T.obj Y))
      (SectorObj.space (T.inverseObj X) (T.inverseObj Y))
      (SectorObj.space
        ⟨X.src, X.tgt, T.pair X.defect, T.pair X.defect,
          O.vertical (T.sector X.defect) (T.inverse X.defect)⟩
        ⟨Y.src, Y.tgt, T.pair Y.defect, T.pair Y.defect,
          O.vertical (T.sector Y.defect) (T.inverse Y.defect)⟩)
      (SectorHom.toCLM Θ)) :
    k ≫ (T.unit (DefectObj.tensor X Y).defect).hom =
      Θ ≫ SectorObj.tensorMap (T.unit X.defect).hom (T.unit Y.defect).hom ≫
        O.vacuumComparison (T.pairFunctor.obj X) (T.pairFunctor.obj Y) ≫
          O.vacuumFunctor.map (μ T.pairFunctor X Y) := by
  let κ := μ T.pairFunctor X Y
  let γ := (T.collapse (DefectObj.tensor X Y).defect).comp
    (DefectHom.iso κ |>.hom BiInterval.standard)
  have hγb : Function.Bijective γ.toStarAlgHom :=
    ((T.collapse_bijective _).comp (DefectHom.iso κ |>.bijective BiInterval.standard) :)
  have hu₀ := (T.isUpperTwist X.defect).tensor (T.isUpperTwist Y.defect) (hT.collapse_tensor X Y)
  have hw₀ := (T.isLowerTwist X.defect).tensor (T.isLowerTwist Y.defect) (hT.collapse_tensor X Y)
  obtain ⟨e₀, he₀⟩ := exists_isTwistUnit hγb hu₀ hw₀
  obtain ⟨hvu, hvl, hv⟩ := (O.exists_vacuumHom κ).choose_spec
  have h₁ := IsTwistUnit.natural (f := 𝟙 (DefectObj.tensor X Y)) (κ := κ) hγb
    (T.collapse_bijective _) hu₀ hw₀ (T.isUpperTwist _) he₀ (T.isTwistUnit _) (fun _ => rfl)
    (isTwistHom_comparison hT X Y).2.2 (isTwistHom_inverseComparison hT X Y).2.2
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x)
      (isTwistHom_inverseComparison hT X Y).1)
    hk hv (hku.trans hvu.symm) (hkl.trans hvl.symm)
  have h₂ := IsTwistUnit.tensor (T.collapse_bijective _) (T.collapse_bijective _) hγb
    (T.isUpperTwist X.defect) (T.isLowerTwist X.defect) (T.isUpperTwist Y.defect)
    (T.isLowerTwist Y.defect) (hT.collapse_tensor X Y) (T.isTwistUnit X.defect)
    (T.isTwistUnit Y.defect) he₀ hΘu hΘl hΘ
  exact h₁.trans ((congrArg (fun p => p ≫ O.vacuumFunctor.map κ) h₂.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (fun p => Θ ≫ p) (Category.assoc _ _ _))))

/-- **The counit is monoidal.** -/
theorem counit_tensor
    {k : SectorHom ⟨_, _, (DefectObj.tensor X Y).defect, (DefectObj.tensor X Y).defect,
        O.vertical (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector
          (SectorObj.tensor (T.obj X) (T.obj Y)).sector⟩
      ⟨_, _, (DefectObj.tensor X Y).defect, (DefectObj.tensor X Y).defect,
        O.vertical (T.inverse (DefectObj.tensor X Y).defect)
          (T.sector (DefectObj.tensor X Y).defect)⟩}
    (hku : upperFunctor.map k = 𝟙 (DefectObj.tensor X Y))
    (hkl : lowerFunctor.map k = 𝟙 (DefectObj.tensor X Y))
    (hk : O.IsVerticalValue (inverseComparison hT X Y) (comparison hT X Y) k.toCLM)
    {Θ : (⟨_, _, (DefectObj.tensor X Y).defect, (DefectObj.tensor X Y).defect,
        O.vertical (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector
          (SectorObj.tensor (T.obj X) (T.obj Y)).sector⟩ : SectorObj) ⟶
      SectorObj.tensor
        ⟨X.src, X.tgt, X.defect, X.defect, O.vertical (T.inverse X.defect) (T.sector X.defect)⟩
        ⟨Y.src, Y.tgt, Y.defect, Y.defect, O.vertical (T.inverse Y.defect) (T.sector Y.defect)⟩}
    (hΘu : upperFunctor.map Θ = 𝟙 _) (hΘl : lowerFunctor.map Θ = 𝟙 _)
    (hΘ : IsVerticalInterchange (O.verticalFusion (T.inverse X.defect) (T.sector X.defect))
      (O.verticalFusion (T.inverse Y.defect) (T.sector Y.defect))
      (O.verticalFusion (SectorObj.tensor (T.inverseObj X) (T.inverseObj Y)).sector
        (SectorObj.tensor (T.obj X) (T.obj Y)).sector)
      (O.tensorStandardIso (T.pairFunctor.obj X) (T.pairFunctor.obj Y))
      (SectorObj.space (T.inverseObj X) (T.inverseObj Y))
      (SectorObj.space (T.obj X) (T.obj Y))
      (SectorObj.space
        ⟨X.src, X.tgt, X.defect, X.defect, O.vertical (T.inverse X.defect) (T.sector X.defect)⟩
        ⟨Y.src, Y.tgt, Y.defect, Y.defect, O.vertical (T.inverse Y.defect) (T.sector Y.defect)⟩)
      (SectorHom.toCLM Θ)) :
    k ≫ (T.counit (DefectObj.tensor X Y).defect).hom =
      Θ ≫ SectorObj.tensorMap (T.counit X.defect).hom (T.counit Y.defect).hom ≫
        O.vacuumComparison X Y := by
  let κ := μ T.pairFunctor X Y
  let γ := (T.collapse (DefectObj.tensor X Y).defect).comp
    (DefectHom.iso κ |>.hom BiInterval.standard)
  have hγb : Function.Bijective γ.toStarAlgHom :=
    ((T.collapse_bijective _).comp (DefectHom.iso κ |>.bijective BiInterval.standard) :)
  have hu₀ := (T.isUpperTwist X.defect).tensor (T.isUpperTwist Y.defect) (hT.collapse_tensor X Y)
  have hw₀ := (T.isLowerTwist X.defect).tensor (T.isLowerTwist Y.defect) (hT.collapse_tensor X Y)
  obtain ⟨e₀, he₀⟩ := exists_isTwistCounit hγb hu₀ hw₀
  obtain ⟨hvu, hvl, hv⟩ := (O.exists_vacuumHom (𝟙 (DefectObj.tensor X Y))).choose_spec
  have h₁ := IsTwistCounit.natural (f := 𝟙 (DefectObj.tensor X Y)) (κ := κ) hγb
    (T.collapse_bijective _) hu₀ hw₀ (T.isLowerTwist _) he₀ (T.isTwistCounit _) (fun _ => rfl)
    (isTwistHom_comparison hT X Y).2.2 (isTwistHom_inverseComparison hT X Y).2.2
    (fun x => congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard x)
      (isTwistHom_comparison hT X Y).1)
    hk hv (hku.trans hvu.symm) (hkl.trans hvl.symm)
  have h₂ := IsTwistCounit.tensor (T.collapse_bijective _) (T.collapse_bijective _) hγb
    (T.isUpperTwist X.defect) (T.isLowerTwist X.defect) (T.isUpperTwist Y.defect)
    (T.isLowerTwist Y.defect) (hT.collapse_tensor X Y) (T.isTwistCounit X.defect)
    (T.isTwistCounit Y.defect) he₀ hΘu hΘl hΘ
  refine h₁.trans ((congrArg (fun p => e₀.hom ≫ p) (O.vacuumFunctor.map_id _)).trans ?_)
  exact (Category.comp_id _).trans h₂.symm

end Twisting

end Operations

end FieldTheoryResults.ConformalNets

end
