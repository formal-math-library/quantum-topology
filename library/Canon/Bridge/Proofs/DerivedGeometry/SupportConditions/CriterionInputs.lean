import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedFibres
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExact
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SectionClasses

/-!
# Ind-coherent sections with prescribed support

In a fibrewise Ind-completion of the supported coherent modules over the affines smooth over a
prestack the fibres are stable with colimit preserving transports, so the coCartesian sections
form a stable infinity-category with small colimits.  When restriction of sections to a small
quasicategory is fully faithful and so is the corestriction of the supported coherent sheaves,
these have a small set of representatives.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 4.4 and Proposition 11.1.2.

## Main results

* `DerivedGeometry.Prestack.isStableCategory_indSections`
* `DerivedGeometry.Prestack.hasColimitsOfShape_indSections`
* `DerivedGeometry.Prestack.exists_small_classes_supportedCoherent`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)

include hi

section

variable [Quasicategory (smoothPoints Y : SSet.{u + 1})] (hN : IsConicalSupportCondition Y N)
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
    (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
  (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
      Function.Bijective (DG.tangentClassMap φ))

include hN hnoeth hfin hrel

/-- **The ind-coherent sections with prescribed support form a stable infinity-category.** -/
theorem isStableCategory_indSections :
    IsStableCategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1}) :=
  hi.isStableCategory_coCartesianSections
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N)
    (fun f =>
      let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
      ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩)
    (M := 𝟙 _) (Category.comp_id _).symm

/-- **The ind-coherent sections with prescribed support have small colimits.** -/
theorem hasColimitsOfShape_indSections {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    HasColimitsOfShape L
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) :=
  hi.hasColimitsOfShape_coCartesianSections
    (fun y => have := hnoeth y; isStableCategory_supportedModulesFibre)
    (exists_small_equivalence_supportedModules Y N)
    (fun f =>
      let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
      ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩)
    (M := 𝟙 _) (Category.comp_id _).symm hL

end

/-- **The supported coherent sheaves have a small set of representatives**, when restriction of
sections to a small quasicategory and their corestriction are fully faithful. -/
theorem exists_small_classes_supportedCoherent [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    {K : SSet.{u + 1}} [Quasicategory K] {j : K ⟶ (smoothPoints Y : SSet.{u + 1})}
    (hK : ∀ d, Small.{u} (K.obj d))
    (hff : InfinityCat.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j))
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘff : InfinityCat.IsFullyFaithful Θ)
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i)) :
    ∃ (ι : Type u) (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌),
      ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
        ∃ a, Nonempty (hoObj (g a).1 ≅ hoObj s.1) := by
  have := quasicategory_qcoh Y
  have : Quasicategory (supportedCoherent Y N : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨T, hT, hcov⟩ := hi.exists_small_classes (exists_small_equivalence_supportedModules Y N)
    hK hff hΘff fun a s => ⟨(supportedRestrictionAt N s).app _ a, by
      have h := congrArg (fun φ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ Z => φ.app _ a)
        (coCartesianSectionsEval_of_restriction_eq N s hΘ)
      simp only [NatTrans.comp_app_apply] at h
      exact h⟩
  refine ⟨Shrink.{u} T, fun a => ((equivShrink T).symm a).1, fun s => ?_⟩
  obtain ⟨t, ht, ⟨e⟩⟩ := hcov s
  refine ⟨equivShrink T ⟨t, ht⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨(hoFunctor.map (supportedCoherent Y N).ι).toFunctor.mapIso e.symm⟩

end DerivedGeometry.Prestack
