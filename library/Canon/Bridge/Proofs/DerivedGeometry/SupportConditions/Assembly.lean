import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EssentiallySmall
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.IdempotentHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedFibres
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedModulesFamily
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExact
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExistence
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaFullyFaithful
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SectionClasses
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.StableCriterion
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory

/-!
# Assembly of the Ind-coherent sheaves with prescribed support

A functor that corestricts restriction to the coCartesian sections of a fibrewise Ind-completion
exhibits an Ind-completion of the supported coherent sheaves, with its values as compact objects,
as soon as it is fully faithful, has compact values and nothing nonzero is right orthogonal to
them, and sections are detected fully faithfully on a small part of the base.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isIndCompletion_of_restriction`: the criterion.
* `DerivedGeometry.Prestack.exists_isIndCompletion_of_inputs`: both clauses of the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hst : ∀ y, IsStableCategory (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}))
  (hex : ∀ {s t : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (f : Edge s t), ∃ F,
    IsAssociatedFunctor (supportedModulesProj Y N) f F ∧ SSet.IsRightExact F)
  {K : SSet.{u + 1}} [Quasicategory K] (hK : ∀ n, Small.{u} (K.obj n))
  (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
  [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]

include hnoeth hst hex hK

/-- **The criterion for one corestriction of restriction**: from full faithfulness, compact values,
detection and descent it exhibits an Ind-completion with its values as compact objects. -/
theorem isIndCompletion_of_restriction {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    [Quasicategory (coCartesianSections q (j ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hres : Quasicategory.IsFullyFaithful
      (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j))
    (hff : Quasicategory.IsFullyFaithful Θ)
    (hcpt : ∀ a, SSet.IsCardinalCompact.{u} ℵ₀ (Θ.app _ a))
    (horth : ∀ F, (∀ a, Subsingleton (hoObj (Θ.app _ a) ⟶ hoObj F)) →
      IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
        SSet.{u + 1}) F) :
    IsIndCompletion.{u} Θ ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        ∃ a, Nonempty (hoObj (Θ.app (op ⦋0⦌) a) ≅ hoObj x) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_smoothPoints Y
  have hsmall := exists_small_equivalence_supportedModules Y N
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  have := hS.quasicategory
  obtain ⟨hC, hι, -⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet hnoeth
  have := hC.quasicategory
  let g := fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
  have hg : g = fst _ _ ≫ 𝟙 _ := (Category.comp_id _).symm
  have hA := hi.isStableCategory_coCartesianSections hst hsmall hex hg
  have := hA.quasicategory
  have := hi.2.1.1
  have : Quasicategory Z := quasicategory_of_innerFibration q
  have hfin : ∀ (L : SSet.{u + 1}) [L.Finite] (n), Small.{u} (L.obj n) :=
    fun L _ n => Countable.toSmall _
  have hexact : SSet.IsRightExact Θ :=
    isRightExact_of_restriction_eq N hι hdet hi
      (fun L _ s => by
        obtain ⟨hq, hp⟩ := (hi.isStableCategory_isPresentable_fibre hst hsmall s).2
        exact hasColimitsOfShape_of_isCocomplete hp.1 (hfin L))
      (fun L _ {s t} f => by
        obtain ⟨G, hG, hGc, -⟩ :=
          hi.exists_transport_preservesColimitsOfShape hst hsmall hex f
        exact ⟨G, hG, hGc L (hfin L)⟩) hΘ
  obtain ⟨T, hT, hTC⟩ := hi.exists_small_classes hsmall hK (isFullyFaithful_iff.2 hres)
    (isFullyFaithful_iff.2 hff) fun a s =>
    ⟨(supportedRestrictionAt N s).app _ a,
      congrArg (fun φ : (supportedCoherent Y N : SSet.{u + 1}) ⟶ Z => φ.app _ a)
        (coCartesianSectionsEval_of_restriction_eq N s hΘ)⟩
  have hind : IsIndCompletion.{u} Θ := isIndCompletion_of_stable hC hA
    (fun L hL => hi.hasColimitsOfShape_coCartesianSections hst hsmall hex hg hL)
    (hi.hasSmallFillers_coCartesianSections hsmall hK (isFullyFaithful_iff.2 hres)) hff hexact hcpt
    T hTC horth
  have := isIdempotentComplete_hoFunctor_supportedCoherent (Y := Y) (N := N)
  exact ⟨hind, hind.isCardinalCompact_iff⟩

end

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}

/-- **Support conditions from their inputs**: a fibrewise Ind-completion exists and, for each, a
corestriction of restriction exhibits an Ind-completion with its values as compact objects, when
sheaves descend to the smooth affines, sections are detected fully faithfully on a small part of
them, and compact values and detection hold. -/
theorem exists_isIndCompletion_of_inputs {K : SSet.{u + 1}} [Quasicategory K]
    (hK : ∀ n, Small.{u} (K.obj n)) (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
    (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι)
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    (hinputs : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∀ [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
          SSet.{u + 1})]
        [Quasicategory (coCartesianSections q
          (j ▷ Δ[0] ≫ fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})],
      ∀ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) →
          Quasicategory.IsFullyFaithful
              (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) j) ∧
            (∀ a, SSet.IsCardinalCompact.{u} ℵ₀ (Θ.app _ a)) ∧
            ∀ F, (∀ a, Subsingleton (hoObj (Θ.app _ a) ⟶ hoObj F)) →
              IsZeroVertex (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
                SSet.{u + 1}) F) :
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ ∧
          ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            ∃ a, Nonempty (SSet.hoObj (Θ.app (op ⦋0⦌) a) ≅ SSet.hoObj x) := by
  refine ⟨exists_isFibrewiseIndCompletion_supportedModules Y N hN hnoeth hfin hrel,
    fun Z q i hi => ?_⟩
  have := hi.2.1.1
  have := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q
    (fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  have := quasicategory_coCartesianSections_of_innerFibration q
    (j ▷ (Δ[0] : SSet.{u + 1}) ≫ fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  have := quasicategory_smoothPoints Y
  obtain ⟨Θ, hΘ⟩ := exists_sections_restriction_eq (Y := Y) (N := N) hi
  obtain ⟨hres, hcpt, horth⟩ := hinputs Z q i hi Θ hΘ
  have hst := fun y => have := hnoeth y; isStableCategory_supportedModulesFibre (N := N) (y := y)
  exact ⟨Θ, hΘ, isIndCompletion_of_restriction hnoeth hst
    (fun f =>
      let ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hi.1 f
      ⟨F, hF, isRightExact_supportedModulesTransport hN hnoeth hfin hrel hF⟩)
    hK j hi hΘ hres (isFullyFaithful_of_restriction_eq hN hnoeth hfin hrel hd hi hΘ) hcpt horth⟩

end DerivedGeometry.Prestack

end
