import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.CompactValues
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SemiLevels

/-!
# The family of values along the levels of the semisimplices

On a quasi-smooth stack let restriction of coCartesian sections of a fibrewise Ind-completion of
the supported coherent modules along the levels of the semisimplices of an atlas be fully
faithful.  The pulled back family then has stable fibres, compared additively with those of the
completion, and the sections embed fully faithfully into its sections, with their values.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_twistSetting`: the family and the embedding.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.FreeSections
open DerivedGeometry.tuplePower

attribute [local instance] uliftCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  (hY : IsQuasiSmoothStack Y) {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]
  [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
    SSet.{u + 1})]
  (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))

include hY hi in
/-- **The pulled back family along the levels and the embedding of sections into its sections.** -/
theorem exists_twistSetting
    (hres : ∀ [Quasicategory (coCartesianSections q ((semiLevels.{u} ≫ j) ▷ Δ[0] ≫
        fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})],
      Quasicategory.IsFullyFaithful
        (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
          (semiLevels.{u} ≫ j))) :
    ∃ (_ : InnerFibration (Limits.pullback.snd q (semiLevels.{u} ≫ j)))
      (_ : Quasicategory (sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ :
        SSet.{u + 1}))
      (hst : ∀ b : ULift.{u + 1} SemiSimplexCategory, IsStableCategory
        (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
          SSet.{u + 1})),
      (letI : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
          (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
          fun _ => indFibrePreadditive (fun y => (noetherian_isCoherent_smoothPoints hY y).1) hi _
       letI : ∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
          (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
            SSet.{u + 1})).HomotopyCategory :=
          fun b => hoPreadditive (hst b)
       ∀ b : ULift.{u + 1} SemiSimplexCategory,
          (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex b).hom).Additive) ∧
      ∃ v : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
          sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ,
        Quasicategory.IsFullyFaithful v ∧
        (∀ b : ULift.{u + 1} SemiSimplexCategory,
          v ≫ value (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ b ≫
            (fibreIsoOfIsPullback (IsPullback.of_hasPullback q (semiLevels.{u} ≫ j))
              (nerveEquiv.symm b)).hom ≫
              (InfinityCat.fibre q ((semiLevels.{u} ≫ j).app _ (nerveEquiv.symm b))).ι =
          coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
            ((semiLevels.{u} ≫ j).app _ (nerveEquiv.symm b))) ∧
        (∀ (w : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
            SSet.{u + 1}) _⦋0⦌) (θ : (nerve (ULift.{u + 1} SemiSimplexCategory)) _⦋1⦌),
          IsCoCartesianEdge (Limits.pullback.snd q (semiLevels.{u} ≫ j))
            (((homVertexEquiv _ (Limits.pullback q (semiLevels.{u} ≫ j))).symm
              (v.app _ w).1).app _ θ)) ∧
        ∀ w : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
            SSet.{u + 1}) _⦋0⦌,
          (homVertexEquiv _ (Limits.pullback q (semiLevels.{u} ≫ j))).symm (v.app _ w).1 ≫
              Limits.pullback.fst q (semiLevels.{u} ≫ j) =
            (semiLevels.{u} ≫ j) ≫
              (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm w.1.1 := by
  have hnoeth := fun y => (noetherian_isCoherent_smoothPoints hY y).1
  have hst₀ : ∀ y, IsStableCategory
      (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}) :=
    fun y => have := hnoeth y; isStableCategory_supportedModulesFibre
  have hsmall := exists_small_equivalence_supportedModules Y N
  have hq := hi.2.1
  have := hq.1
  have := HomInitial.quasicategory_point.{u + 1}
  have := quasicategory_coCartesianSections_of_innerFibration q
    ((semiLevels.{u} ≫ j) ▷ (Δ[0] : SSet.{u + 1}) ≫
      fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}))
  have hp := hq.of_isPullback (IsPullback.of_hasPullback q (semiLevels.{u} ≫ j))
  have := hp.1
  have : Quasicategory (sectionsIn (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ :
      SSet.{u + 1}) := quasicategory_fullSections_of_quasicategory
  have hq' : ∀ y, IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}) := fun y =>
    (hi.isStableCategory_isPresentable_fibre hst₀ hsmall y).1
  have hp' : ∀ b : ULift.{u + 1} SemiSimplexCategory, IsStableCategory
      (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
        SSet.{u + 1}) :=
    fun b => isStableCategory_of_iso (levelFibreIso semiLevels_app_vertex b).symm (hq' _)
  refine ⟨inferInstance, inferInstance, hp', ?_,
    exists_restriction_sectionsIn hq (semiLevels.{u} ≫ j) hres⟩
  intro b
  obtain ⟨-, _, hps⟩ := hi.isStableCategory_isPresentable_fibre hst₀ hsmall
    (j.app _ (nerveEquiv.symm (semiIndex.{u}.obj b)))
  have := (hp' b).quasicategory
  exact additive_mapHo_of_preservesDiscrete.{u} (hp' b) (hq' _)
    ((isEquivalence_of_isIso_map
      (levelFibreIso (q := q) (j := j) semiLevels_app_vertex b).hom).isPresentable_iff.2 hps).1
    fun S _ => preservesColimitsOfShape_of_isIso
      (levelFibreIso (q := q) (j := j) semiLevels_app_vertex b).hom

end DerivedGeometry.Prestack

end
