import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedFibres
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ThetaExistence
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps

/-!
# Restriction of supported coherent sheaves to ind-coherent sections is fully faithful

When sheaves descend to the affines smooth over a prestack, restriction identifies the supported
coherent sheaves with coCartesian sections of the modules over these affines, so they map fully
faithfully to the sections of the supported coherent modules, and from there to the sections of
any fibrewise Ind-completion, both maps of families being fully faithful on every fibre.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.isFullyFaithful_of_restriction_eq`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.MarkedPair (Descends baseAt)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]
  [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]

/-- **The corestriction of restriction is fully faithful**, when sheaves descend to the affines
smooth over the prestack. -/
theorem isFullyFaithful_of_restriction_eq (hN : IsConicalSupportCondition Y N)
    (hnoeth : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, IsNoetherianRing
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hfin : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (m : ℤ),
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).HasFiniteHomology m)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι)
    {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
    {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i)) :
    Quasicategory.IsFullyFaithful Θ := by
  have := quasicategory_dgAlgebra k
  have := HomInitial.quasicategory_point.{u + 1}
  obtain ⟨hp, hq, hpres, ⟨hiq, hind⟩, -⟩ := hi
  let π := (smoothPoints Y).fromPreimage (modulesOverPoints.proj Y)
  let g := fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})
  have hM := (isCoCartesianFibration_moduleFamilyProj k).of_isPullback
    (isPullback_modulesOverPoints Y)
  have hπ : IsCoCartesianFibration π :=
    hM.of_isPullback (LeftLocalization.isPullback_fromPreimage _ _)
  have he := supportedModulesIncl_comp_fromPreimage Y N
  have := hp.1
  have := hq.1
  have := hπ.1
  have hpres' : ∀ e, IsCoCartesianEdge (supportedModulesProj Y N) e →
      IsCoCartesianEdge π ((supportedModulesIncl Y N).app _ e) := fun e h =>
    isCoCartesianEdge_homOfLE_preimage_inf hM (smoothPoints Y) _
      (fun _ => isCoherentWithSupport_δ_zero_of_mem hN hnoeth hfin hrel)
      (Subcomplex.lift_ι _ _) h
  have hff₁ : ∀ s, InfinityCat.IsFullyFaithful (fibreMap (supportedModulesIncl Y N) he s) :=
    fun s => by
      have := hnoeth s
      exact InfinityCat.isFullyFaithful_iff_isHomEquivalence.2
        isStableCategory_isRightExact_supportedModulesFibre.2.2.isHomEquivalence
  have hff₂ : ∀ s, InfinityCat.IsFullyFaithful (fibreMap i hiq s) := fun s =>
    (hind s).2.2.2.1.toInfinityCat
  obtain ⟨E, hE, hEι⟩ := exists_isEquivalence_qcoh_sections_smoothPoints Y N hd
  -- restriction to sections of the supported coherent modules
  obtain ⟨Θ₀, hΘ₀⟩ : ∃ Θ₀ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections (supportedModulesProj Y N) g : SSet.{u + 1}),
      Θ₀ ≫ (coCartesianSections (supportedModulesProj Y N) g).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) := by
    refine ⟨Subcomplex.lift _ (range_curry_le_coCartesianSections (q := supportedModulesProj Y N)
      (supportedRestriction Y N) ?_ fun F e => isCoCartesianEdge_supportedRestriction Y N F e), ?_⟩
    · rw [supportedRestriction_proj, whiskerLeft_fst]
    · rw [Subcomplex.lift_ι_assoc, lift_fst]
  have hpush : ∀ {W : SSet.{u + 1}} {r : W ⟶ (smoothPoints Y : SSet.{u + 1})}
      (F : (supportedModules Y N : SSet.{u + 1}) ⟶ W)
      {Φ : (coCartesianSections (supportedModulesProj Y N) g : SSet.{u + 1}) ⟶
        coCartesianSections r g},
      Φ ≫ (coCartesianSections r g).ι =
        (coCartesianSections (supportedModulesProj Y N) g).ι ≫ (ihom _).map F ▷ _ →
      (Θ₀ ≫ Φ) ≫ (coCartesianSections r g).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N ≫ F) := fun F Φ h => by
    rw [Category.assoc, reassoc_of% h, whiskerRight_fst, MonoidalClosed.curry_natural_right,
      ← hΘ₀]
    simp only [Category.assoc]
  have hpt : ∀ {L : SSet.{u + 1}} (f f' : L ⟶ (Δ[0] : SSet.{u + 1})), f = f' :=
    fun f f' => stdSimplex.isTerminalObj₀.hom_ext f f'
  have := quasicategory_coCartesianSections_of_innerFibration π g
  have := quasicategory_coCartesianSections_of_innerFibration (supportedModulesProj Y N) g
  obtain ⟨Φ₁, hΦ₁, hΦ₁f⟩ :=
    exists_isFullyFaithful_coCartesianSections_map (g := g) he hπ hp hpres' hff₁
  obtain ⟨Φ₂, hΦ₂, hΦ₂f⟩ :=
    exists_isFullyFaithful_coCartesianSections_map (g := g) hiq hq hp hpres hff₂
  obtain rfl : Θ₀ ≫ Φ₂ = Θ := coCartesianSections_hom_ext
    (congrArg MonoidalClosed.uncurry ((hpush i hΦ₂).trans hΘ.symm)) (hpt _ _)
  have hEΘ : Θ₀ ≫ Φ₁ = (supportedCoherent Y N).ι ≫ E := coCartesianSections_hom_ext
    (congrArg MonoidalClosed.uncurry ((hpush _ hΦ₁).trans
      (hEι.symm.trans (Category.assoc _ _ _).symm))) (hpt _ _)
  have := hE.1
  have h₁ : InfinityCat.IsFullyFaithful (Θ₀ ≫ Φ₁) := hEΘ ▸ isFullyFaithful_comp_of_quasicategory
    (isFullyFaithful_fullSubcomplex_ι _) hE.isFullyFaithful
  exact (isFullyFaithful_comp_of_quasicategory
    (B := (coCartesianSections (supportedModulesProj Y N) g : SSet.{u + 1}))
    (E := (coCartesianSections q g : SSet.{u + 1}))
    (isFullyFaithful_of_comp_right hΦ₁f h₁) hΦ₂f).toQuasicategory

end DerivedGeometry.Prestack

end
