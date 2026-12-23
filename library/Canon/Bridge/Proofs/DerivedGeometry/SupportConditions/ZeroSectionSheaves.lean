import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroSectionFamily
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EquivalenceCancel
import Canon.InfinityCat.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsSections
import Canon.Lemmas.InfinityCat.IndCompletionDetection
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits

/-!
# Quasi-coherent sheaves and coherent sheaves supported in the zero section

On a prestack along whose smooth affines sheaves descend, the quasi-coherent sheaves are the
coCartesian sections of the fibrewise Ind-completion of the coherent modules supported in the
zero section.  So where these sections are the Ind-completion of the coherent sheaves with that
support, as on global complete intersection stacks, those sheaves are compact in the
quasi-coherent sheaves and detect the zero ones, and so they do in any larger support.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 4.4 and Corollary 9.2.7.

## Main results

* `DerivedGeometry.Prestack.isIndCompletion_supportedCoherent_zeroSection`
* `DerivedGeometry.Prestack.exists_compact_detecting_supportedCoherent`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.MarkedPair (Descends baseAt)
open scoped Cardinal

noncomputable section

namespace DerivedGeometry

/-- Coherence with support passes to larger supports. -/
theorem IsCoherentWithSupport.mono {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {N N' : Set (PrimeSpectrum (DG.SingularityRing R.1))} {v : (moduleFamily k) _⦋0⦌}
    (h : IsCoherentWithSupport R N v) (hle : N ⊆ N') : IsCoherentWithSupport R N' v := by
  obtain ⟨e, hs⟩ := h
  subst e
  exact ⟨rfl, fun a => ⟨(hs a).1, (hs a).2.trans hle⟩⟩

end DerivedGeometry

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)
  [Quasicategory (smoothPoints Y : SSet.{u + 1})]

/-- **The quasi-coherent sheaves are the Ind-completion of the coherent sheaves supported in the
zero section**, when sheaves descend to the smooth affines and the sections of a fibrewise
Ind-completion are the Ind-completion of these sheaves. -/
theorem isIndCompletion_supportedCoherent_zeroSection
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι)
    (N : SupportCondition Y) (hN : IsConicalSupportCondition Y N)
    (h0 : ∀ y, N y = DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hA : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, (DG.differentials
      (algebraOf ((smoothPoints.algebra Y).app _ y)).1).IsPerfectOfTorAmplitude 0 1)
    (hrel : ∀ (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ y')).1),
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ f.edge →
        Function.Bijective (DG.tangentClassMap φ))
    (hsec : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
        ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
            IsIndCompletion.{u} Θ) :
    IsIndCompletion.{u} (supportedCoherent Y N).ι := by
  obtain ⟨Θ, hΘ, hind⟩ := hsec _ _ _ (isFibrewiseIndCompletion_zeroSection Y N hN h0 hft hA hrel)
  obtain ⟨E, hE, hEΘ⟩ := exists_isEquivalence_qcoh_sections_smoothPoints Y N hd
  obtain rfl : (supportedCoherent Y N).ι ≫ E = Θ := coCartesianSections_hom_ext
    (congrArg MonoidalClosed.uncurry ((Category.assoc _ _ _).trans (hEΘ.trans hΘ.symm)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact hind.of_comp_isEquivalence hE fun K hK p _ => isCocomplete_qcoh Y K hK p

omit [Quasicategory (smoothPoints Y : SSet.{u + 1})] in
/-- Coherent sheaves supported in a condition whose Ind-completion is the quasi-coherent sheaves
lie in those supported in a larger one, are compact and detect the zero sheaves. -/
theorem exists_compact_detecting_supportedCoherent {N N' : SupportCondition Y}
    (hle : ∀ y, N y ⊆ N' y)
    (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
      (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hN : IsIndCompletion.{u} (supportedCoherent Y N).ι) :
    ∃ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌ →
        (supportedCoherent Y N' : SSet.{u + 1}) _⦋0⦌,
      (∀ i, SSet.IsCardinalCompact.{u} ℵ₀ (s i).1) ∧
        ∀ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (∀ i (n : ℤ) (x : _),
          InfinityCat.IsShift (QCoh Y : SSet.{u + 1}) n (s i).1 x →
            Subsingleton (hoObj x ⟶ hoObj F)) → IsZeroVertex (QCoh Y : SSet.{u + 1}) F := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  obtain ⟨hC, hright, -⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet
    fun y => have := hft y; Algebra.FiniteType.isNoetherianRing k _
  have := hS.quasicategory
  have := hC.quasicategory
  have hmem : ∀ a : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
      a.1 ∈ (supportedCoherent Y N').obj (op ⦋0⦌) := fun a =>
    (vertex_mem_fullSubcomplex_iff _).2 fun y =>
      ((vertex_mem_fullSubcomplex_iff _).1 a.2 y).mono (hle y)
  refine ⟨fun a => ⟨a.1, hmem a⟩, fun a => hN.2.2.2.2.1 a, fun F hF => ?_⟩
  obtain ⟨z, hz⟩ := hC.exists_zero
  let := hoPreadditive hS
  obtain ⟨ε, -⟩ := TwoCells.exists_homMk_eq (E := (QCoh Y : SSet.{u + 1}))
    (0 : hoObj ((supportedCoherent Y N).ι.app _ z) ⟶ hoObj F)
  exact isZeroVertex_of_isStronglyFinal hS.exists_zero
    (hN.isStronglyFinal_of_subsingleton_hom
      (fun n => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
      (fun n h x hh => (isRightExact_iff_isColimitCocone _).1 hright _ h x hh)
      ((isStronglyFinal_iff_isHomTerminal z).2 hz.2) ε
      fun a => hF a 0 _ ⟨Iso.refl _⟩)

end DerivedGeometry.Prestack

end
