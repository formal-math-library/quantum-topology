import Canon.Bridge.Proofs.DerivedGeometry.CoherentCofibres
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EssentiallySmall
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# The modules are the Ind-completion of those with support in the zero section

Over a semifree algebra over a field of characteristic zero with finite type `H₀` and
differentials perfect of Tor amplitude `[0, 1]`, coherent modules with singular support in the
zero section are the perfect ones: they are compact, form a stable subcategory containing the
shifts of the unit, and these detect invertible edges.  So their inclusion exhibits the modules
as their Ind-completion (Arinkin–Gaitsgory, Theorem 4.2.6 and Section 4.4).

## Main results

* `DerivedGeometry.isCardinalCompact_of_isCoherentWithSupport_zeroSection`: they are compact.
* `DerivedGeometry.isIndCompletion_zeroSection`: the Ind-completion.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityFoundations Pretriangulated
open SSet hiding fullSubcomplex

noncomputable section

namespace DerivedGeometry

/-- The algebras of the subtype are semifree. -/
private local instance {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    Fact (IsSemifree R.1) :=
  ⟨R.2⟩

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
  [Algebra.FiniteType k R.1.zeroHomology]
  (hA : (DG.differentials R.1).IsPerfectOfTorAmplitude 0 1)

/-- The coherent modules with singular support in the zero section, as objects of the modules. -/
abbrev zeroSectionObjects : Set ((moduleCategory R) _⦋0⦌) :=
  {v | IsCoherentWithSupport R (DG.zeroSectionLocus R.1) ((moduleCategoryIncl R).app _ v)}

variable {R}

include hA in
/-- Coherent modules with singular support in the zero section are compact. -/
theorem isCardinalCompact_of_isCoherentWithSupport_zeroSection {x : (moduleCategory R) _⦋0⦌}
    (hx : x ∈ zeroSectionObjects R) : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x := by
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let := hoPreadditive hM
  let := suspensionHasShift hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor hM n
  let := cofiberPretriangulated hM (suspensionShiftIso hM)
  let Q : ObjectProperty (hoFunctor.obj (moduleCategory R)) :=
    fun X : hoFunctor.obj (moduleCategory R) =>
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} (X := moduleCategory R) X.as.as
  have hcol : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  obtain ⟨hQi, hQt⟩ := isTriangulated_of_iff_isCardinalCompact (suspensionShiftIso hM)
    (fun _ => Iff.rfl) hM (hasColimitsOfShape_of_isCocomplete hcol fun _ => inferInstance)
    ⟨_, isCardinalCompact_unitObject R⟩ Q fun _ => Iff.rfl
  have : Q.IsStableUnderRetracts := ⟨fun r h => isCardinalCompact_of_retract r h⟩
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨hc, hsupp⟩ := (isCoherentWithSupport_moduleObject_iff P).1 hx
  exact prop_moduleObject_of_mapSupport_subset_zeroSection hA (suspensionShiftIso hM)
    (fun _ => Iff.rfl) Q (isCardinalCompact_unitObject R) hc hsupp

include hA in
/-- **The modules are the Ind-completion of the coherent modules with singular support in the
zero section.** -/
theorem isIndCompletion_zeroSection :
    InfinityCat.IsIndCompletion.{u}
      (fullSubcomplex (moduleCategory R) (zeroSectionObjects R)).ι := by
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  have : IsNoetherianRing R.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have hcol : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have h₀ : ∃ v ∈ zeroSectionObjects R, IsZeroVertex (moduleCategory R) v := by
    obtain ⟨z, hz⟩ := hM.exists_zero
    exact ⟨z, isCoherentWithSupport_of_isZeroVertex (v := algebraVertex R) hz, hz⟩
  have hiso : ∀ {a b : (moduleCategory R) _⦋0⦌}, (hoObj a ≅ hoObj b) →
      a ∈ zeroSectionObjects R → b ∈ zeroSectionObjects R :=
    fun e h => IsCoherentWithSupport.of_iso e.symm h
  have hcof : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ zeroSectionObjects R →
      z.app _ (unitSquareVertex 1 0) ∈ zeroSectionObjects R →
      z.app _ (unitSquareVertex 1 1) ∈ zeroSectionObjects R :=
    fun _ hz hpo h₀ h₁ => IsCoherentWithSupport.of_isPushoutSquare hz hpo h₀ h₁
  have hfib : ∀ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ zeroSectionObjects R →
      z.app _ (unitSquareVertex 1 1) ∈ zeroSectionObjects R →
      z.app _ (unitSquareVertex 0 0) ∈ zeroSectionObjects R :=
    fun _ hz hpb h₀ h₁ => IsCoherentWithSupport.of_isPullbackSquare hz hpb h₀ h₁
  have hC := isStableCategory_fullSubcomplex hM h₀ hiso hcof hfib
  have := hC.quasicategory
  obtain ⟨hright, -⟩ := isExact_fullSubcomplex_ι hM h₀ hiso hcof hfib
  obtain ⟨J, φ, hJ, hφ⟩ :=
    exists_small_equivalence_coherentWithSupport (R := R) (DG.zeroSectionLocus R.1)
  have hfin : ∀ N : SSet.{u + 1},
      HasCardinalLT (Σ n, N.nonDegenerate n) (Cardinal.aleph0 : Cardinal.{u}) → N.Finite :=
    fun N hN => by
      have := (hasCardinalLT_aleph0_iff _).1 hN
      exact ⟨Finite.of_surjective (fun p : Σ n, N.nonDegenerate n => SSet.N.mk p.2.1 p.2.2)
        fun x => ⟨⟨x.dim, x.simplex, x.nonDegenerate⟩, rfl⟩⟩
  have hshift : ∀ n : ℤ,
      moduleObject R ((SemifreeModule.unit R.1.obj).shift n) ∈ zeroSectionObjects R :=
    fun n => (isCoherentWithSupport_moduleObject_iff _).2
      (isCoherent_and_mapSupport_subset_shift_unit R hA n)
  let σ : ℤ → (fullSubcomplex (moduleCategory R) (zeroSectionObjects R) : SSet.{u + 1}) _⦋0⦌ :=
    fun n => ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hshift n)⟩
  let T : Set ((fullSubcomplex (moduleCategory R) (zeroSectionObjects R) : SSet.{u + 1}) _⦋0⦌) :=
    Set.range (φ.app (op ⦋0⦌)) ∪ Set.range σ
  have : Small.{u} T := by
    have := hJ (op ⦋0⦌)
    have := small_range.{u} (φ.app (op ⦋0⦌))
    have := small_range.{u} σ
    exact small_union _ _
  have hT : ∀ a : (fullSubcomplex (moduleCategory R) (zeroSectionObjects R) : SSet.{u + 1}) _⦋0⦌,
      ∃ t ∈ T, Nonempty
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (moduleCategory R)) a.1 ≅
          Truncated.HomotopyCategory.mk t.1) := fun a => by
    obtain ⟨c, ⟨i⟩⟩ := hφ.exists_vertexIso_app a
    exact ⟨_, Or.inl ⟨c, rfl⟩, ⟨(Truncated.mapHomotopyCategory
      ((truncation 2).map (fullSubcomplex (moduleCategory R) (zeroSectionObjects R)).ι)).mapIso
        i.symm⟩⟩
  refine isIndCompletion_of_detecting (fun K hK => hasColimitsOfShape_of_isCocomplete hcol hK)
    (hasSmallFillers_of_locallySmall (exists_small_homSpace_moduleCategory R))
    (isFullyFaithful_fullSubcomplex_ι _)
    (fun a => isCardinalCompact_of_isCoherentWithSupport_zeroSection hA
      ((vertex_mem_fullSubcomplex_iff _).1 a.2))
    T hT (fun N hN => have := hfin N hN
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) N)
    (fun N hN => have := hfin N hN
      fun h x hh => (isRightExact_iff_isColimitCocone _).1 hright N h x hh) ?_
  intro a b e he
  refine detectsInvertible_unitShifts R e ?_
  rintro _ ⟨n, rfl⟩
  exact he _ ⟨_, Or.inr ⟨n, rfl⟩, rfl⟩

end DerivedGeometry

end
