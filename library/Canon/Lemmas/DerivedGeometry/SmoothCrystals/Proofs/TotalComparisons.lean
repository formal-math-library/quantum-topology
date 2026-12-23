import Canon.Lemmas.DerivedGeometry.FamilyTotalLocalization
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PointComparisons
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.FurtherTheory.GluedHomology.IsoTransport
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.EquivalentOverFibre

/-!
# From families at dg points to functors of the whole families

A family of modules at dg points whose functors are localisations gives one functor from the tuples
of complexes on all smooth schemes to the family of the categories of sheaves on their stacks.  It
is a localisation, and it keeps inverse images and tensor products.

## Main results

* `DerivedGeometry.IsFamilyComparison.exists_total`
* `DerivedGeometry.exists_isQCohComparison`, `DerivedGeometry.exists_isCrystalComparison`
* `DerivedGeometry.IsCompatibleLocalization.isDModuleLocalization`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack InfinityCat.RelativeLocalization

/-- Pairs of chains are chains of pairs. -/
theorem isIso_toPairs (C : Type (u + 1)) [Category.{u} C] : IsIso (QCohFibration.toPairs C) :=
  ⟨{ app := fun _ => ↾fun x =>
      (((x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up :
        ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _),
       ((x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.snd _ _ :
        ComposableArrows FinPtd.{u + 1} _))
     naturality := fun _ _ _ => rfl }, rfl, rfl⟩

section Total

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {k : Type u} [CommRing k] [Algebra ℚ k] {G : C ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)} {W : MorphismProperty T}

/-- **A comparison by a family of modules is one functor**, a localisation that keeps pullbacks and
tensor products. -/
theorem IsFamilyComparison.exists_total (h : IsFamilyComparison pr G W Φ Λ)
    (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ) [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W)) :
    ∃ Ψ : nerve T ⟶ QCohFibration.total G, Ψ ≫ familyProj G = nerveMap pr ∧
      InfinityCat.IsLocalization Ψ {e | W (e : ComposableArrows T 1).hom} ∧
      (∀ {A B : T} (φ : A ⟶ B), pr.IsStronglyCocartesian (pr.map φ) φ →
        IsCoCartesianEdge (familyProj G) (Ψ.app _ (ComposableArrows.mk₁ φ))) ∧
      ∀ c, Λ c ≫ sheavesAt G c = (operatorFibre pr c).ι ≫ Ψ := by
  have := isIso_toPairs C
  obtain ⟨Ψ, h₁, h₂, h₃⟩ := h.toIsFamilyOver.exists_toTotal
  exact ⟨Ψ, congrArg (· ≫ QCohFibration.toPairs C) h₁,
    isLocalization_of_fibres hp hWiso hW h₁ h₂ h₃ h.isLocalization,
    fun φ hφ => InfinityCat.Monadicity.isCoCartesianEdge_comp_iso (QCohFibration.toPairs C) (h₂ φ hφ),
    fun c => sheavesAt_eq_inclusion G c ▸ h₃ c⟩

/-- The functors of a family are symmetric monoidal. -/
theorem IsFamilyOver.isSymMonFunctor_fibre (h : IsFamilyOver pr G Φ Λ)
    (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
      ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ) (c : C) :
    IsSymMonFunctor ((operatorFibre pr c).ι ≫ operatorToNFin pr) (qcohProj (G.obj c)) (Λ c) :=
  (FurtherTheory.GluedHomology.isSymMonFunctor_iso_comp_iff (nerveFamilyFibreIso pr c) (by
    rw [← Category.assoc, nerveFamilyFibreIso_hom_ι]
    rfl)).1 (h.isSymMonFunctor hp)

end Total

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {F : P.FullSubcategory ⥤ Prestack k} {Φ₀ : qcohPairs F ⟶ moduleFamily k}
  {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)} {Φ : crystalPairs F ⟶ moduleFamily k}
  {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}

/-- The comparison of quasi-coherent sheaves. -/
theorem exists_isQCohComparison (h : IsQCohPointComparison F Φ₀ Λ₀) :
    ∃ Ψ, IsQCohComparison F Ψ Λ₀ := by
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := h.exists_total
    (fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f)
    (fun _ _ _ hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso hf)
    (Scheme.KFlatTuple.verticalPart_quasiIso ▸
      Scheme.KFlatTuple.isStableVertical_verticalQuasiIso)
  exact ⟨Ψ, ⟨h₁, h₂⟩, h₃, h₄⟩

variable [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom]

/-- Pullback forgets the action of differential operators. -/
theorem IsForgetfulSquare.isForgetfulPullback {X : P.FullSubcategory}
    {q : F.obj X ⟶ deRham (F.obj X)} (h : IsForgetfulSquare q (Λ X) (Λ₀ X)) :
    IsForgetfulPullback q (Λ X) (Λ₀ X) := by
  obtain ⟨v, hv, h⟩ := h
  obtain rfl : v = forgetOver X := (cancel_mono (operatorFibre _ X).ι).1 hv
  exact h

/-- The comparison of crystals with D-modules, for the derived stacks of the schemes. -/
theorem exists_isCrystalComparison (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) (h : IsCrystalPointComparison F Φ Λ) :
    ∃ Ψ, IsCrystalComparison F Ψ Λ := by
  have hP (X) (hX : P X) : Smooth X.hom := hP ⟨X, hX⟩
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := h.exists_total (DModuleTuple.hasCoCartesianLifts_of_smooth hP)
    (fun _ _ f hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso (f := f.1) hf)
    (DModuleTuple.isStableVertical_verticalPart hP)
  exact ⟨Ψ, ⟨η, hη⟩, ⟨h₁, h₂⟩, h₃, h₄⟩

/-- The derived category of D-modules on one scheme. -/
theorem IsCompatibleLocalization.isDModuleLocalization
    (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) (hΦ : IsCrystalPointComparison F Φ Λ)
    {X : P.FullSubcategory} {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ DMod (F.obj X)}
    (h : IsCompatibleLocalization (Λ X) L) : IsDModuleLocalization (Λ X) L := by
  obtain ⟨hL, s, i, ⟨e⟩, hs, h⟩ := h
  obtain rfl : s = singlesOver X := (cancel_mono (operatorFibre _ X).ι).1 hs
  have : Quasicategory (DMod (F.obj X) : SSet.{u + 1}) := quasicategory_qcoh (deRham (F.obj X))
  have := quasicategory_dgAlgebra k
  have hp := (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (deRham (F.obj X))).isCoCartesianFibration
  have := hp.1
  let j : i ≅ ofKFlat X.obj := Functor.fullyFaithfulCancelRight
    ((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ))
    (e ≪≫ (SmoothCrystals.fromKFlatIso X.obj).symm)
  have hj : AreNaturallyEquivalent (nerveMap (ofKFlat X.obj) ≫ L) (nerveMap i ≫ L) :=
    (CoherentNerve.areNaturallyEquivalent_nerveMap j.symm).comp_right L
  exact ⟨⟨η.app X, hη X⟩, hL,
    hΦ.isSymMonFunctor_fibre (DModuleTuple.hasCoCartesianLifts_of_smooth fun X h => hP ⟨X, h⟩) X,
    CatTransfer.areNaturallyEquivalentOver_trans hp hj.comp_fibre_ι h⟩

end DerivedGeometry
