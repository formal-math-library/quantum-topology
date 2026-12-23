import Canon.InfinityCat.Adjunction
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.SupportedClosure
import Canon.Lemmas.InfinityCat.Proofs.ClosureCoreflection
import Canon.Lemmas.InfinityCat.Proofs.IndCompletionRestriction
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# The objects with prescribed support as an Ind-completion and a coreflective subcategory

In a locally small Ind-completion of the coherent modules whose compact objects are the coherent
ones, the objects with singular support in a conic closed `N` are the Ind-completion of the
coherent modules with singular support in `N`, and their inclusion has a right adjoint which
preserves small colimits.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, 4.1 and Corollary 4.3.2.

## Main results

* `DerivedGeometry.exists_indCompletion_supportedObjects`.
* `DerivedGeometry.exists_rightAdjoint_supportedObjects`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {C : SSet.{u + 1}} {j : coherentModules R ⟶ C} (hj : InfinityCat.IsIndCompletion.{u} j)
  {Ψ : C ⟶ moduleCategory R} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)] [CategoryTheory.IsTriangulated (hoFunctor.obj C)]
  [HasCoproducts.{u} (hoFunctor.obj C)] [LocallySmall.{u} (hoFunctor.obj C)]
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  [HasZeroObject (hoFunctor.obj (moduleCategory R))]
  [Preadditive (hoFunctor.obj (moduleCategory R))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
  [Pretriangulated (hoFunctor.obj (moduleCategory R))]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (ψ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  (hdist' : ∀ T : Triangle (hoFunctor.obj (moduleCategory R)),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
  (hC : IsStableCategory C) (hcC : SSet.IsCocomplete.{u} C)
  (hcpt : ∀ x, SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
    ∃ a, Nonempty (hoObj (j.app (op ⦋0⦌) a) ≅ hoObj x))
  (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
    (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
  {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} (hN : DG.IsConicClosed N)
  [IsNoetherianRing (DG.SingularityRing R.1)] [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]
  {ι : Type u} (g : ι → (coherentModules R : SSet.{u + 1}) _⦋0⦌)
  (hg : ∀ x, ∃ i, Nonempty
    (HomotopyCategory.mk (V := (truncation 2).obj (coherentModules R : SSet.{u + 1})) (g i) ≅
      HomotopyCategory.mk x))

include hj hΨ hψ φ hdist ψ hdist' hC hcC hcpt hloc hN hg

/-- **The Ind-completion.** The natural map from the coherent modules supported in `N` to the
objects supported in `N` exhibits an Ind-completion. -/
theorem exists_indCompletion_supportedObjects :
    ∃ i : (InfinityCat.fullSubcomplex (coherentModules R)
        (supportedCoherentAlong j N) : SSet.{u + 1}) ⟶
      InfinityCat.fullSubcomplex C (supportedAlong j N),
      i ≫ (InfinityCat.fullSubcomplex C (supportedAlong j N)).ι =
          (InfinityCat.fullSubcomplex (coherentModules R)
            (supportedCoherentAlong j N)).ι ≫ j ∧
        InfinityCat.IsIndCompletion.{u} i := by
  obtain ⟨_, _, -, -, hval, -⟩ := id hj
  have h : ∀ y ∈ supportedGenerators j N g, SSet.IsCardinalCompact.{u} Cardinal.aleph0 y := by
    rintro _ ⟨i, -, rfl⟩
    exact hval (g i)
  rw [supportedCoherentAlong,
    supportedObjects_eq_smallColimitClosure hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist']
  exact hj.exists_restrict_smallColimitClosure hcC hloc (fun x hx => (hcpt x).1 hx) _ h

/-- **The coreflection.** The inclusion of the objects supported in `N` has a right adjoint
preserving small colimits. -/
theorem exists_rightAdjoint_supportedObjects :
    let sup := InfinityCat.fullSubcomplex C (supportedAlong j N)
    ∃ (hS : SSet.Quasicategory (sup : SSet.{u + 1})) (hQ : SSet.Quasicategory C) (G : C ⟶ sup),
      Nonempty (InfinityCat.Adjunction (C := ⟨sup, hS⟩) (D := ⟨C, hQ⟩)
        (InducedCategory.homMk sup.ι) (InducedCategory.homMk G)) ∧
      SSet.PreservesSmallColimits.{u} G := by
  obtain ⟨_, _, -, -, hval, -⟩ := id hj
  have h : ∀ y ∈ supportedGenerators j N g, SSet.IsCardinalCompact.{u} Cardinal.aleph0 y := by
    rintro _ ⟨i, -, rfl⟩
    exact hval (g i)
  let T : Set (C _⦋0⦌) := Set.range fun i => j.app _ (g i)
  have : Small.{u} T := small_of_surjective Set.rangeFactorization_surjective
  have hTdet : DetectsInvertible T := detectsInvertible_of_orthogonal hC T fun Y hY => by
    obtain ⟨z, hz⟩ := hC.exists_zero
    have := isTriangulated_valueObjects hj φ hdist hC hcC hcpt
    have hzK : SSet.IsCardinalCompact.{u} Cardinal.aleph0 z := (hcpt z).2
      ((valueObjects j).prop_of_isZero (isZero_hoObj_of_isZeroVertex hz))
    have hY0 : IsZero (hoObj Y : hoFunctor.obj C) :=
      @isZero_of_compact_homs _ C _ _ (inferInstanceAs (Preadditive (hoFunctor.obj C))) j hj
        hcC z hz hzK Y fun x hx f => by
          obtain ⟨a, ⟨e⟩⟩ := (hcpt x).1 hx
          obtain ⟨i, ⟨e'⟩⟩ := hg a
          have := hY _ ⟨i, rfl⟩
          exact (cancel_epi ((mapHomotopyCategory ((truncation 2).map j)).mapIso e' ≪≫ e).hom).1
            (Subsingleton.elim (α := hoObj (j.app _ (g i)) ⟶ hoObj Y) _ _)
    exact isZeroVertex_of_iso ((isZero_hoObj_of_isZeroVertex hz).iso hY0) hz
  rw [supportedObjects_eq_smallColimitClosure hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist']
  exact Generation.exists_rightAdjoint_smallColimitClosure φ hdist hC hcC hloc T
    (by rintro _ ⟨i, rfl⟩; exact hval (g i)) hTdet _ h
    (supportedGenerators_shift hj hΨ hψ φ hdist hC hcC hcpt hN g hg ψ hdist')

end DerivedGeometry

end
