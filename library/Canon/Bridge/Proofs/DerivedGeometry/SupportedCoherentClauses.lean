import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentInd
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport

/-!
# Ind-coherent sheaves with prescribed support on a prestack

For a prestack over a field whose quasi-coherent sheaves have a t-structure and supported coherent
sheaves that are compact and detect zero, and whose restriction to smooth affines exhibits
coCartesian sections as an Ind-completion, the coherent sheaves with support in a condition that
contains the zero sections have all the properties of 4.4 in the paper of Arinkin and Gaitsgory on
singular support: they are stable and idempotent complete, their Ind-completion maps to the
quasi-coherent sheaves compatibly with a t-structure, and it is the category of coCartesian
sections over the affines smooth over the prestack.

## Main results

* `DerivedGeometry.Prestack.supportedCoherent_indCompletion_clauses`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations
open scoped Cardinal

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Ind-coherent sheaves with prescribed support.** Given the properties of the quasi-coherent
sheaves on `Y` and the description of coCartesian sections over the affines smooth over `Y` as an
Ind-completion, the coherent sheaves with support in `N` contain the perfect sheaves, form a stable
idempotent complete subcategory, have an Ind-completion, and for any Ind-completion the extension
of the inclusion, its t-structure and the comparison with coCartesian sections are as expected. -/
theorem supportedCoherent_indCompletion_clauses {Y : Prestack k} {N : SupportCondition Y}
    (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsNoetherianRing
        (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
      (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).IsCoherent)
    (hN : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      haveI : Fact (IsSemifree (algebraOf ((smoothPoints.algebra Y).app _ y)).1) :=
        ⟨(algebraOf ((smoothPoints.algebra Y).app _ y)).2⟩;
      DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⊆ N y)
    {ι : Type u} (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (hg : ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
      ∃ i, Nonempty (hoObj (g i).1 ≅ hoObj s.1))
    (hf : HasSmallFillers.{u} (QCoh Y : SSet.{u + 1}))
    (hQ : IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
      (rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)))
    {κ : Type*} (s : κ → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (hsc : ∀ i, SSet.IsCardinalCompact.{u} ℵ₀ (s i).1)
    (hdetect : ∀ F : (QCoh Y : SSet.{u + 1}) _⦋0⦌, (∀ (i : κ) (n : ℤ) (x : _),
      InfinityCat.IsShift (QCoh Y : SSet.{u + 1}) n (s i).1 x →
        Subsingleton (hoObj x ⟶ hoObj F)) → IsZeroVertex (QCoh Y : SSet.{u + 1}) F)
    (hfib : ∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    (hsec : ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
      (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
      ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
          (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
        Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
            MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
          IsIndCompletion.{u} Θ) :
    let C := supportedCoherent Y N
    let Q' := rightOrthogonal (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y)
    (∀ x, IsPerfectObject Y x → x ∈ C.obj (op ⦋0⦌)) ∧
    (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
      SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
    IsTStructure (QCoh Y : SSet.{u + 1}) (connectiveSheaves Y) Q' ∧
    (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
    (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
      IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i) ∧
    ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
      (∃ Ψ : I ⟶ (QCoh Y : SSet.{u + 1}),
        SSet.PreservesSmallColimits.{u} Ψ ∧ SSet.NatEquiv (j ≫ Ψ) C.ι) ∧
      (∀ Ψ : I ⟶ (QCoh Y : SSet.{u + 1}),
        SSet.PreservesSmallColimits.{u} Ψ → SSet.NatEquiv (j ≫ Ψ) C.ι →
        let P := {x | Ψ.app (op ⦋0⦌) x ∈ connectiveSheaves Y}
        let Q := rightOrthogonal I P
        IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
          (coconnectiveUpTo (QCoh Y : SSet.{u + 1}) Q' (-n))) ∧
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
        let L := coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
        ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
          Θ ≫ L.ι ≫ fst _ _ =
              MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
            ∃ E : I ⟶ (L : SSet.{u + 1}),
              InfinityCat.IsEquivalence E ∧ SSet.NatEquiv (j ≫ E) Θ := by
  intro C Q'
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, hc, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  obtain ⟨hs, hr, hl⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet
    fun y => (hY y).1
  have hperf : ∀ x, IsPerfectObject Y x → x ∈ C.obj (op ⦋0⦌) := fun x hx =>
    mem_supportedCoherent_of_isPerfectObject hY hN hx
  refine ⟨hperf, ⟨hs, hr, hl, isIdempotentComplete_supportedCoherent_of_hasSmallColimits hc⟩, hQ,
    exists_isIndCompletion_supportedCoherent g hg hf, hfib, fun I j hj =>
      ⟨exists_extension_supportedCoherent g hg hf hs hr hc hj, fun Ψ hΨ hψ => ?_,
        fun Z q i hi => ?_⟩⟩
  · exact tStructure_extension_supportedCoherent g hg hf hs hc
      exists_isTriangulated_hoFunctor hQ hj
      s hsc hdetect hΨ hψ
  · obtain ⟨Θ, hΘ, hind⟩ := hsec Z q i hi
    exact ⟨Θ, hΘ,
      exists_isEquivalence_of_isIndCompletion_supportedCoherent g hg hf hj hind⟩

end DerivedGeometry.Prestack

end
