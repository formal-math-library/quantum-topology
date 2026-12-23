import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ArtinStackTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SmoothDescentTStructure
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.AtlasSmallness
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.ZeroSectionSheaves
import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentClauses
import Canon.DerivedGeometry.FlatDescent.Proofs
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory

/-!
# Ind-coherent sheaves with prescribed support on a quasi-smooth stack

On a quasi-smooth stack whose sheaves satisfy smooth descent, let restriction to the affines
smooth over it exhibit, for each closed conical support condition, the coCartesian sections of a
fibrewise Ind-completion as the Ind-completion of the coherent sheaves with that support.  Then
the coherent sheaves supported in a condition containing the zero sections have all the properties
of 4.4 in the paper of Arinkin and Gaitsgory on singular support: those of the zero section itself
supply the compact sheaves that detect zero.

## Main results

* `DerivedGeometry.Prestack.supportedCoherent_clauses_of_isQuasiSmoothStack`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Ind-coherent sheaves with prescribed support on a quasi-smooth stack**, from
smooth descent and the description of ind-coherent sheaves by sections over smooth affines. -/
theorem supportedCoherent_clauses_of_isQuasiSmoothStack (hY : IsQuasiSmoothStack Y)
    (hΔ : HasAffineDiagonal Y.proj)
    (hres : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι))
    (hsec : ∀ (N : SupportCondition Y), IsConicalSupportCondition Y N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (smoothPoints Y : SSet.{u + 1}))
        (i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i →
        ∃ Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (supportedRestriction Y N ≫ i) ∧
            IsIndCompletion.{u} Θ)
    {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N)
    (h0 : ∀ y, DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⊆ N y) :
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
  have hArt := hY.isArtinStack hΔ
  have hA := hY.isQuasiSmoothAlgebra
  have hT : InfinityCat.IsEquivalence (toAnimated k) := isEquivalence_toAnimated k
  have := quasicategory_smoothPoints Y
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have hco : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsNoetherianRing
          (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1) ∧
        (DGModule.self (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj).IsCoherent :=
    fun y => have := hft y; ⟨Algebra.FiniteType.isNoetherianRing k _, isCoherent_self _ (hA y)⟩
  have hrel := fun (y y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (f : SSet.Edge y y')
    (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((smoothPoints.algebra Y).app _ y')).1) hφ =>
    tangentClassMap_bijective_of_smoothPoints Y hft hA f φ hφ
  have h₀ := isConicalSupportCondition_zeroSection Y hft hA
  obtain ⟨s, hs, hdetect⟩ := exists_compact_detecting_supportedCoherent Y (N' := N)
    (fun y => (zeroSectionCondition_apply Y hft hA y).trans_subset (h0 y)) hft
    (isIndCompletion_supportedCoherent_zeroSection Y (descends_smoothPoints Y hres)
      (zeroSectionCondition Y) h₀ (zeroSectionCondition_apply Y hft hA) hft hA hrel (hsec _ h₀))
  obtain ⟨P, Q, hPQ, hP⟩ := exists_isTStructure_eq_atlas hT hres
  have hQ := isTStructure_connectiveSheaves_rightOrthogonal hArt hPQ fun ι _ v hv => (hP ι v hv).1
  obtain ⟨-, -, ι, _, v, hv⟩ := hArt
  obtain ⟨hf, hg⟩ := smallness_of_isSmoothAtlas hT
    (fun R S φ hφ W hW hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 W hW hR).2.2.2.1)
    Y v hv
  obtain ⟨κ, g, hg⟩ := hg N
  exact supportedCoherent_indCompletion_clauses hco h0 g hg hf hQ s hs hdetect
    (exists_isFibrewiseIndCompletion_supportedModules Y N hN
      (fun y => (hco y).1) (fun y m => (hco y).2.2 m) hrel)
    (hsec N hN)

end DerivedGeometry.Prestack

end
