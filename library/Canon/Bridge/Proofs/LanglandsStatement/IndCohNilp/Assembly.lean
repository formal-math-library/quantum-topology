import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothClauses
import Canon.ClassicalLanglands.Curve
import Canon.DerivedGeometry.SmoothDescent.Proofs.Clauses
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Ind-coherent sheaves with nilpotent singular support, from the geometry of local systems

For a reductive group a classifying stack exists and the zero section of the singularities of the
stack of local systems lies in the global nilpotent cone.  So, where that stack is quasi-smooth,
the cone is a conical support condition and the sections over
smooth affines give Ind-completions of the coherent sheaves with prescribed support, the coherent
sheaves with nilpotent singular support and their Ind-completion are as the theorem on them says.

See more: Arinkin–Gaitsgory, singular support paper, Sections 4.4 and 11.1.

## Main results

* `LanglandsStatement.indCoh_nilpotentSupport_of_geometry`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat
open Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsStatement

/-- **Ind-coherent sheaves with nilpotent singular support**, from the geometry of the stack of
local systems and the description of ind-coherent sheaves with conical support by sections over
smooth affines. -/
theorem indCoh_nilpotentSupport_of_geometry (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    (hLS : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      Prestack.IsQuasiSmoothStack (localSystems X BG) ∧
        HasAffineDiagonal (localSystems X BG).proj ∧
          Prestack.IsConicalSupportCondition (localSystems X BG) (nilpotentSupport X H η))
    (hsec : ∀ BG : Prestack k, Prestack.IsQuasiSmoothStack (localSystems X BG) →
      ∀ N : Prestack.SupportCondition (localSystems X BG),
        Prestack.IsConicalSupportCondition (localSystems X BG) N →
      ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1}))
        (i : (Prestack.supportedModules (localSystems X BG) N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj (localSystems X BG) N) q i →
        ∃ Θ : (Prestack.supportedCoherent (localSystems X BG) N : SSet.{u + 1}) ⟶
            (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) : SSet.{u + 1})
              Δ[0]) : SSet.{u + 1}),
          Θ ≫ (coCartesianSections q (fst (Prestack.smoothPoints (localSystems X BG) :
              SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
              MonoidalClosed.curry (Prestack.supportedRestriction (localSystems X BG) N ≫ i) ∧
            IsIndCompletion.{u} Θ) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      let LS := localSystems X BG
      let N := nilpotentSupport X H η
      let C := Prestack.supportedCoherent LS N
      let Q' := rightOrthogonal (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS)
      (∀ x, Prestack.IsPerfectObject LS x → x ∈ C.obj (op ⦋0⦌)) ∧
      (SSet.IsStableCategory (C : SSet.{u + 1}) ∧ SSet.IsRightExact C.ι ∧
        SSet.IsLeftExact C.ι ∧ SSet.IsIdempotentComplete (C : SSet.{u + 1})) ∧
      IsTStructure (Prestack.QCoh LS : SSet.{u + 1}) (Prestack.connectiveSheaves LS) Q' ∧
      (∃ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j) ∧
      (∃ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
        IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i) ∧
      ∀ (I : SSet.{u + 1}) (j : (C : SSet.{u + 1}) ⟶ I), IsIndCompletion.{u} j →
        (∃ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ ∧ AreEquivalentFunctors (j ≫ Ψ) C.ι) ∧
        (∀ Ψ : I ⟶ (Prestack.QCoh LS : SSet.{u + 1}),
          SSet.PreservesSmallColimits.{u} Ψ → AreEquivalentFunctors (j ≫ Ψ) C.ι →
          let P := {x | Ψ.app (op ⦋0⦌) x ∈ Prestack.connectiveSheaves LS}
          let Q := rightOrthogonal I P
          IsTStructure I P Q ∧ ∀ n : ℤ, IsEquivalenceBetween Ψ (coconnectiveUpTo I Q (-n))
            (coconnectiveUpTo (Prestack.QCoh LS : SSet.{u + 1}) Q' (-n))) ∧
        ∀ (Z : SSet.{u + 1}) (q : Z ⟶ (Prestack.smoothPoints LS : SSet.{u + 1}))
          (i : (Prestack.supportedModules LS N : SSet.{u + 1}) ⟶ Z),
          IsFibrewiseIndCompletion.{u} (Prestack.supportedModulesProj LS N) q i →
          let L := coCartesianSections q (fst (Prestack.smoothPoints LS : SSet.{u + 1}) Δ[0])
          ∃ Θ : (C : SSet.{u + 1}) ⟶ (L : SSet.{u + 1}),
            Θ ≫ L.ι ≫ fst _ _ =
                MonoidalClosed.curry (Prestack.supportedRestriction LS N ≫ i) ∧
              ∃ E : I ⟶ (L : SSet.{u + 1}),
                InfinityCat.IsEquivalence E ∧ AreEquivalentFunctors (j ≫ E) Θ := by
  obtain ⟨BG₀, η₀, -, hBG₀, -⟩ := exists_classifyingStack_point k H (isEquivalence_toAnimated k)
  refine ⟨⟨BG₀, η₀, hBG₀⟩, fun BG η hη => ?_⟩
  obtain ⟨hY, hΔ, hN⟩ := hLS BG η hη
  exact Prestack.supportedCoherent_clauses_of_isQuasiSmoothStack hY hΔ
    (Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_isArtinStack _
      (hY.isArtinStack hΔ)) (hsec BG hY) hN
    (zeroSectionLocus_subset_nilpotentSupport_of_smooth X hG.1 hη)

end LanglandsStatement

end
