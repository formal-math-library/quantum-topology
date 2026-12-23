/-
The comparison on every diagram with one pair on every component, from its inputs.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.INV.Proofs.MoveInputs
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ComparisonInputsOfTriangles
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Core
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepComparison
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RegionPush
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.SphereTower
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.ModelInvariance
import Canon.Lemmas.FloerAnalysis.LINK.Moves.StepsSymm
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# The comparison from the triangles, the counts and the chains

The comparable diagrams over towers on the three-sphere form a class with vanishing squares which
moves with admissible ends, free stabilisations and renumberings keep, and long necks give it
the models of stabilisations.  So given the theorem on triangles, the counts of small pairs and
chains of moves from diagrams of the link to presentations, the minus complex of every diagram
with one pair on every component compares with the grid complex.

## Main results

* `FloerAnalysis.Link.holdsForGenericPath_core_of_inputs`: the comparison.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

open LinkPointed (IsComparable IsGood IsOverSphereTower)

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- The hat complexes are invariant under moves, given the theorem on triangles. -/
private theorem moveInputs
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K) :
    BP.MoveInputs := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l → _ :=
    fun M Δ i j l hij hjl hil => Δ.hasTriangleFredholm_and_index_complexStructurePath hp
      ENNReal.ofNat_ne_top hij hjl hil 1
  exact INV.moveInputs_of_isotopy_of_handleslide
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm hp ENNReal.ofNat_ne_top hfred))
    (HS.areEquivalent_of_triangles hp ENNReal.ofNat_ne_top hfred htri)

/-- Squares vanish on comparable diagrams over sphere towers. -/
private theorem square (I : BP.MoveInputs) {k r : ℕ} (comp : Fin k → Fin r) (P : LinkPointed k)
    (hP : P.IsComparable comp) (hW : P.IsOverSphereTower) (A : AnalyticData P.D) (J : P.Path)
    (hJ : IsGood P A J) : P.differential J ∘ₗ P.differential J = 0 :=
  hW.differential_comp_self I
    (fun D A hnice => (counts_in_nice_diagrams_polygonDomain D A hnice).imp
      fun S ⟨hS, hd, h⟩ => ⟨hS, hd, fun K hK x y φ hw hμ =>
        ⟨fun f hf hp => ((h K hK x y φ hw hμ).1 f hf hp).2, (h K hK x y φ hw hμ).2⟩⟩)
    hP hJ

/-- **The comparison from its inputs.** -/
theorem holdsForGenericPath_core_of_inputs (hl : 1 ≤ l)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hcounts : ∀ (k : ℕ) (comp : Fin k → Fin l) (P : LinkPointed k), P.IsComparable comp →
      P.IsOverSphereTower → ∀ (i : Fin k) (B : AnalyticData P.D) (J : P.Path)
        (S : FreeSetup P B J i), S.HasPairCounts comp)
    (hjoined : ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      LeadsToPresentation L P)
    {n : ℕ} {G : Diagram n} {start : Fin l → Fin n} (hG : G.PresentsAt start L) :
    ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
      P.D.IsAdmissible → ∀ A : NearlySymmetricData P.D,
        Disjoint (closure A.nearDiagonal) (torus (range ∘ P.D.lower) ∪ torus (range ∘ P.D.upper)) →
        A.HoldsForGenericPath fun J =>
        ∃ (M : P.D.Generator → ℤ) (A' : P.D.Generator → Fin l → ℚ),
          IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) P.w P.z J id M A' ∧
          letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
            MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
          Grid.FilteredQuasiIsomorphic
            (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
            (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
            (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
              (MvPolynomial (Fin l) (ZMod 2)))
            (maslovPiece M)
            (fun s => alexanderLevel id A' fun i => s (G.comp (start i)))
            (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J) := by
  have I : ComparisonInputs l fun _ P => P.IsOverSphereTower :=
    comparisonInputs_of_triangles htri (fun _ _ _ _ _ hW hm hQ => hW.of_isMove hm hQ)
      (fun _ _ hW => hW.dual)
      (fun _ comp => LinkPointed.hasModelInvariance (fun _ h => h.1.isValid)
        (fun _ _ h hs => ⟨h.1.of_isStabilisation hs,
          h.2.of_isMove (.inr (.inr (.inr (.inl hs)))) (h.1.of_isStabilisation hs).isAdmissible⟩)
        fun P h => square (moveInputs htri) comp P h.1 h.2)
      fun _ comp P hP hW => square (moveInputs htri) comp P hP hW
  refine holdsForGenericPath_core_of_steps (L := L)
    (fun k P comp => P.IsComparable comp ∧ P.IsOverSphereTower) hl
    (fun _ _ _ h => h.1) (fun k P comp h => I.square k comp P h.1 h.2)
    (fun _ _ _ _ h hm hQ => I.areEquivalentForGoodPaths_of_isMove h hQ hm)
    (fun k P i Q comp h hQ => ⟨⟨h.1.of_isFreeStep hQ, h.2.of_isFreeStep hQ⟩,
      fun A A' J J' hJ hJ' M L' hML M' L'' hML' =>
        I.filteredQuasiIsomorphicAlong_of_isFreeStep h hQ (h.2.of_isFreeStep hQ)
          (hcounts k comp P h.1 h.2 i) A A' J J' hJ hJ' M L' hML M' L'' hML'⟩)
    (fun _ _ _ σ h => ⟨h.1.renumber σ, h.2.renumber σ⟩) (fun P hP hadm w' hw' => ?_) hG
  obtain ⟨z', hz', hinj, hpush⟩ := P.exists_withZ_areDiffeomorphic hP.z_mem_offCurves w' hw'
  have hc := (hP.isComparable hadm).moved_withZ w' hw' hz' (hinj hP.injective_z)
  refine ⟨z', hz', ⟨hc, (IsOverSphereTower.of_isDiagramOfLink hP hadm).of_isMove
    (.inl hpush.symm) hc.isAdmissible⟩, ?_⟩
  obtain ⟨n', hn', G', start', e', Q, comp', σ, hG', he', hlead, hrest⟩ := hjoined P hP
  exact ⟨n', hn', G', start', e', Q, comp', σ, hG', he',
    Relation.ReflTransGen.head (IsLinkStep.move (.inl hpush)) hlead, hrest⟩

end FloerAnalysis.Link

end
