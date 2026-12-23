/-
Grid homology computes knot Floer homology, from the comparison on every diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandCounts
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkDiagramExists
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure

/-!
# Grid homology and knot Floer homology, from the comparison on every diagram

Every link has an admissible diagram with one pair of basepoints on each component.  The effect
of extra pairs on the hat complex of a knot follows from the theorem on triangles.  So the theorem
of Manolescu, Ozsváth and Sarkar follows from that theorem and the comparison of the minus complex
of every such diagram with the grid complex.

## Main results

* `FloerAnalysis.Link.gridHomology_computes_of_core`: the theorem.
-/

open Set Metric HeegaardFloer
open _root_.Grid (Diagram)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

attribute [local instance 2000] NormedField.toNormedCommRing

/-- **Grid homology computes knot Floer homology**, given the theorem on triangles and the
comparison of the minus complex on every diagram with one pair on each component. -/
theorem gridHomology_computes_of_core {n l : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l)
    (G : Diagram n) (start : Fin l → Fin n) (hG : G.PresentsAt start L)
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ u, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ u, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hcore : ∀ P : LinkPointed l, P.IsDiagramOfLink (Manifold.sphereOrientation 3) L id →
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
              (minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) P.w J)) :
    (∃ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L ∧
        (∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i)) ∧
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
          (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι) ∧
      ∀ (g : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L →
        (∀ i, w i ∈ range (L i) ∧ z i ∈ range (L i)) →
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) →
        (∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
          (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε) →
        ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a b : Fin (g + l - 1) → Circle → S) (w' z' : Fin l → S),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) →
          (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀) ∧
            MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
            Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
          ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B W η J₀),
            MeetsEveryRegion (range ∘ a) (range ∘ b) B →
            Disjoint (closure W) (torus (range ∘ a) ∪ torus (range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
                (A : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → Fin l → ℚ),
                ∃ hMA : IsGrading (range ∘ a) (range ∘ b) w' z' J id M A,
                (l = 1 → 2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
                  Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
                    GradedModule.GradedTensor (ZMod 2)
                      (fun p : ℤ × (Fin l → ℚ) =>
                        hatLinkHomology (range ∘ a) (range ∘ b) w' z' J hMA p.1 p.2)
                      (fun p : ℤ × (Fin l → ℚ) => vSpacePower (fun _ : Fin l => n - 1) p.1 p.2)
                      (d, fun i => s (G.comp (start i))))) ∧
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
                  (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
                  (minusDifferential (range ∘ a) (range ∘ b) w' J) := by
  refine ⟨exists_admissible_linkDiagram L hl,
    fun g H₁ H₂ α β w z hL hwzL hadm _ S _ _ _ _ ι a b w' z' hc hab hwz => ?_⟩
  have h3 : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have hfred : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4),
      i ≠ j → j ≠ l → i ≠ l → _ :=
    fun M Δ i j l hij hjl hil => Δ.hasTriangleFredholm_and_index_complexStructurePath h23
      ENNReal.ofNat_ne_top hij hjl hil 1
  exact exists_triple_and_holdsForGenericPath_both hcore
    (fun K D z hK _ data D' hk' z' hK' hD' data' =>
      BP.exists_equivalent_tensor_vPower_of_moves
        (Isotopy.areEquivalent_of_triangles_and_models htri
          (Isotopy.hasBandModels_of_fredholm h23 ENNReal.ofNat_ne_top hfred))
        (HS.areEquivalent_of_triangles h23 ENNReal.ofNat_ne_top hfred htri)
        K D z hK data D' hk' z' hK' hD' data')
    hl hG hL hwzL hadm hc hab hwz

end FloerAnalysis.Link

end
