/-
The invariance of the hat Heegaard Floer homology from the invariance of the moves and the counts
in nice diagrams.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.INV.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.INV.Proofs.MoveInputs
import Canon.Lemmas.FloerAnalysis.INV.Proofs.NiceReference
import Canon.Lemmas.FloerAnalysis.INV.Proofs.SphereHomology
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerReduction
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.FromHandleslide

/-!
# The hat homology is an invariant, given isotopies, handleslides and nice counts

Stabilisations follow from handleslides, a change of data from the independence of the complex
structure, and the diagrams are joined by moves, so what is left of the invariance theorem of
Ozsváth and Szabó is the invariance under isotopies and under handleslides and the count in nice
diagrams.

## Main results

* `FloerAnalysis.INV.exists_hatFloerHomology_linearEquiv_of_moves`: the invariance.
-/

open scoped Manifold ContDiff TensorProduct DirectSum

open HeegaardFloer

namespace FloerAnalysis.INV

/-- **The hat homology is an invariant of the three-manifold**, given the invariance under all
the moves and that nice diagrams count their empty polygons. -/
theorem exists_hatFloerHomology_linearEquiv_of_moves (I : BP.MoveInputs)
    (hcount : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram Set.univ D.lower D.upper (Set.range D.w) →
        A.HoldsForGenericPath (BP.CountsAsNice D))
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
      Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
        (ι : S → M), IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      (∀ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
        Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w →
        (0 < AlgebraicTopology.bettiNumber 1 M →
          Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → M) (a b : Fin (g + 1 - 1) → Circle → S) (w' : Fin 1 → S),
          IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι → (∀ i, ι (w' i) = w i) →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2] V)) ∧
      (AlgebraicTopology.HasHomologyOfSphere ℚ 3 M →
        ∀ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
        Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w →
        (1 < k → Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → M) (a b : Fin (g + k - 1) → Circle → S) (w' : Fin k → S),
          IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι → (∀ i, ι (w' i) = w i) →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2]
                V ⊗[ZMod 2] ⨁ n : ℕ,
                  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
                    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle)))) := by
  have hbase := fun D (h : IsSpherePair D) => And.intro h.isAdmissible
    (And.intro h.isNiceDiagram fun B =>
      holdsForGenericPath_homology_spherePair h B (hcount D B h.isNiceDiagram))
  obtain ⟨G, hk, -, hn⟩ := exists_isNiceDiagram o
  exact ⟨exists_admissible_complexDiagram o,
    exists_invariant I (towerCount I hcount) (towerReductionGenusZero I hbase) o
      (towerReduction I o) (moves_connect_pointed_diagrams_proved o).2.2 ⟨G, hk, hn⟩⟩

end FloerAnalysis.INV
