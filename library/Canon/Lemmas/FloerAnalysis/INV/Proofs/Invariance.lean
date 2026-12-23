/-
The invariance of the hat homology from moves and towers.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.FloerAnalysis.INV.Proofs.PartTwo

/-!
# Invariance of the hat homology, from its inputs

From the invariance of the hat complex along moves, moves connecting the diagrams with one
basepoint, the towers of free stabilisations and a nice diagram, a closed connected oriented
three-manifold has one vector space which is the hat homology of all its diagrams with one
basepoint and, tensored with the homology of a torus, of its diagrams with several basepoints
when it is a rational homology sphere.

## Main results

* `FloerAnalysis.INV.exists_invariant`
-/

open Set HeegaardFloer
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace FloerAnalysis.INV

universe u v₁ v₂

/-- **One hat homology for the manifold.** -/
theorem exists_invariant (I : BP.MoveInputs) (hT : TowerCount) (hR₀ : TowerReductionGenusZero)
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hR : TowerReduction o)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hnice : ∃ G : PointedDiagram, G.k = 1 ∧ G.IsAdmissible ∧ G.IsDiagramOf o ∧
      Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w)) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      (∀ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
        Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w →
        (0 < AlgebraicTopology.bettiNumber 1 M →
          Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type v₁) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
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
            ∀ hS : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hS fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2] V)) ∧
      (AlgebraicTopology.HasHomologyOfSphere ℚ 3 M →
        ∀ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
        Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w →
        (1 < k → Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type v₂) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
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
            ∀ hS : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hS fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2]
                V ⊗[ZMod 2] ⨁ n : ℕ,
                  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
                    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle)))) := by
  obtain ⟨V, hi, hm, hV⟩ := exists_isHomologyOfDiagrams I hjoin
  exact ⟨V, hi, hm,
    fun g H₁ H₂ α β w _ hadm S _ _ _ _ ι a b w' h hw hab =>
      holdsForGenericPath_onePointed I hV h hadm hw hab,
    fun hM g k H₁ H₂ α β w _ hadm S _ _ _ _ ι a b w' h hw hab =>
      holdsForGenericPath_severalPointed I hT hR hR₀ hjoin hnice hV hM h hadm hw hab⟩

end FloerAnalysis.INV
