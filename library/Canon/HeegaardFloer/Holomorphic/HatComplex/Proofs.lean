/-
Proof that the hat Heegaard Floer homology is an invariant of the three-manifold.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.HeegaardFloer.Holomorphic.HatComplex.Statements
import Canon.Lemmas.FloerAnalysis.BP.Proofs.StatementOfMoves
import Canon.Lemmas.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FloerAnalysis.INV.Proofs.HatInvariance
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.Reduction
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# The hat Floer homology is an invariant, proved

Isotopies and handleslides keep the hat complex by the theorem on triangles, stabilisations and
changes of complex structure follow, admissible diagrams are joined by moves, and a nice diagram
of reference counts its empty polygons.
-/

open Set
open scoped Manifold ContDiff TensorProduct DirectSum

namespace HeegaardFloer

open FloerAnalysis

-- The statement's imports know no field structure on `ZMod 2` and find the norm of `ℂ` through
-- `NormedField`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing CommSemiring.toSemiring
  CommRing.toCommSemiring CommRing.toRing ZMod.commRing
attribute [local instance 2000] InnerProductSpace.toNormedSpace
attribute [local instance 2100] PiLp.normedSpace ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot
    Order.Frame.toHeytingAlgebra
attribute [local instance 2500] Real.semiring Real.normedCommRing

/-- The hat Heegaard Floer homology of a closed oriented three-manifold does not depend on the
diagram, and for a rational homology sphere with several basepoints it is tensored with the
homology of a torus.

Route: Sarkar and Wang quote the theorem from Ozsváth and Szabó, whose proof is followed.  The
differential squares to zero
(`FloerAnalysis.hatDifferential_finite_comp_self_eq_zero_and_filtered_proved`); the complex does
not depend on the complex structure (`FloerAnalysis.areEquivalentForGenericPaths_of_offCurves`);
handleslides (`FloerAnalysis.HS.areEquivalent_of_triangleFacts`) keep it by the theorem on
triangles (`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`) with the top
generators and small triangles of a slide (`FloerAnalysis.HS.hasQuadrupleModels_of_isotopy`); and
admissible diagrams are joined by moves (`FloerAnalysis.moves_connect_pointed_diagrams_proved`).
Departures: isotopies are treated by triangles too
(`FloerAnalysis.Isotopy.areEquivalent_of_triangles`), not by moving boundary conditions;
invariance under stabilisations is deduced from handleslides
(`FloerAnalysis.Stab.stabilisation_invariance_of_handleslide`); and the homology for several
basepoints is read off a nice diagram of reference, whose differential counts empty polygons
(`FloerAnalysis.BP.countsAsNice_proved`). -/
theorem exists_hatFloerHomology_linearEquiv_proved
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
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
                    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle)))) :=
  INV.exists_hatFloerHomology_linearEquiv_of_moves
    (INV.moveInputs_of_isotopy_of_handleslide
      (Isotopy.areEquivalent_of_triangles fun _ Δ _ hadm hz =>
        Δ.holdsForGenericPaths_triangleFacts hadm hz)
      (HS.areEquivalent_of_triangleFacts fun _ Δ _ hadm hz =>
        Δ.holdsForGenericPaths_triangleFacts hadm hz))
    (fun D A hD => BP.countsAsNice_proved D hD A) o

end HeegaardFloer
