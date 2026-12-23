/-
Proof that grid homology computes knot Floer homology.
-/
import Canon.Grid.KnotFloer.Statements
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.CoreOfInputs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreePairCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GridTheoremOfCore
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Joined
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# Grid homology computes knot Floer homology, proved

The theorem of Manolescu, Ozsváth and Sarkar follows from the theorem on triangles, the chains of
moves and free stabilisations from a diagram of a link to a grid presentation, and the counts of
the small pairs of free stabilisations.

## Main results

* `HeegaardFloer.gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved`.
-/

open FloerAnalysis
open scoped Manifold ContDiff ENNReal

namespace HeegaardFloer

-- The statement's imports find the norms and rings of `ℝ`, `ℂ`, `ZMod 2` and the polynomials,
-- and the order on sets, by other instance paths; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing CommSemiring.toSemiring
  CommRing.toCommSemiring CommRing.toRing ChainCompletePartialOrder.toPartialOrder
  HeytingAlgebra.toOrderBot InnerProductSpace.toNormedSpace
attribute [local instance 2500] Real.normedCommRing Rat.semiring AddMonoidAlgebra.semiring
  AddMonoidAlgebra.commSemiring PiLp.normedSpace

/-- Grid homology computes knot Floer homology
(`gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic`).

Route: A link has an admissible diagram with one pair of basepoints on every component
(`Link.exists_admissible_linkDiagram`).

On the torus diagram of a presentation the only disks counted are rectangles, so its complex is
the grid complex (Manolescu, Ozsváth and Sarkar, Section 3;
`Link.exists_data_filteredQuasiIsomorphicAlong_gridPointed`).  The diagram is admissible
(Lemma 3.5; `Grid.isAdmissible_torusDiagram`), its gradings are those of the grid (Lemmas 3.1 and
3.2; `Link.isRelativeGrading_gridPointed`), and Lipshitz's index formula is
`existsUnique_isMaslovIndex_and_index_formula_proved`.

The invariance of the filtered complex under moves (cited from Ozsváth and Szabó, *Holomorphic
disks, link invariants and the multi-variable Alexander polynomial*) follows from
the theorem on triangles (`MultiAnalyticData.holdsForGenericPaths_triangleFacts`,
`Link.comparisonInputs_of_triangles`, `Link.LinkPointed.hasModelInvariance`).

Adding a pair of basepoints (Proposition 6.5 of that paper, used in Propositions 2.3 and 2.5 of
Manolescu, Ozsváth and Sarkar) gives a quasi-isomorphic complex
(`Link.FreeSetup.hasPairCounts`, `Link.filteredQuasiIsomorphicAlong_of_isFreeStep`).

Diagrams of the link are joined by such steps to a presentation
(`Link.exists_leadsToPresentation`).

Departures: the diagrams are not joined by Morse theory; the given diagram is led across bends
to grid position by explicit moves, and the presentation reached is compared with `G` through the
grid moves.  The neck of a free stabilisation is an explicit model whose disks are classified,
in place of a general gluing theorem.  The tilde part for knots is proved from the effect of
extra basepoints on the hat complex (`BP.exists_equivalent_tensor_vPower_of_moves`), not by
specialising the minus part. -/
theorem gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved {n l : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l)
    (G : Grid.Diagram n) (start : Fin l → Fin n) (hG : G.PresentsAt start L) :
    (∃ (g : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L ∧
        (∀ i, w i ∈ Set.range (L i) ∧ z i ∈ Set.range (L i)) ∧
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
          (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι) ∧
      ∀ (g : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L →
        (∀ i, w i ∈ Set.range (L i) ∧ z i ∈ Set.range (L i)) →
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) →
        (∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
          (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε) →
        ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a b : Fin (g + l - 1) → Circle → S) (w' z' : Fin l → S),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) →
          (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              ∃ (M : ↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → ℤ)
                (A : ↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → Fin l → ℚ),
                ∃ hMA : IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J id M A,
                (l = 1 → 2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
                  Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
                    GradedModule.GradedTensor (ZMod 2)
                      (fun p : ℤ × (Fin l → ℚ) =>
                        hatLinkHomology (Set.range ∘ a) (Set.range ∘ b) w' z' J hMA p.1 p.2)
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
                  (minusDifferential (Set.range ∘ a) (Set.range ∘ b) w' J) := by
  exact Link.gridHomology_computes_of_core L hl G start hG
    (fun M Δ u hM hu hv => Δ.holdsForGenericPaths_triangleFacts hM hu hv)
    (Link.holdsForGenericPath_core_of_inputs hl
      (fun M Δ u hM hu hv => Δ.holdsForGenericPaths_triangleFacts hM hu hv)
      (fun _ _ _ hP _ _ _ _ S => S.hasPairCounts hP.isValid)
      (fun P hP => Link.exists_leadsToPresentation P hP) hG)

end HeegaardFloer
