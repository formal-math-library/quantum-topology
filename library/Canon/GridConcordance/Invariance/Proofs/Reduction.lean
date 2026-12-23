/-
Invariance of the knot filtration, from the theorem on extra pairs of basepoints.
-/
import Canon.FloerAnalysis.ComplexStructureIndependence.Proofs
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TensorV
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.FiniteModuli
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.GenusZeroKnotComplex
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotFiltrationInvariance
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.TransverseModuli

/-!
# Invariance of the knot filtration, reduced to adding pairs of basepoints

All inputs of the invariance theorem but the comparison of a diagram with several pairs of
basepoints with a doubly pointed one are proved.

## Main result

* `GridConcordance.exists_hatComplex_invariant_of_extraBasepoints`.
-/

open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff
open Metric

namespace GridConcordance

/-- **Invariance of the knot filtration and of `τ`**, given the effect of extra pairs of
basepoints.

Route: Ozsváth and Szabó prove Theorem 3.1 of Knot invariants by moves between diagrams; here it
goes through grid diagrams, as in Manolescu, Ozsváth and Sarkar, Corollary 3.4.  A doubly pointed
diagram is compared with the torus diagram of a grid presentation
(`Grid.exists_gridComparison`, from the counts in nice diagrams and the extra basepoints), so its
hat complex has the type of the grid complex (`Grid.holdsForGenericPath_exists_isHatKnotComplex`);
the Euler characteristic and the homology are those proved for grid diagrams
(`IsHatKnotComplex.isNormalizedAlexanderPolynomial`, `IsHatKnotComplex.finrank_ker_d`); `τ` is
the grid invariant (`Grid.exists_isHatTau_and_isTau_iff_of`).  Genericity is
`Grid.holdsForGenericPath_hasFiniteModuli` and `Grid.holdsForGenericPath_hasTransverseModuli`; a
diagram without circles is `Grid.holdsForGenericPath_isHolomorphicHatComplex_genus_zero`. -/
theorem exists_hatComplex_invariant_of_extraBasepoints
    (hBP : ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → D.IsAdmissible →
      ∀ (data : AnalyticData D) (D' : PointedDiagram), D'.k = 1 →
      ∀ z' : Fin D'.k → D'.Surface,
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
      ∀ data' : AnalyticData D',
      ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
          (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
            ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
          ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
            IsHatComplex D' J' (Set.finite_range z').toFinset C' →
            Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
            ∃ μ a : ℤ,
              C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) μ a) ∧
              (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + μ) (s + a) ≃ₗ[ZMod 2]
                GradedModule.GradedTensor (ZMod 2)
                  (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                  (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                    fun _ => (p.2 : ℚ)) (e, s))) ∧
              ∀ e : ℤ, Nonempty (degreeHomology C (e + μ) ≃ₗ[ZMod 2]
                degreeHomology (vPower (D.k - 1)) e))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C₀ : FilteredComplex,
      (∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
        (_ : Nonempty S) (d : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin d → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (w z : S) (B : Set S)
        (V : Set (SymmetricProductSpace S d))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K ∧
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂ α β ![ι w] ι ∧
          MeetsEveryRegion (fun k => ι ⁻¹' Set.range (α k)) (fun k => ι ⁻¹' Set.range (β k)) B ∧
          Disjoint (closure V) (torus (fun k => ι ⁻¹' Set.range (α k)) ∪
            torus fun k => ι ⁻¹' Set.range (β k)) ∧
          (letI := SymmetricProductSpace.holomorphicStructure S d
            ∃ J₀ : ∀ p : SymmetricProductSpace S d,
                TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
              IsNearlySymmetric (fun k => ι ⁻¹' Set.range (α k))
                (fun k => ι ⁻¹' Set.range (β k)) B V η J₀)) ∧
      (∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (d : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin d → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (a b : Fin d → Set S) (w z : S)
        (B : Set S)
        (V : Set (SymmetricProductSpace S d))
        (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
        K.IsotopicB K' → Manifold3.IsKnotDiagram d 1 H₁ H₂ α β ![ι w] ![ι z] K' →
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂ α β ![ι w] ι →
          (∀ k, a k = ι ⁻¹' Set.range (α k)) → (∀ k, b k = ι ⁻¹' Set.range (β k)) →
          MeetsEveryRegion a b B → Disjoint (closure V) (torus a ∪ torus b) →
            letI := SymmetricProductSpace.holomorphicStructure S d
            ∀ hT : ∃ J₀ : ∀ p : SymmetricProductSpace S d,
                TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
              IsNearlySymmetric a b B V η J₀,
              HoldsForGenericPath hT fun (J : ℝ → ∀ p : SymmetricProductSpace S d,
                  TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p) =>
                ∃ C, IsHolomorphicHatComplex a b w z J K' C ∧ C.Equivalent C₀) ∧
      Monotone C₀.filtration ∧
      (∃ m₀ m₁ : ℤ, (∀ k ≤ m₀, C₀.filtration k = ⊥) ∧ ∀ k, m₁ ≤ k → C₀.filtration k = ⊤) ∧
      Alexander.IsNormalizedAlexanderPolynomial K.complement C₀.eulerCharacteristic ∧
      Module.finrank (ZMod 2) (LinearMap.ker C₀.d) =
        Module.finrank (ZMod 2) (LinearMap.range C₀.d) + 1 ∧
      (∃! m : ℤ,
        IsLeast {k | FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} m) ∧
      (∃! m : ℤ, KnotFloer.IsTau K m) ∧
      (∀ m : ℤ, KnotFloer.IsTau K m ↔
        IsLeast {k | FilteredComplex.inducedFiltration C₀.d C₀.filtration k ≠ ⊥} m) ∧
      ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        K.IsotopicB K' → KnotFloer.IsTau K m → KnotFloer.IsTau K' m :=
  Grid.exists_hatComplex_invariant_of counts_in_nice_diagrams_polygonDomain
    (fun K D z hK hD data D' hk' z' hK' hD' data' =>
      hBP K D z hK hD data D' hk' z' hK' hD' data')
    areEquivalentForGenericPaths_of_offCurves
    (fun _ _ _ hk hK A => Grid.holdsForGenericPath_hasFiniteModuli hk hK A)
    (fun _ _ _ _ _ A => Grid.holdsForGenericPath_hasTransverseModuli A)
    (Grid.holdsForGenericPath_isHolomorphicHatComplex_genus_zero hBP)
    K

end GridConcordance
