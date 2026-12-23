/-
Proof of the invariance of the knot filtration and of τ.
-/
import Canon.FloerAnalysis.ExtraBasepoints.Proofs
import Canon.GridConcordance.Invariance.Proofs.Reduction
import Canon.GridConcordance.Invariance.Statements

/-!
# Invariance of the knot filtration and of `τ`, proved

The filtered hat complex of a knot is an invariant of its isotopy class up to filtered homotopy
equivalence, and so is `τ`.
-/

open HeegaardFloer
open scoped Manifold ContDiff
open Metric

namespace GridConcordance

-- The statement's imports find the norm of `ℂ` through `NormedField`, the order on sets through
-- complete lattices and no field structure on `ZMod 2`; elaborate to the same term.
attribute [local instance 2000] NormedField.toNormedCommRing CommSemiring.toSemiring
  CommRing.toCommSemiring CommRing.toRing ZMod.commRing ChainCompletePartialOrder.toPartialOrder
  ChainCompletePartialOrder.instOfCompleteLattice HeytingAlgebra.toOrderBot
  Order.Frame.toHeytingAlgebra
attribute [local instance 2500] Real.semiring Real.normedCommRing Submodule.instPartialOrder

/-- The filtered hat complex of a knot and its `τ` are invariants of the knot.

Route: Ozsváth and Szabó prove Theorem 3.1 of Knot invariants by moves between diagrams; here the
comparison goes through grid diagrams, as in Manolescu, Ozsváth and Sarkar, Corollary 3.4
(`exists_hatComplex_invariant_of_extraBasepoints`): a doubly pointed diagram is compared with the
diagram of a grid presentation by the theorem on extra pairs of basepoints
(`FloerAnalysis.hatComplex_equivalent_tensor_vPower_proved`). -/
theorem exists_hatComplex_invariant_and_existsUnique_isTau_proved
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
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
  exists_hatComplex_invariant_of_extraBasepoints
    (fun K D z hK hD data D' hk' z' hK' hD' data' =>
      FloerAnalysis.hatComplex_equivalent_tensor_vPower_proved K D z hK hD data D' hk' z' hK' hD'
        data') K

end GridConcordance
