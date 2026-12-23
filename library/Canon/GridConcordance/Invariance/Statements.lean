/-
Invariance of the knot filtration on doubly pointed Heegaard diagrams: statement.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.Homology.Filtration
import Canon.Knot.Complement
import Canon.KnotFloer.Tau
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Invariance of the knot filtration and of `τ`

The knot filtration on the hat complex of the three-sphere has a single filtered chain homotopy
type, whatever doubly pointed Heegaard diagram it is read from, and the least level that is
non-zero on homology is the invariant `τ`.

## Main statements

* `GridConcordance.exists_hatComplex_invariant_and_existsUnique_isTau`
-/

namespace GridConcordance

open HeegaardFloer
open scoped Manifold ContDiff
open Metric

/-- **Invariance of the knot filtration and of `τ`.**  For every oriented knot `K` of the
three-sphere there is a finitely generated filtered complex `C₀` such that, for every knot `K'`
isotopic to `K`, every doubly pointed Heegaard diagram of `K'`, every complex structure on its
surface and all data of nearly symmetric almost complex structures, the filtered complex `ĈF` of
a generic path exists and is filtered chain homotopy equivalent to `C₀`; and `K` has such a
diagram with such data.  The filtration of `C₀` increases, is `0` far below and everything far
above; its graded Euler characteristic is the normalised Alexander polynomial of `K`; its cycles
have one dimension more than its boundaries; so it has exactly one least level that is non-zero on
homology, and this integer is `τ(K)`, which exists, is unique and depends on the oriented isotopy
class alone.  The smooth structure of `Sym^d(S)` is that of `Sym^d(j)`,
`SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-tau-well-defined-knot-invariant

Convention: a Heegaard diagram comes with a complex structure, marked points in every region and nearly symmetric data with the closure of V away from the tori, the holomorphic count being for a generic path of these, as in `KnotFloer.IsTau`. -/
theorem exists_hatComplex_invariant_and_existsUnique_isTau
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
  sorry

end GridConcordance
