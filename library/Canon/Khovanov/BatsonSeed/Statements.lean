/-
The link-splitting spectral sequence of Batson and Seed: statements.
-/
import Canon.Diagram.MixedCrossing
import Canon.Diagram.NumberedDiagram
import Canon.Homology.PageInftyModule
import Canon.Homology.SpectralSequence
import Canon.Khovanov.BatsonSeed
import Canon.Knot.SplittingNumber
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Basic

/-!
# The link-splitting spectral sequence of Batson and Seed

The three theorems of Batson and Seed on the deformed Khovanov complex of a link, for a field of
coefficients and pairwise different weights: its homology is the Khovanov homology of the split
union of the components, it gives a spectral sequence starting at Khovanov homology, and the page
at which this degenerates bounds the splitting number from below.
-/

open scoped Manifold DirectSum
open Metric

namespace KhovanovB

open Diagram FilteredComplex

/-- **The deformed Khovanov complex computes the Khovanov homology of the split link.**  Let `D`
be a diagram of a link `K` of the 3-sphere with `n` components and `F` a field with at least `n`
elements.  Khovanov's differential has bidegree `(1, 0)` and its homology does not depend on the
diagram up to isomorphism.  Pairwise different weights of the components exist, and so do sign
assignments; for all such, the perturbation `d'` is the sum over the crossings between different
components of the reverse edge maps with non-zero coefficients, has bidegree `(-1, -2)`, makes
`d + d'` a differential of degree one in `h - q` that respects the filtration by `q` with `d` as
its associated graded differential, and the homology of `d + d'` is the Khovanov homology of the
split union of the components, so that its dimension is the product of their total dimensions,
computed from diagrams of the components, which exist.

Catalogue: qt-thm-w-batsonseed-deformed-khovanov-complex-computes-kh
First proved or stated (we believe): Batson, Seed (2015), A link-splitting spectral sequence in Khovanov homology. -/
theorem batsonSeed_homology_iso_splitUnion {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D : PD)
    (o : D.Orientation) (hD : D.IsDiagramOfSphere o K) (F : Type) [Field F]
    (hF : (n : Cardinal) ≤ Cardinal.mk F) :
    let C : ℤ → ℤ → Submodule F (EnhancedState D → F) := fun i j => bracketPiece F D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (∀ i j, C i j ≤ (C (i + 1) j).comap (differential F D)) ∧
      (∀ (D₂ : PD) (o₂ : D₂.Orientation), D₂.IsDiagramOfSphere o₂ K →
        ∀ i j, Nonempty (homology F D o i j ≃ₗ[F] homology F D₂ o₂ i j)) ∧
      (∃ w : D.Component → F, Function.Injective w) ∧
      (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
      ∀ (w : D.Component → F) (s : Fin D.numCrossings → ℤˣ),
        Function.Injective w → D.IsSignAssignment s →
        batsonSeedPerturbation F D s w =
            (∑ c ∈ Finset.univ.filter fun c : Fin D.numCrossings => D.IsMixedCrossing c,
              batsonSeedWeight s w c • reverseEdgeMap F D c) ∧
          (∀ c : Fin D.numCrossings, D.IsMixedCrossing c → batsonSeedWeight s w c ≠ 0) ∧
          (∀ i j, C i j ≤ (C (i - 1) (j - 2)).comap (batsonSeedPerturbation F D s w)) ∧
          batsonSeedDifferential F D s w ∘ₗ batsonSeedDifferential F D s w = 0 ∧
          (∀ k : ℤ,
            (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k), C i j) ≤
              (⨆ (i : ℤ) (j : ℤ) (_ : i - j = k + 1), C i j).comap
                (batsonSeedDifferential F D s w)) ∧
          (∀ p : ℤ, ∀ x ∈ ⨆ (j : ℤ) (_ : j ≤ p), quantumGrading F D o j,
            batsonSeedDifferential F D s w x ∈ (⨆ (j : ℤ) (_ : j ≤ p), quantumGrading F D o j) ∧
              batsonSeedDifferential F D s w x - differential F D x ∈
                ⨆ (j : ℤ) (_ : j ≤ p - 1), quantumGrading F D o j) ∧
          (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
              (o' : D'.Orientation),
            K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
          (∃ (Dc : Fin n → PD) (oc : ∀ i, (Dc i).Orientation),
            ∀ i, (Dc i).IsDiagramOfSphere (oc i) (K.component i)) ∧
          (∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
              (o' : D'.Orientation),
            K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
            Nonempty ((LinearMap.ker (batsonSeedDifferential F D s w) ⧸
                (LinearMap.range (batsonSeedDifferential F D s w)).submoduleOf
                  (LinearMap.ker (batsonSeedDifferential F D s w))) ≃ₗ[F]
              ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) ∧
          ∀ (Dc : Fin n → PD) (oc : ∀ i, (Dc i).Orientation),
            (∀ i, (Dc i).IsDiagramOfSphere (oc i) (K.component i)) →
            Module.finrank F (LinearMap.ker (batsonSeedDifferential F D s w) ⧸
                (LinearMap.range (batsonSeedDifferential F D s w)).submoduleOf
                  (LinearMap.ker (batsonSeedDifferential F D s w))) =
              ∏ i, Module.finrank F (⨁ p : ℤ × ℤ, homology F (Dc i) (oc i) p.1 p.2) := sorry

/-- **The link-splitting spectral sequence.**  Let `K` be a link of the 3-sphere and `w` pairwise
different weights of its components in a field `F`.  Every diagram of `K` gives, with any sign
assignment, a finite-dimensional filtered complex: the Khovanov chains with the differential
deformed by the weights.  Its first page is the Khovanov homology of `K`, it degenerates after
finitely many pages, and its limit page, like its homology, is the Khovanov homology of the split
union of the components.

Catalogue: qt-thm-w-batsonseed-link-splitting-spectral-sequence
First proved or stated (we believe): Batson, Seed (2015), A link-splitting spectral sequence in Khovanov homology. -/
theorem batsonSeed_spectralSequence {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (F : Type) [Field F]
    (w : Fin n → F) (hw : Function.Injective w) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
          (o' : D'.Orientation),
        K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          FiniteDimensional F (EnhancedState D → F) ∧
          (let d := batsonSeedDifferential F D s (fun a => w (e a))
           let G := fun p => batsonSeedFiltration F D o (-p)
           ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∃ p₀ p₁ : ℤ, (∀ p ≤ p₀, G p = ⊤) ∧ ∀ p ≥ p₁, G p = ⊥) ∧
            (∀ p : ℤ, Nonempty (page d d G G G 1 p ≃ₗ[F]
              ⨁ i : ℤ, homology F D o i ((n : ℤ) - 2 * p))) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[F]
              ⨁ p : ℤ × ℤ, homology F D o p.1 p.2) ∧
            (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
              pageDifferential d d d G G G G hd hd r p = 0) ∧
            ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                (o' : D'.Orientation),
              K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
              Nonempty ((⨁ p : ℤ, pageInfty d d G G G p) ≃ₗ[F]
                  ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2) ∧
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[F] ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) := sorry

/-- **The splitting-number bound.**  Let `D` be a diagram of a link `K` of the 3-sphere, `w`
pairwise different weights of the components in a field `F` and `{E_r, d_r}`, `r ≥ 1`, the
spectral sequence of the deformed complex of `D`.  The perturbation strictly raises the
filtration, `E_1` is the Khovanov homology of `K`, the sequence converges to the Khovanov
homology of the split union of the components, its pages, with their differentials, do not depend
on the diagram or the sign assignment, and it degenerates no later than the page `sp(K) + 1`:
if some `d_r` is non-zero then `r ≤ sp(K)`, and `E_r = E_∞` for `r > sp(K)`.

Catalogue: qt-thm-w-batsonseed-splitting-number-bound-from-the-link
First proved or stated (we believe): Batson, Seed (2015), A link-splitting spectral sequence in Khovanov homology. -/
theorem batsonSeed_splittingNumber_bound {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (F : Type) [Field F]
    (w : Fin n → F) (hw : Function.Injective w) (D : PD) (o : D.Orientation)
    (e : D.Component ≃ Fin n) (hD : D.IsNumberedDiagramOfSphere o K e) :
    K.splittingNumber ≠ ⊤ ∧
      (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
          (o' : D'.Orientation),
        K'.IsSplitUnionOfKnots (fun i => K.component i) ∧ D'.IsDiagramOfSphere o' K') ∧
      (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
      ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
        let d := batsonSeedDifferential F D s (fun a => w (e a))
        let G := fun p => batsonSeedFiltration F D o (-p)
        ∃ hd : d ∘ₗ d = 0,
          (∀ p, G p ≤ (G p).comap (differential F D)) ∧
          (∀ p, G p ≤ (G (p + 1)).comap (batsonSeedPerturbation F D s (fun a => w (e a)))) ∧
          Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[F]
            ⨁ p : ℤ × ℤ, homology F D o p.1 p.2) ∧
          (Converges d d G G G ∧
            ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                (o' : D'.Orientation),
              K'.IsSplitUnionOfKnots (fun i => K.component i) → D'.IsDiagramOfSphere o' K' →
              Nonempty ((⨁ p : ℤ, pageInfty d d G G G p) ≃ₗ[F]
                  ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2) ∧
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[F] ⨁ p : ℤ × ℤ, homology F D' o' p.1 p.2)) ∧
          (∀ (D₂ : PD) (o₂ : D₂.Orientation) (e₂ : D₂.Component ≃ Fin n),
            D₂.IsNumberedDiagramOfSphere o₂ K e₂ →
            ∀ s₂ : Fin D₂.numCrossings → ℤˣ, D₂.IsSignAssignment s₂ →
              let d₂ := batsonSeedDifferential F D₂ s₂ (fun a => w (e₂ a))
              let G₂ := fun p => batsonSeedFiltration F D₂ o₂ (-p)
              ∀ (hd₂ : d₂ ∘ₗ d₂ = 0) (r : ℕ), 1 ≤ r →
                ∃ φ : ∀ p : ℤ, page d d G G G r p ≃ₗ[F] page d₂ d₂ G₂ G₂ G₂ r p,
                  ∀ (p : ℤ) (x : page d d G G G r p),
                    φ (p + r) (pageDifferential d d d G G G G hd hd r p x) =
                      pageDifferential d₂ d₂ d₂ G₂ G₂ G₂ G₂ hd₂ hd₂ r p (φ p x)) ∧
          (∀ r : ℕ, 1 ≤ r → (∃ p : ℤ, pageDifferential d d d G G G G hd hd r p ≠ 0) →
            (r : ℕ∞) ≤ K.splittingNumber) ∧
          ∀ r : ℕ, K.splittingNumber < r →
            ∀ p : ℤ, Nonempty (page d d G G G r p ≃ₗ[F] pageInfty d d G G G p) := sorry

end KhovanovB
