/-
The link-splitting spectral sequence of Batson and Seed over a commutative ring, with weights that
may agree: statements.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Homology.PageInftyModule
import Canon.Homology.SpectralSequence
import Canon.Khovanov.BatsonSeed
import Canon.Knot.SplittingNumber
import Canon.StandardForms.SplitAlong
import Mathlib.Algebra.DirectSum.Module

/-!
# The link-splitting spectral sequence over a commutative ring

The two main theorems of Batson and Seed at the generality of their paper: the coefficients form
any commutative ring, and each component of the link has a weight in it.

* `FurtherTheorems.BatsonSeed.linkSplitting_spectralSequence`: the spectral sequence, its first page,
  its independence of the diagram and, if different weights have invertible differences, its
  limit.
* `FurtherTheorems.BatsonSeed.linkSplitting_splittingNumber_bound`: the last page that differs from
  the limit page bounds the splitting number from below.
-/

open scoped Manifold DirectSum
open Metric

namespace FurtherTheorems.BatsonSeed

open Diagram FilteredComplex KhovanovB

universe u

/-- **The link-splitting spectral sequence over a ring, with weights that may agree.**  Let `K` be
a link of the 3-sphere with `n` components, `R` a commutative ring and `w i`, for each component
`i`, any element of `R`.  Diagrams of `K` with numbered components exist, and each has sign
assignments.  Every choice of these gives the deformed complex `C(D, w)`, with a differential `d`
and a decreasing filtration `G`, and so the pages `E_r` of a spectral sequence, such that:

* `E_1` is the Khovanov homology of `K` over `R`, the term of index `p` being the part of quantum
  degree `n - 2 p`;
* the pages `E_r`, `r ≥ 1`, with their differentials, depend on `K` and `w` only: another diagram
  with another sign assignment gives isomorphic ones;
* if the difference of any two different weights is invertible, then the sequence converges to the
  Khovanov homology over `R` of the split union of the sublinks `K^(r)`, `r ∈ R`, where `K^(r)` is
  formed by the components of weight `r`.  That is, the differentials vanish from some page on,
  the limit page is the graded module of the homology of `C(D, w)` for the filtration induced by
  `G`, and this homology is isomorphic to the Khovanov homology of every link that is such a split
  union, read from any diagram of it.

Catalogue: qt-thm-w-part-batson-seed-splitting-1
Convention: the ring is commutative, as the Frobenius algebra of the source asks; the increasing filtration by the quantum degree is read as a decreasing one. -/
theorem linkSplitting_spectralSequence {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e →
        (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
        ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
          let d := batsonSeedDifferential R D s (fun a => w (e a))
          let G := fun p => batsonSeedFiltration R D o (-p)
          ∃ hd : d ∘ₗ d = 0,
            (∀ p, G (p + 1) ≤ G p) ∧ (∀ p, G p ≤ (G p).comap d) ∧
            (∀ p : ℤ, Nonempty (page d d G G G 1 p ≃ₗ[R]
              ⨁ i : ℤ, homology R D o i ((n : ℤ) - 2 * p))) ∧
            Nonempty ((⨁ p : ℤ, page d d G G G 1 p) ≃ₗ[R]
              ⨁ ij : ℤ × ℤ, homology R D o ij.1 ij.2) ∧
            (∀ (D₂ : PD) (o₂ : D₂.Orientation) (e₂ : D₂.Component ≃ Fin n),
              D₂.IsNumberedDiagramOfSphere o₂ K e₂ →
              ∀ s₂ : Fin D₂.numCrossings → ℤˣ, D₂.IsSignAssignment s₂ →
                let d₂ := batsonSeedDifferential R D₂ s₂ (fun a => w (e₂ a))
                let G₂ := fun p => batsonSeedFiltration R D₂ o₂ (-p)
                ∀ (hd₂ : d₂ ∘ₗ d₂ = 0) (r : ℕ), 1 ≤ r →
                  ∃ φ : ∀ p : ℤ, page d d G G G r p ≃ₗ[R] page d₂ d₂ G₂ G₂ G₂ r p,
                    ∀ (p : ℤ) (x : page d d G G G r p),
                      φ (p + r) (pageDifferential d d d G G G G hd hd r p x) =
                        pageDifferential d₂ d₂ d₂ G₂ G₂ G₂ G₂ hd₂ hd₂ r p (φ p x)) ∧
            ((∀ i j : Fin n, w i ≠ w j → IsUnit (w i - w j)) →
              (∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ p : ℤ,
                pageDifferential d d d G G G G hd hd r p = 0) ∧
              Converges d d G G G ∧
              (∃ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                StandardForms.IsSplitUnionOfSublinks K w K' ∧ D'.IsDiagramOfSphere o' K') ∧
              ∀ (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (D' : PD)
                  (o' : D'.Orientation),
                StandardForms.IsSplitUnionOfSublinks K w K' → D'.IsDiagramOfSphere o' K' →
                Nonempty ((LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d))
                  ≃ₗ[R] ⨁ ij : ℤ × ℤ, homology R D' o' ij.1 ij.2)) := sorry

/-- **The splitting-number bound over a ring.**  Let `K` be a link of the 3-sphere, `R` a
commutative ring and `w i`, for each component `i`, an element of `R`, such that `w i - w j` is
invertible for any two different components `i` and `j`.  Let `b` be the largest `k` such that the
page `E_k` of the link-splitting spectral sequence of `K` and `w` is not the limit page `E_∞`.
Then `b` is at most the splitting number of `K`.

In full: diagrams of `K` with numbered components exist, each has sign assignments, and there is
one number `b` for all of these, at most the splitting number, which is the last page with a
non-zero differential and after which every page is isomorphic to the limit page.

Catalogue: qt-thm-w-part-batson-seed-splitting-2
Convention: the ring is commutative, as the Frobenius algebra of the source asks; `b = 0` if the first page is the limit page, as in the proof of the source. -/
theorem linkSplitting_splittingNumber_bound {n : ℕ}
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (R : Type u) [CommRing R]
    (w : Fin n → R) (hw : ∀ i j : Fin n, i ≠ j → IsUnit (w i - w j)) :
    (∃ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
        D.IsNumberedDiagramOfSphere o K e) ∧
      ∃ b : ℕ, (b : ℕ∞) ≤ K.splittingNumber ∧
        ∀ (D : PD) (o : D.Orientation) (e : D.Component ≃ Fin n),
          D.IsNumberedDiagramOfSphere o K e →
          (∃ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s) ∧
          ∀ s : Fin D.numCrossings → ℤˣ, D.IsSignAssignment s →
            let d := batsonSeedDifferential R D s (fun a => w (e a))
            let G := fun p => batsonSeedFiltration R D o (-p)
            ∃ hd : d ∘ₗ d = 0,
              IsGreatest {k : ℕ | k = 0 ∨
                ∃ p : ℤ, pageDifferential d d d G G G G hd hd k p ≠ 0} b ∧
              ∀ k : ℕ, b < k → ∀ p : ℤ,
                Nonempty (page d d G G G k p ≃ₗ[R] pageInfty d d G G G p) := sorry

end FurtherTheorems.BatsonSeed
