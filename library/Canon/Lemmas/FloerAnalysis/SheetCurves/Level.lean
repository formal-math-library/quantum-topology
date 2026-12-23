/-
Holomorphic discs with whole copies of the surface.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Hadamard

/-!
# Discs with whole copies of the surface

A holomorphic curve over the strip may consist of the points of a holomorphic disc in the symmetric
product of a surface and finitely many copies of the surface.

## Main definition

* `FloerAnalysis.IsLevel z a b N u y x l k`: the curve `N` joins the generators `[y, l]` and
  `[x, k]`.
-/

open Complex HeegaardFloer Metric Set SymmetricProductSpace
open Complex.HadamardThreeLines (verticalStrip)
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ}

open Classical in
/-- The curve `N` over the strip consists of the points of the holomorphic disc `u` from `y` to `x`
and of finitely many copies of the surface. The numbers `l` and `k` differ at least by the
multiplicity of the disc at the basepoint `z`, and by more if there are copies. -/
structure IsLevel (z : S) (a b : Fin g → Circle → S) (N : ℂ → S → ℕ∞)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (y x : SymmetricProductSpace S g)
    (l k : ℕ) : Prop where
  isWhitneyDisk : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u
  isHolomorphicDisk : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u
  finite : {ζ ∈ verticalStrip 0 1 | ∃ p, N ζ p = ⊤}.Finite
  count_eq (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) (h : ∀ p, N ζ p ≠ ⊤) (p : S) :
    ((points (stripForm u (ζ.re, ζ.im))).count p : ℕ∞) = N ζ p
  exists_multiplicity : ∃ n : ℕ, HasClassMultiplicity SymmetricProductSpace.mk
    (fun j => range (a j)) (fun j => range (b j)) z (Quot.mk _ ⟨u, isWhitneyDisk⟩) n ∧ l + n ≤ k ∧
      (l + n = k → ∀ ζ ∈ verticalStrip 0 1, ∀ p, N ζ p ≠ ⊤)

end FloerAnalysis
