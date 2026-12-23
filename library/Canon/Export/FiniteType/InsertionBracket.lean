/-
Alternating sums of surgeries on framed closed braids with Borromean braids inserted.
-/
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Kirby.Surgery
import Canon.Manifold3.FiniteType
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Insertion brackets

A framed closed braid presents a 3-manifold by surgery, and a Y-graph in that manifold whose
leaves go around three strands of the braid is the insertion of a conjugate of the Borromean
braid. The brackets of `d` such Y-graphs are the insertion brackets of degree `d`.

## Main definitions

* `Export.IsInsertionBracket.borromeanBraid`: the commutator `⁅σ₀², σ₁²⁆`.
* `Export.IsInsertionBracket.IsSum`: the alternating sum of a family of inserted braids.
* `Export.IsInsertionBracket d x`: `x` is an insertion bracket of degree `d`.
-/

open scoped Manifold commutatorElement

noncomputable section

namespace Export

open Braid BraidGroup

variable {n d : ℕ}

/-- The pure braid `σ₀² σ₁² σ₀⁻² σ₁⁻²` on the first three strands, whose closure is the Borromean
rings together with unlinked trivial strands. -/
def IsInsertionBracket.borromeanBraid (hn : 3 ≤ n) : BraidGroup n :=
  ⁅σ (⟨0, by omega⟩ : Fin (n - 1)) ^ 2, σ (⟨1, by omega⟩ : Fin (n - 1)) ^ 2⁆

/-- `x` is the sum, over the sets `S` of indices, of `(-1) ^ |S|` times the class of an integral
homology sphere `W S` obtained by surgery on the closure, framed by `φ`, of `β` followed by the
product, in increasing order, of the braids `b i` with `i` in `S`. -/
def IsInsertionBracket.IsSum (φ : Fin n → ℤ) (β : BraidGroup n) (b : Fin d → BraidGroup n)
    (x : Manifold3.HomologySphereClass →₀ ℚ) : Prop :=
  ∃ (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier),
    (∀ S : Finset (Fin d), ∃ (m : ℕ) (a : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough (β * (List.ofFn fun i => if i ∈ S then b i else 1).prod) a L.toLink ∧
         ∀ p, L.framing (a p) = φ p) ∧
        Kirby.IsSurgery L (W S).carrier (W S).orientation) ∧
    x = ∑ S : Finset (Fin d),
      (-1 : ℚ) ^ S.card • Finsupp.single (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1

/-- The element `x` of the rational vector space on the classes of oriented integral homology
spheres is an **insertion bracket of degree `d`**: a bracket `[M, G] = ∑ (-1) ^ |S| M_S` of `d`
Y-graphs in braid form. For some framed braid `(β, φ)` on `n ≥ 3` strands and some conjugators
`g i`, it is the alternating sum, over the sets `S` of indices, of the homology spheres obtained
by surgery on the framed closures of `β` followed by the conjugates `g i · B · (g i)⁻¹` with `i`
in `S`, where `B = σ₀² σ₁² σ₀⁻² σ₁⁻²` is the Borromean braid. Here `M` is the surgery on the
closure of `β`, and inserting the `i`-th conjugate is surgery on a Y-graph whose three leaves are
meridians of three strands.

See more: standard textbooks
See more: ggp-calculus-clovers-finite p.4
Convention: braid form: `M` is surgery on the closure of `β`; inserting a conjugate of the Borromean braid is surgery on a Y-graph whose leaves are meridians of three strands; all `2 ^ d` manifolds are homology spheres; signs `(-1) ^ |S|`; generators count from 0; kept factors follow `β` in increasing order. -/
def IsInsertionBracket (d : ℕ) (x : Manifold3.HomologySphereClass →₀ ℚ) : Prop :=
  ∃ (n : ℕ) (hn : 3 ≤ n) (φ : Fin n → ℤ) (β : BraidGroup n) (g : Fin d → BraidGroup n),
    IsInsertionBracket.IsSum φ β
      (fun i => g i * IsInsertionBracket.borromeanBraid hn * (g i)⁻¹) x

end Export
