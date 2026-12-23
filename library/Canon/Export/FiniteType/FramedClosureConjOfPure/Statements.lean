/-
Conjugation by a pure braid keeps the framed closure.
-/
import Canon.Braid.Pure
import Canon.Export.FiniteType.FramedBraidClosure

/-!
# Conjugation of framed braids

A braid and its conjugate by a pure braid, with the same integers at the positions, close up to
the same class of framed links.
-/

open scoped Manifold

namespace Export

open Braid

/-- For a pure braid `g` and integers `φ` at the positions, the framed links that are closures of
`g⁻¹ * β * g` framed by `φ` are exactly those that are closures of `β` framed by `φ`, the
component through each position being the same.

Catalogue: qt-thm-w-export-closureclass-conj-of-pure
Convention: the class of a labelled closure is the set of oriented framed links in the 3-sphere isotopic to it with the names of the components; no strand at all is allowed. -/
theorem isFramedBraidClosure_conj_of_pure {n m : ℕ} (β g : BraidGroup n)
    (hg : g ∈ PureBraidGroup n) (φ : Fin n → ℤ) (lab : Fin n → Fin m)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    (IsBraidClosureThrough (g⁻¹ * β * g) lab L.toLink ∧ ∀ p, L.framing (lab p) = φ p) ↔
      (IsBraidClosureThrough β lab L.toLink ∧ ∀ p, L.framing (lab p) = φ p) :=
  sorry

end Export
