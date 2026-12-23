/-
A split strand framed by a sign keeps the surgery class of a framed closure.
-/
import Canon.Bordism.Basic
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Export.FiniteType.StrandInclusion
import Canon.Kirby.Moves
import Canon.Kirby.Surgery

/-!
# Blowing up a framed braid

One more straight strand with the framing `1` or `-1` changes neither the Kirby class of the
closure of a framed braid nor the manifolds obtained by surgery on it.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- Let `β` be a braid with an integer at each of its `n` strands and let `ε` be `1` or `-1`.
The closure of `β` beside a straight strand in the last position labelled `ε` has the class of
the closure of `β`: the two framed links are Kirby equivalent, and a closed oriented 3-manifold is
obtained by surgery on one exactly when it is obtained by surgery on the other.

Catalogue: qt-thm-w-export-closureclass-inclusion
Convention: the class of a labelled closure is the Kirby class of the framed link, which is its class under orientation-preserving homeomorphism of the surgeries; a labelling that is not constant on the components has no closure. -/
theorem framedBraidClosure_strandInclusion {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    (∀ (m m' : ℕ) (g : Fin n → Fin m) (g' : Fin (n + 1) → Fin m')
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) →
        (IsBraidClosureThrough (strandInclusion n β) g' L'.toLink ∧
           ∀ p, L'.framing (g' p) = (Fin.snoc φ ε : Fin (n + 1) → ℤ) p) →
          Kirby.Equivalent L' L) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        (∃ (m' : ℕ) (g' : Fin (n + 1) → Fin m')
            (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
          (IsBraidClosureThrough (strandInclusion n β) g' L'.toLink ∧
             ∀ p, L'.framing (g' p) = (Fin.snoc φ ε : Fin (n + 1) → ℤ) p) ∧
            Kirby.IsSurgery L' M.carrier M.orientation) ↔
          ∃ (m : ℕ) (g : Fin n → Fin m)
            (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
            (IsBraidClosureThrough β g L.toLink ∧
               ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation :=
  sorry

end Export
