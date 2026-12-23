/-
A component together with its meridian framed zero can be deleted.
-/
import Canon.Bordism.Basic
import Canon.Braid.Pure
import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Export.FiniteType.StrandInclusion
import Canon.Kirby.Moves
import Canon.Kirby.Surgery
import Canon.Knot.LinkingNumber
import Canon.Knot.MeridianComponent

/-!
# Deleting a component with its meridian

A component that closes one added strand, together with a meridian of it framed zero, can be
deleted from the closure of a framed braid.
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- Let `β` be a braid on `n` strands framed by `φ`. Add a strand on the right that follows a
word `v` in the loops `A_{i,n+1}` around the first `n` strands, framed by `k`, and then a strand
framed `0` with the full twist `σ ^ (2 * e)` of the last two, `e` being `1` or `-1`. When `φ` is
constant on the components of the closure of `β`, both framed closures exist. In the enlarged
one the two added strands close to two new components, the last of which is a meridian of the
other, with linking number `e` with it and `0` with the components of `β`; and this framed link
is Kirby equivalent to the framed closure of `β`; equivalently, a closed oriented 3-manifold is
obtained by surgery on the one exactly when on the other.

Catalogue: qt-thm-w-export-closureclass-pair
Convention: strands and generators are numbered from 0, so the two added strands have the positions `n` and `n + 1`; a meridian is one up to isotopy of the whole link; a labelling not constant on the components has no closure. -/
theorem framedBraidClosure_pair {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ)
    (v : FreeGroup (Fin n)) {e : ℤ} (he : e = 1 ∨ e = -1) (k : ℤ) :
    let pair : BraidGroup (n + 2) :=
      strandInclusion (n + 1) (strandInclusion n β *
          FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc (Fin.last n)) v) *
        BraidGroup.σ (n := n + 2) ⟨n, by omega⟩ ^ (2 * e)
    let ψ : Fin (n + 2) → ℤ := Fin.snoc (Fin.snoc φ k) 0
    ((∀ p q, (BraidGroup.toPerm n β).SameCycle p q → φ p = φ q) →
      (∃ (m : ℕ) (g : Fin n → Fin m)
          (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough β g L.toLink ∧
           ∀ p, L.framing (g p) = φ p)) ∧
      ∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
          (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
        (IsBraidClosureThrough pair g' L'.toLink ∧
           ∀ p, L'.framing (g' p) = ψ p)) ∧
    (∀ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
      (IsBraidClosureThrough pair g' L'.toLink ∧
         ∀ p, L'.framing (g' p) = ψ p) →
      L'.toLink.IsMeridianComponent (g' (Fin.last (n + 1))) (g' (Fin.last n).castSucc) ∧
        g' (Fin.last (n + 1)) ≠ g' (Fin.last n).castSucc ∧
        L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' (Fin.last n).castSucc) = e ∧
        (∀ p : Fin n, g' p.castSucc.castSucc ≠ g' (Fin.last n).castSucc ∧
          g' p.castSucc.castSucc ≠ g' (Fin.last (n + 1)) ∧
          L'.toLink.sphereLinkingNumber (g' (Fin.last (n + 1))) (g' p.castSucc.castSucc) = 0) ∧
        ∀ (m : ℕ) (g : Fin n → Fin m)
          (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          (IsBraidClosureThrough β g L.toLink ∧
             ∀ p, L.framing (g p) = φ p) → Kirby.Equivalent L' L) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
            (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
          (IsBraidClosureThrough pair g' L'.toLink ∧
             ∀ p, L'.framing (g' p) = ψ p) ∧ Kirby.IsSurgery L' M.carrier M.orientation) ↔
          ∃ (m : ℕ) (g : Fin n → Fin m)
            (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
            (IsBraidClosureThrough β g L.toLink ∧
               ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation :=
  sorry

end Export
