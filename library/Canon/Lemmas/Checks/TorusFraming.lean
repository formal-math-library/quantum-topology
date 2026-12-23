/-
The framing of a torus knot by its torus, read off the closed braid.
-/
import Canon.Knot.TorusFraming
import Canon.Lemmas.QuantumInvariant.TorusKnot.FramingNumber

/-!
# The framing of a torus knot by its torus

Morton and Manchón draw the torus knot as the closure of `(β_m)^n`, where `β_m` is the braid
`σ_1 ⋯ σ_{m-1}` with a curl on one strand, and frame it by the plane.  The framing number is then
the number of signed crossings, `n (m - 1)` of the braid and `n` of the curls.

## Main results

* `Checks.TorusFraming.isTorusParallelPair_closure`: the parallel on the torus has this framing.
-/

open scoped Manifold

namespace Checks.TorusFraming

open Knot

/-- **The framing by the torus is the one by the plane of the closed braid `(β_m)^n`.** For `m ≥ 1`
and `n` coprime to `m` the first curve of the pair is the closure of `(σ_1 ⋯ σ_{m-1})^n`, and the
second one links it as often as the diagram has signed crossings: `n (m - 1)` times for the braid
and `n` times for the curls. -/
theorem isTorusParallelPair_closure {m : ℕ} {n : ℤ} (hm : 0 < m) (hmn : Int.gcd m n = 1)
    {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2} (hP : IsTorusParallelPair m n P)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : Braid.IsClosure (Braid.torusBraid m n) L) :
    (P.component 0).IsotopicB L ∧ P.linkingNumber 0 1 = n * (m - 1) + n := by
  obtain ⟨P', hP', h, hlk⟩ := Braid.exists_parallel_torus_pair hm hmn hL
  obtain rfl : P = P' := Link.ext fun i t => (hP i t).trans (hP' i t).symm
  exact ⟨h, hlk.trans (by ring)⟩

end Checks.TorusFraming
