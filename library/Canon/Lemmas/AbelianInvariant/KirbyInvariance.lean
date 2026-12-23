/-
Invariance of normalised Gauss sums of linking matrices under Kirby moves.
-/
import Canon.Lemmas.AbelianInvariant.NormalisedGaussSum
import Canon.Lemmas.Kirby.LinkingMatrixInvariant

/-!
# Normalised Gauss sums of linking matrices

For a root of unity `q` with `q ^ (2 N) = q ^ (N N) = 1` at which the Gauss sums of `(1)` and
`(-1)` are not zero, the normalised Gauss sum of the linking matrix of a framed link does not
change under isotopy, reversal of components and Kirby moves.

## Main result

* `Kirby.Equivalent.normalisedGaussSum_eq`.
-/

open scoped Manifold Matrix
open Metric

namespace Kirby

variable {q : ℂ} {N : ℕ} [NeZero N] {m n : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

open MurakamiOhtsukiOkada in
/-- **The normalised Gauss sum of the linking matrix is an invariant of Kirby equivalence.**  In
particular it does not depend on the orientations of the components. -/
theorem Equivalent.normalisedGaussSum_eq (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1)
    (hp : MurakamiOhtsukiOkada.gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : MurakamiOhtsukiOkada.gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (h : Equivalent L L') :
    normalisedGaussSum N q (L.toLink.linkingMatrix L.framing) =
      normalisedGaussSum N q (L'.toLink.linkingMatrix L'.framing) :=
  h.map_linkingMatrix_eq (fun k (A : Matrix (Fin k) (Fin k) ℤ) => normalisedGaussSum N q A)
    (fun _ _ e _ _ _ hA hM hB => normalisedGaussSum_eq_of_congr h₂ hN e hA hM hB)
    fun m n e A B ε hA hε hB => by
      have hq := ne_zero_of_pow_mul_self (N := N) hN
      rw [← normalisedGaussSum_eq_of_congr h₂ hN e.symm (M := 1)
        (B := B.submatrix e e) (A := B) ?_ (by simp) (by simp), hB,
        normalisedGaussSum_fromBlocks hq,
        show (Matrix.of fun _ _ : Unit => ε) = Matrix.diagonal fun _ => ε by ext; simp,
        normalisedGaussSum_diagonal hq hp hn fun _ => Int.isUnit_iff.2 hε, mul_one]
      have hs : (B.submatrix e e).IsSymm := hB ▸ hA.fromBlocks Matrix.transpose_zero
        (Matrix.IsSymm.ext fun _ _ => rfl)
      simpa using hs.submatrix e.symm

end Kirby
