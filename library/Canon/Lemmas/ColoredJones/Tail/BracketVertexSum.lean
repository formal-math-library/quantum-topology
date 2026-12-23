/-
The Chebyshev decorated bracket of a diagram code is its coloured vertex sum.
-/
import Canon.Lemmas.ColoredJones.Tail.BandCable
import Canon.Lemmas.ColoredJones.Tail.BandChebyshev
import Canon.LinkPoly.MultiBracket

/-!
# The bracket with Chebyshev polynomials as a vertex sum

The bracket of every cable is a band sum of strands of colour `1`, and the band sums weighted by
the coefficients of `S_N` add up to the vertex sum of colour `N`.

## Main results

* `Diagram.PD.multiBracketAt_chebyshevS_eq_vertexSum`: the multi-bracket with `S_N` on every
  component is the coloured vertex sum, for every turning of the code.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- **The bracket with Chebyshev polynomials is the coloured vertex sum**, in every ring with
units `η` and `A` such that `η ^ 4 = -A ^ 2` and every homomorphism `φ` with `φ q = A ^ (-4)`. -/
theorem multiBracketAt_chebyshevS_eq_vertexSum (D : PD) (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) {τ : D.Dart → ℤ}
    (hτ : CombinatorialMapB.IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (N : ℕ) :
    LinkPoly.multiBracketAt A D (fun _ => Polynomial.Chebyshev.S R (N : ℤ)) =
      D.vertexSum η A φ τ N := by
  classical
  obtain ⟨o⟩ := D.exists_orientation
  rw [← D.sum_piFinset_chebyshevS_mul_bandSum o τ hφ hτ.odd N, LinkPoly.multiBracketAt,
    ← LinkPoly.sum_piFinset_prod_coeff_mul_of_subset _ _ fun _ => range (N + 1)]
  · refine sum_congr rfl fun m _ => ?_
    rw [bracketAt_cable_eq_bandSum D η A φ hη hφ o hτ m]
  · intro i j hj
    rw [mem_range]
    by_contra h
    refine Polynomial.mem_support_iff.1 hj ?_
    rw [← Polynomial.Chebyshev.map_S (Int.castRingHom R), Polynomial.coeff_map,
      LinkPoly.coeff_chebyshevS_eq_zero_of_lt N j (by omega), map_zero]

end PD

end Diagram
