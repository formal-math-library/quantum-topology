import Canon.ChernSimons.ThreeSphere.Statements
import Canon.Lemmas.ChernSimons.PairProduct
import Canon.Lemmas.GopakumarVafa.BarnesExpansion
import Canon.Lemmas.GopakumarVafa.MeshSum

/-!
# Proofs of the genus expansion on the three-sphere
-/

open scoped Real
open Filter Asymptotics

namespace ChernSimons

/-- The expansion is that of `log G (N + 1)` plus the Euler–Maclaurin expansion of a smooth
function on a mesh of width `1 / N`; uniqueness is that of asymptotic coefficients.

Route: the source takes the exact partition function from Periwal, the shift of the level to `k + N`
from Witten and the expansion from an appendix of another paper, and gives the coefficients as zeta
series.  Here the shift is part of the definition `unitaryPartitionFunctionS3`, and the continuation
is compared with that function by `GopakumarVafa.continuation_level_phase` and
`norm_unitaryPartitionFunctionS3_eq_prod_pow`.  Stirling's series for `log G (N + 1)` is
`GopakumarVafa.exists_hasEvenExpansion_barnesRest` and the sum over the mesh is
`GopakumarVafa.hasEvenExpansion_meshSum`, both by Euler–Maclaurin in place of the zeta series. -/
theorem tHooftGenusExpansion_proved :
    (∀ (N : ℕ) (gs : ℝ), 1 ≤ N → 0 < gs →
      0 < unitaryThreeSpherePartition N gs ∧
        (unitaryThreeSpherePartition N gs : ℂ) = unitaryThreeSphereContinuation N gs) ∧
    (∀ N k : ℕ, 1 ≤ N → ∃ u : ℂ, ‖u‖ = 1 ∧
      unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (unitaryPartitionFunctionS3 N k : ℂ)) ∧
    ∃! F : ℕ → Set.Ioi (0 : ℝ) → ℝ, ∀ (t : Set.Ioi (0 : ℝ)) (G : ℕ),
      (fun N : ℕ =>
        Real.log (unitaryThreeSpherePartition N ((t : ℝ) / N))
          - (1 / 12 : ℝ) * Real.log ((t : ℝ) / N)
          - ∑ g ∈ Finset.range (G + 1), ((t : ℝ) / N) ^ (2 * (g : ℤ) - 2) * F g t)
        =O[atTop] (fun N : ℕ => ((N : ℝ) ^ (2 * G))⁻¹) :=
  ⟨fun N _ _ hg => GopakumarVafa.partition_pos_and_real N hg,
    fun N k hN => by
      obtain ⟨u, hu, h⟩ := GopakumarVafa.continuation_level_phase N k hN
      refine ⟨u * (Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4))⁻¹, ?_, ?_⟩
      · rw [norm_mul, hu, norm_inv]
        simp [Complex.norm_exp, sq]
      · rw [h, unitaryPartitionFunctionS3_eq_phase_mul_norm,
          norm_unitaryPartitionFunctionS3_eq_prod_pow, Nat.cast_add, mul_assoc,
          inv_mul_cancel_left₀ (Complex.exp_ne_zero _)],
    GopakumarVafa.existsUnique_genusCoefficients
      (fun t N => Real.log (unitaryThreeSpherePartition N (t / N)) - 1 / 12 * Real.log (t / N))
      fun t ht =>
        let ⟨_, _, _, hC⟩ := GopakumarVafa.exists_hasEvenExpansion_barnesRest
        ⟨_, GopakumarVafa.hasEvenExpansion_logPartition ht hC
          (GopakumarVafa.hasEvenExpansion_meshSum t)⟩⟩

end ChernSimons
