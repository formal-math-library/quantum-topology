/-
Proof of large N duality on the three-sphere.
-/
import Canon.AlgebraicGeometry.GromovWitten.ResolvedConifold.Statements
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.GopakumarVafa.LargeNDuality
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology

/-!
# Large `N` duality on the three-sphere: proof

The logarithm of the partition function is expanded by Euler–Maclaurin, and its coefficients are the
free energies of the resolved conifold.
-/

open scoped Real AlgebraicGeometry
open Filter Asymptotics AlgebraicGeometry CategoryTheory StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten

/-- Large `N` duality on the three-sphere, proved.

Route: the page matches two expansions term by term. The exact partition function, quoted there from
Witten and Periwal, is the one continued here up to a phase
(`GopakumarVafa.exists_phase_forall_level`). The expansion of `log Z_N`, quoted there from an
earlier paper and summed over the holes, is found by Euler–Maclaurin
(`GopakumarVafa.exists_isBigO_log_partition_of_numbers`, in
`GopakumarVafa.largeNDuality_of_hasHodgeNumbers`). The multiple covers of the sphere, taken there
from Faber and Pandharipande and from a one-loop computation, are the gluing of two vertices
(`GopakumarVafa.gwInvariant_conifoldClass`), the Hodge integrals being the numbers of the recursions
of Witten, Kontsevich and Mumford (`GromovWitten.hasHodgeNumbers`). The constant maps, taken there
from the same papers, are `GopakumarVafa.hodgeNumber_lambda_cube`, from the framed vertex with one
row. Maps stay in the sphere by `GromovWitten.eq_zero_of_section_pullbackTautologicalLine`.

Departure: the coefficients with a fixed number of holes, which are zeta values there, are not
needed. Nor is the general shape of the amplitudes of a Calabi–Yau threefold in genus zero, one and
higher, quoted from mirror symmetry: the free energies are sums over the invariants. -/
theorem largeNDuality_threeSphere_proved :
    (∀ (C : Scheme.{0}) (φ : C ⟶ (projectiveLine ℂ).left) (η : (projectiveLine ℂ).left)
      [IsProper (φ ≫ (projectiveLine ℂ).hom)] [IsReduced C] [ConnectedSpace C],
      topologicalKrullDim C ≤ 1 → IsGenericPoint η Set.univ → 0 < φ.finrank η →
      ∀ v : Fin 2 → Γ(pullbackTautologicalLine φ, ⊤), v = 0) ∧
    (∀ (N : ℕ) (gs : ℝ), 1 ≤ N → 0 < gs → 0 < ChernSimons.unitaryThreeSpherePartition N gs) ∧
    (∀ N : ℕ, 1 ≤ N → ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ k : ℕ,
      ChernSimons.unitaryThreeSphereContinuation N (2 * π * Complex.I / (k + N)) =
        u * (ChernSimons.unitaryPartitionFunctionS3 N k : ℂ)) ∧
    ∃ (GW : ℕ → ℕ → ℚ) (F : ℕ → ℝ → ℝ),
      (∀ g d : ℕ, 0 < d → resolvedConifold.gwInvariant g (conifoldClass d) =
        algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) (GW g d)) ∧
      (∀ (g : ℕ) (t : ℝ), 0 < t →
        Summable (fun d : ℕ => (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
        F g t = (if 2 ≤ g then (-1 : ℝ) ^ g *
            ((hodgeIntegral (R := ℚ) g 0 (MvPolynomial.X (g - 1) ^ 3) : ℚ) : ℝ) else 0) +
          ∑' d : ℕ, (GW g (d + 1) : ℝ) * Real.exp (-(d + 1) * t)) ∧
      ∃ a₀ a₁ a₂ a₃ b₀ b₁ c : ℝ, ∀ t : ℝ, 0 < t → ∀ G : ℕ, 2 ≤ G →
        (fun N : ℕ =>
          Real.log (ChernSimons.unitaryThreeSpherePartition N (t / N)) -
            ((t / N) ^ (-2 : ℤ) * (-F 0 t + a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) +
              F 1 t + b₀ + b₁ * t + c * Real.log (t / N) +
              ∑ g ∈ Finset.Icc 2 G, (-1 : ℝ) ^ (g - 1) * (t / N) ^ (2 * g - 2) * F g t))
          =O[atTop] fun N : ℕ => (t / N) ^ (2 * G) :=
  ⟨fun _ φ _ _ _ _ hdim hη hpos v => funext fun i =>
      eq_zero_of_section_pullbackTautologicalLine φ hdim hη hpos (v i),
    GopakumarVafa.largeNDuality_of_hasHodgeNumbers hasHodgeNumbers⟩

end GromovWitten
