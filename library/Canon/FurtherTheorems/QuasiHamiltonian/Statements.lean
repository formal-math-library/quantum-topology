/-
Statement: the double of a compact Lie group is a quasi-Hamiltonian space of two copies of it.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.FurtherNotions.MaurerCartan

/-!
# The double `D(G)` of a compact Lie group

`G × G` with the action of `G × G` for which `D(G)` plays the part of the cotangent bundle `T^*G`.
-/

open LieGroup FurtherNotions.MaurerCartan
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.QuasiHamiltonian

/-- **The double `D(G)` is a quasi-Hamiltonian `G × G`-space.**  Let `G` be a compact Lie group with
an invariant inner product on its Lie algebra.  Let `G × G` act on `D(G) = G × G` by
`(g₁, g₂) • (a, b) = (g₁ a g₂⁻¹, g₂ b g₁⁻¹)`.  The two-form of the double is
`(1/2) (a^*θ, b^*θ̄) + (1/2) (a^*θ̄, b^*θ)`, where `θ` and `θ̄` are the left and the right
Maurer–Cartan form.  With this two-form and the moment map `(a, b) ↦ (a b, a⁻¹ b⁻¹)` the double is a
quasi-Hamiltonian `G × G`-space, for the orthogonal sum of two copies of the inner product.

Catalogue: qt-thm-w-part-amm-quasi-hamiltonian-1
See more: amm-lie-group-valued p.6
Convention: generating fields are velocities of `exp (t ξ) • x`; the inner product for `G × G` is the orthogonal sum. -/
theorem isQuasiHamiltonian_double {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
    (m : OrthogonalStructure I G) (_hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI : MulAction (G × G) (G × G) :=
      { smul := fun g p => (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)
        one_smul := fun p => show ((1 : G) * p.1 * (1 : G)⁻¹, (1 : G) * p.2 * (1 : G)⁻¹) = p by simp
        mul_smul := fun g h p =>
          show (g.1 * h.1 * p.1 * (g.2 * h.2)⁻¹, g.2 * h.2 * p.2 * (g.1 * h.1)⁻¹) =
            (g.1 * (h.1 * p.1 * h.2⁻¹) * g.2⁻¹, g.2 * (h.2 * p.2 * h.1⁻¹) * g.1⁻¹) by
              simp [mul_assoc] }
    (∀ (p : G × G) (u v : TangentSpace (I.prod I) p),
      letI a := mfderiv (I.prod I) I Prod.fst p
      letI b := mfderiv (I.prod I) I Prod.snd p
      m.doubleForm p ![u, v] =
        1 / 2 * (m.form (leftForm p.1 (a u)) (rightForm p.2 (b v)) -
          m.form (leftForm p.1 (a v)) (rightForm p.2 (b u))) +
        1 / 2 * (m.form (rightForm p.1 (a u)) (leftForm p.2 (b v)) -
          m.form (rightForm p.1 (a v)) (leftForm p.2 (b u)))) ∧
      IsQuasiHamiltonian (I.prod I) (m.prod m) m.doubleForm
        (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) :=
  sorry

end FurtherTheorems.QuasiHamiltonian
