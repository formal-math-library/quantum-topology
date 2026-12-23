/-
Mirror symmetry for the torus-knot branes of the resolved conifold: the proof.
-/
import Canon.AlgebraicGeometry.GromovWitten.TorusKnotMirror.Statements
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.Homfly.FangZong.GluedSum
import Canon.Lemmas.StatementNotions.TorusKnotMirror.SignChange

/-!
# Topological recursion for the branes of torus knots: proof

The invariants are glued cumulants of torus knots (`GromovWitten.TorusKnotBrane.isGlued`), and
these are the divisible parts of the potentials of the mirror curve
(`GromovWitten.TorusKnotBrane.exists_curve_of_isGlued`).
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane

open TopologicalRecursion StatementNotions.TorusKnotMirror

/-- **Fang–Zong**: the proof of `openPotential_eq_topologicalRecursion`.

Route: as in the paper the invariants are taken by localisation and compared with the recursion of
the mirror curve, but the comparison is another one, through the torus knot.  So these results,
which the paper cites for it, are not used: the mirror theorem of Givental and of Lian, Liu and Yau
for the discs, the WDVV equation for the annuli, the graph sums of Givental and of Eynard and of
Dunin-Barkowski, Orantin, Shadrin and Spitz, and the agreement of their weights by Fang, Liu and
Zong.  The integral over the fixed maps of one graph is a product over its vertices, edges and discs
(`FixedGraph.integral_eq`), and the graphs are two vertices glued along the edges
(`prod_mul_sides_eq`).  The Hodge integrals at a vertex are the numbers of the recursions of Witten,
Kontsevich and Mumford (`hasHodgeNumbers`), and so the framed topological vertex
(`TorusKnotBrane.hodgeAmplitude_eq_markingAmplitude`: one leg by the recursion of the framed curve,
three legs by continuation in the framings, rational weights by specialisation).  Along an edge the
framing drops out and `p_k = (1 - q^k) / ς(k)` is substituted in the framed products of the discs
(`mk_sum_legAmplitude_mul_shiftedPairing`); the invariants are the values of their cumulants
(`isGlued`), the correlators of the torus knot at `λ = 1 / q`
(`coeff_connectedCorrelator_eq_eval_gluedPoly`).  Those are the divisible parts on the mirror curve
by the recursion for torus knots in the coordinate `s = -q U`: `exists_hasDivisiblePart_disk`, by
residues where the paper has Lagrange inversion, `exists_hasDivisiblePart_annulus` and
`exists_hasDivisiblePart_potential`.  The insertions of `τ₁ H` give `exp (d τ₁) = q^d` by the
divisor equation at each graph (`openInvariant_replicate`).  The comparison is made for the curve
`(log X, -log Y)`, which has the recursion of `(-log X, log Y)`
(`isGenusZeroInvariants_neg_neg_iff`). -/
theorem openPotential_eq_topologicalRecursion_proved (P Q : ℕ) (hP : 0 < P) (hQ : 0 < Q)
    (hPQ : P.Coprime Q) (γ δ : ℤ) (hdet : (Q : ℤ) * δ - (P : ℤ) * γ = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℂ, q ≠ 0 → ‖q‖ < ε →
      let dx := fun U => -logDeriv (mirrorX P Q q) U
      let dy := logDeriv (mirrorY γ δ q)
      ∃ R : Finset ℂ, R.card = 2 ∧
        (∀ U, U ∈ R ↔ U ≠ 0 ∧ 1 + U ≠ 0 ∧ 1 + q * U ≠ 0 ∧ dx U = 0) ∧
        (∃ σ : ℂ → ℂ → ℂ, ∀ a ∈ R, IsDeckInvolution dx a (σ a)) ∧
        (∃ ρ, IsMirrorCoordinate P Q q ρ) ∧
        ∀ σ : ℂ → ℂ → ℂ, (∀ a ∈ R, IsDeckInvolution dx a (σ a)) →
          (∃ ω, IsGenusZeroInvariants dx dy R σ ω) ∧
          ∀ ω, IsGenusZeroInvariants dx dy R σ ω → ∀ ρ, ∀ hρ : IsMirrorCoordinate P Q q ρ,
            let F : (g n : ℕ) → (Fin n → ℕ) → ℕ → ℕ → ℂ := fun g n μ d ℓ =>
              ((MvPowerSeries.coeff (Finsupp.single 1 ℓ) (PowerSeries.coeff d
                (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
                  (openPotential P Q g n))) : ℚ) : ℂ)
            let Sums : (g n : ℕ) → (Fin n → ℕ) → ℂ → Prop := fun g n μ S =>
              ∀ τ : ℂ, Complex.exp τ = q →
                ∃ f : ℕ → ℂ, (∀ d, HasSum (fun ℓ => F g n μ d ℓ * τ ^ ℓ) (f d)) ∧ HasSum f S
            (∃ a, HasDivisiblePart Q (diskPotential q ρ) a ∧
              ∀ μ : Fin 1 → ℕ, Sums 0 1 μ ((-1) ^ ((0 : ℤ) - 1 + 1) * (Q : ℂ) * a μ)) ∧
            (∃ a, HasDivisiblePart Q (annulusPotential ⟨ρ, hρ⟩) a ∧
              ∀ μ : Fin 2 → ℕ, Sums 0 2 μ ((-1) ^ ((0 : ℤ) - 1 + 2) * (Q : ℂ) ^ 2 * a μ)) ∧
            ∀ g n : ℕ, 0 < n → 2 < 2 * g + n →
              ∃ a, HasDivisiblePart Q (fun η => potential (ω g n) fun i => ρ (η i)) a ∧
                ∀ μ : Fin n → ℕ,
                  Sums g n μ ((-1) ^ ((g : ℤ) - 1 + n) * (Q : ℂ) ^ n * a μ) :=
  by
  obtain ⟨ε, hε, H⟩ := exists_curve_of_isGlued hP hQ hdet fun g =>
    isGlued (hasHodgeNumbers g) hP hQ hPQ
  refine ⟨ε, hε, fun q hq0 hq => ?_⟩
  intro dx dy
  obtain ⟨R, hcard, hR, ⟨σ₀, hσ₀⟩, hρ, hrest⟩ := H q hq0 hq
  have hdx : dx = -logDeriv (mirrorX P Q q) := rfl
  have hdy : dy = -mirrorDy γ δ q := funext fun U => (neg_neg _).symm
  rw [hdx, hdy]
  simp only [isDeckInvolution_neg_iff, isGenusZeroInvariants_neg_neg_iff]
  exact ⟨R, hcard, fun U => by simp [hR U], ⟨σ₀, hσ₀⟩, hρ, hrest⟩

end GromovWitten.TorusKnotBrane
