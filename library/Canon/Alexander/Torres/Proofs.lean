/-
Proof of Torres's symmetry of the multivariable Alexander polynomial of a link.
-/
import Canon.Alexander.Torres.Statements
import Canon.Lemmas.FurtherTheorems.Torres.Proofs.Symmetry
import Canon.Lemmas.StandardForms.Torres.ClosedBraid

/-!
# The Torres conditions: symmetry

A link of the 3-sphere is a closed braid.  A homology sphere is surgery on a link of the 3-sphere,
so a link in it is read on a closed braid too, of which the other components are killed.  The two
reduction formulas are in `Proofs/Reduction` and `Proofs/ReductionTwo`.
-/

open scoped Manifold ContDiff
open Metric AddMonoidAlgebra FurtherTheorems.TorresFormula

namespace Knot.Link

/-- Torres symmetry: for a link with at least two components the Alexander polynomial is
unchanged, up to a unit, by the inversion of all variables.

Route: the source cites Torres and Fox, and says that its method for the reduction formula gives the
symmetry too.  Departure: neither the dual presentations of the former nor the Seifert surfaces of
the latter are used.  In the 3-sphere, a finite presentation of the group comes from Alexander's
theorem and the Artin presentation of a closed braid
(`Knot.Link.exists_presentation_sphere`), Fox's polynomial is an order of the Alexander module
(`Knot.Link.IsFoxAlexanderPolynomial.isMultivariableAlexanderPolynomial`), and the invariant form of
the coloured Burau matrices makes it symmetric (`StandardForms.Torres.exists_symmetry_exponents`).
In a homology sphere the polynomial exists and is unique by
`FurtherTheorems.TorresFormula.exists_forall_isAlexanderPolynomial_iff`.  The group of the link is
presented by a closed braid with the loop words of some components killed
(`FurtherTheorems.Torres.exists_closurePresentation`).  When none of these is zero in homology, the
polynomial times symmetric factors is a cofactor of the coloured Burau matrix of the whole closed
braid (`FurtherTheorems.Torres.associated_mapDomain_neg_of_forall_ne`).  Otherwise a strand is added
that winds around them, and removed by the reduction formula
(`FurtherTheorems.Torres.associated_mapDomain_neg_of_single`). -/
theorem torres_symmetry_proved {μ : ℕ} (hμ : 2 ≤ μ) :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ,
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → L.IsFoxAlexanderPolynomial Δ' →
          Associated Δ Δ') ∧
        ∀ Δ, L.IsFoxAlexanderPolynomial Δ →
          Associated (mapDomain (fun s : Fin μ → ℤ => -s) Δ) Δ) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M μ),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ Δ', IsAlexanderPolynomial o L Δ → IsAlexanderPolynomial o L Δ' →
              Associated Δ Δ') ∧
            ∀ Δ, IsAlexanderPolynomial o L Δ →
              Associated (mapDomain (fun s : Fin μ → ℤ => -s) Δ) Δ := by
  refine ⟨fun L => ?_, fun o L hM => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ ≠ 0)
    obtain ⟨⟨x, k, m, r, ⟨e⟩⟩, -⟩ := exists_presentation_sphere L (by omega)
    refine ⟨exists_isFoxAlexanderPolynomial_of_mulEquiv n.succ_pos r e,
      fun Δ Δ' h h' => h.associated_of_pos h' n.succ_pos, fun Δ h => ?_⟩
    obtain ⟨ν, hν, -⟩ := StandardForms.Torres.exists_symmetry_exponents hμ L
      (h.isMultivariableAlexanderPolynomial hμ)
    rw [hν]
    exact associated_unit_mul_left _ _ ((isUnit_one.neg.pow _).mul
      (int_isUnit_iff.2 ⟨_, Or.inl rfl⟩))
  · obtain ⟨Δ₀, hΔ₀⟩ := exists_forall_isAlexanderPolynomial_iff hM o L
    exact ⟨⟨Δ₀, (hΔ₀ _).2 (Associated.refl _)⟩,
      fun Δ Δ' h h' => ((hΔ₀ _).1 h).symm.trans ((hΔ₀ _).1 h'),
      fun Δ h => h.associated_mapDomain_neg hμ⟩

end Knot.Link
