/-
Proof of Torres's reduction formula for links with at least three components.
-/
import Canon.Alexander.Torres.Statements
import Canon.Lemmas.Alexander.TorresReduction
import Canon.FurtherTheorems.TorresFormula.Proofs

/-!
# The Torres conditions: the reduction formula

The last variable of the Alexander polynomial is set to one, which leaves the polynomial of the link
without its last component, times a factor given by the linking numbers.
-/

open scoped Manifold ContDiff
open Metric AddMonoidAlgebra FurtherTheorems.TorresFormula

namespace Knot.Link

/-- Torres reduction formula for at least three components.

Route: the source cites its Lemma 7, the effect of leaving out a component on one-variable
polynomials, its Proposition 1, the passage between one variable and several, and its Lemma 2, by
which the specialisations to one variable decide equality.  Departure: all three are replaced by the
analogue of Lemma 7 in several variables at once, proved without Seifert surfaces.  In the 3-sphere
this is `Knot.Link.associated_mapDomain_castSucc_of_two_le`: the link is a closed braid
(`Knot.Link.exists_isClosedBraidFrom_isotopic_toSphere`, Alexander's theorem), its group is
presented by the Artin relators
(`Braid.IsClosedBraidFrom.exists_mulEquiv_presentedGroup_isMeridian_of_two_le`), setting the
generators of the last component to one presents the group of the smaller link
(`Knot.Link.exists_monoidHom_sublink_castSucc`, `Alexander.exists_presentation_keepGen`), and at
colour one a cofactor of one minus the coloured Burau matrix splits into `1 - t^(-l)` and a
cofactor of the smaller link (`Burau.adjugate_one_sub_foxMatrix_of_trivial`,
`Burau.associated_adjugate_submatrix_of_isRelPrime`).  In a homology sphere it is
`FurtherTheorems.TorresFormula.torres_formula_proved`, which does the same for a closed braid with some
components killed. -/
theorem torres_reduction_proved {m : ℕ} (hm : 2 ≤ m) :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1),
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ₁ Δ₂, L.IsFoxAlexanderPolynomial Δ₁ → L.IsFoxAlexanderPolynomial Δ₂ →
          Associated Δ₁ Δ₂) ∧
        (∃ Δ', (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ') ∧
        (∀ Δ₁ Δ₂, (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ₁ →
          (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ₂ → Associated Δ₁ Δ₂) ∧
        ∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ →
          (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ' →
            Associated (mapDomain (fun (s : Fin (m + 1) → ℤ) (i : Fin m) => s i.castSucc) Δ)
              ((single (fun i : Fin m => L.sphereLinkingNumber i.castSucc (Fin.last m)) 1 - 1) *
                Δ')) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M (m + 1)),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∀ i : Fin m, ∃! l : ℤ, IsLinkingNumber o L i.castSucc (Fin.last m) l) ∧
            (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ →
              Associated Δ₁ Δ₂) ∧
            (∃ Δ', IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ') ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₁ →
              IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₂ → Associated Δ₁ Δ₂) ∧
            ∀ (l : Fin m → ℤ) (Δ : AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ))
              (Δ' : AddMonoidAlgebra ℤ (Fin m → ℤ)),
              (∀ i, IsLinkingNumber o L i.castSucc (Fin.last m) (l i)) →
                IsAlexanderPolynomial o L Δ →
                  IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ' →
                    Associated (mapDomain (fun s i => s i.castSucc) Δ) ((single l 1 - 1) * Δ') := by
  refine ⟨fun L => ?_, fun o L hM => ?_⟩
  · obtain ⟨⟨x, k, l, r, ⟨e⟩⟩, ⟨y, k', l', r', ⟨e'⟩⟩⟩ := exists_presentation_sphere L (by omega)
    exact ⟨exists_isFoxAlexanderPolynomial_of_mulEquiv m.succ_pos r e,
      fun Δ₁ Δ₂ h h' => h.associated_of_pos h' m.succ_pos,
      exists_isFoxAlexanderPolynomial_of_mulEquiv (by omega) r' e',
      fun Δ₁ Δ₂ h h' => h.associated_of_pos h' (by omega),
      fun Δ Δ' h h' => associated_mapDomain_castSucc_of_two_le hm
        (h.isMultivariableAlexanderPolynomial (by omega))
        (h'.isMultivariableAlexanderPolynomial hm)⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := torres_formula_proved hM o (by omega) L
    exact ⟨h₁, h₂, h₃, h₄, h₅, fun l Δ Δ' hl hΔ hΔ' => (h l Δ Δ' hl hΔ hΔ').2 hm⟩

end Knot.Link
