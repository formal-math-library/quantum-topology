/-
Proof of Torres's reduction formula for links with two components.
-/
import Canon.Alexander.Torres.Statements
import Canon.Lemmas.Alexander.TorresReduction
import Canon.FurtherTheorems.TorresFormula.Proofs

/-!
# The Torres conditions: two components

For two components the factor of the reduction formula is a quotient of `t ^ l - 1` by `t - 1`.
-/

open scoped Manifold ContDiff
open Metric AddMonoidAlgebra FurtherTheorems.TorresFormula

namespace Knot.Link

/-- Torres reduction formula for two components.

Route: the case of two components, with the same departure as `Knot.Link.torres_reduction_proved`,
so that the source's Proposition 1, Lemma 2 and Lemma 7 are not used: in the 3-sphere the cofactor
of the first component is an order of its Alexander module itself
(`Burau.isOrder_adjugate_submatrix_of_generator`), which gives `(t - 1) Δ_L(t, 1) = (t^l - 1)
Δ_{L₁}(t)` up to a unit (`Knot.Link.associated_mapDomain_castSucc_of_eq_one`), and `t - 1` is
cancelled. In a homology sphere the formula is the case of two components of
`FurtherTheorems.TorresFormula.torres_formula_proved`. -/
theorem torres_reduction_two_proved :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ₁ Δ₂, L.IsFoxAlexanderPolynomial Δ₁ → L.IsFoxAlexanderPolynomial Δ₂ →
          Associated Δ₁ Δ₂) ∧
        (∃ Δ', (L.component 0).IsFoxAlexanderPolynomial Δ') ∧
        (∀ Δ₁ Δ₂, (L.component 0).IsFoxAlexanderPolynomial Δ₁ →
          (L.component 0).IsFoxAlexanderPolynomial Δ₂ → Associated Δ₁ Δ₂) ∧
        ∃ P : AddMonoidAlgebra ℤ (Fin 1 → ℤ),
          P * (single (fun _ => 1) 1 - 1) = single (fun _ => L.sphereLinkingNumber 0 1) 1 - 1 ∧
          (0 ≤ L.sphereLinkingNumber 0 1 →
            P = ∑ j ∈ Finset.range (L.sphereLinkingNumber 0 1).toNat,
              single (fun _ => (j : ℤ)) 1) ∧
          (L.sphereLinkingNumber 0 1 ≤ 0 →
            P = -∑ j ∈ Finset.range (-L.sphereLinkingNumber 0 1).toNat,
              single (fun _ => L.sphereLinkingNumber 0 1 + j) 1) ∧
          ∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → (L.component 0).IsFoxAlexanderPolynomial Δ' →
            Associated (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ) (P * Δ') ∧
              (L.sphereLinkingNumber 0 1 = 0 →
                mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ = 0)) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M 2),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∃! l : ℤ, IsLinkingNumber o L 0 1 l) ∧
            (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ →
              Associated Δ₁ Δ₂) ∧
            (∃ Δ', IsAlexanderPolynomial o (L.component 0) Δ') ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.component 0) Δ₁ →
              IsAlexanderPolynomial o (L.component 0) Δ₂ → Associated Δ₁ Δ₂) ∧
            ∀ l : ℤ, IsLinkingNumber o L 0 1 l → ∃ P : AddMonoidAlgebra ℤ (Fin 1 → ℤ),
              P * (single (fun _ => 1) 1 - 1) = single (fun _ => l) 1 - 1 ∧
                ∀ Δ Δ', IsAlexanderPolynomial o L Δ → IsAlexanderPolynomial o (L.component 0) Δ' →
                  Associated (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ) (P * Δ') := by
  refine ⟨fun L => ?_, fun o L hM => ?_⟩
  · obtain ⟨⟨x, k, q, r, ⟨e⟩⟩, hsub⟩ := exists_presentation_sphere L one_pos
    rw [show L.sublink Fin.castSuccEmb = L.component 0 from Link.ext fun i t => by
      rw [Subsingleton.elim i 0]; rfl] at hsub
    obtain ⟨y, k', q', r', ⟨e'⟩⟩ := hsub
    refine ⟨exists_isFoxAlexanderPolynomial_of_mulEquiv two_pos r e,
      fun Δ₁ Δ₂ h h' => h.associated_of_pos h' two_pos,
      exists_isFoxAlexanderPolynomial_of_mulEquiv one_pos r' e',
      fun Δ₁ Δ₂ h h' => h.associated_of_pos h' one_pos, ?_⟩
    set l := L.sphereLinkingNumber 0 1
    set ι : ℤ → AddMonoidAlgebra ℤ (Fin 1 → ℤ) := fun j => single (fun _ => j) 1 with hι
    have hmul : ∀ a b, ι a * ι b = ι (a + b) := fun a b => by
      simp only [hι, single_mul_single, mul_one]
      rfl
    have hι0 : ι 0 = 1 := rfl
    have hne : ι 1 - 1 ≠ 0 := by
      rw [sub_ne_zero, ← hι0]
      exact fun h => one_ne_zero (congrFun (single_left_injective one_ne_zero h) (0 : Fin 1))
    have hgeom : ∀ (a : ℤ) (N : ℕ),
        (∑ j ∈ Finset.range N, ι (a + j)) * (ι 1 - 1) = ι (a + N) - ι a := fun a N => by
      have h := Finset.sum_range_sub (fun j : ℕ => ι (a + j)) N
      simp only [Nat.cast_zero, add_zero] at h
      rw [Finset.sum_mul, ← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_sub, mul_one, hmul, Nat.cast_succ, add_assoc]
    -- both formulas for the quotient, whatever the sign of the linking number
    obtain ⟨P, hP⟩ : ∃ P, P * (ι 1 - 1) = ι l - 1 := by
      rcases le_total 0 l with h | h
      · exact ⟨∑ j ∈ Finset.range l.toNat, ι (0 + j), by
          rw [hgeom, zero_add, Int.toNat_of_nonneg h, hι0]⟩
      · exact ⟨-∑ j ∈ Finset.range (-l).toNat, ι (l + j), by
          rw [neg_mul, hgeom, Int.toNat_of_nonneg (neg_nonneg.2 h), add_neg_cancel, hι0, neg_sub]⟩
    refine ⟨P, hP, fun h => mul_right_cancel₀ hne ?_, fun h => mul_right_cancel₀ hne ?_,
      fun Δ Δ' hΔ hΔ' => ?_⟩
    · change P * (ι 1 - 1) = (∑ j ∈ Finset.range l.toNat, ι j) * (ι 1 - 1)
      have := hgeom 0 l.toNat
      simp only [zero_add] at this
      rw [this, hP, Int.toNat_of_nonneg h, hι0]
    · change P * (ι 1 - 1) = (-∑ j ∈ Finset.range (-l).toNat, ι (l + j)) * (ι 1 - 1)
      rw [neg_mul, hgeom, hP, Int.toNat_of_nonneg (neg_nonneg.2 h), add_neg_cancel, hι0, neg_sub]
    · have hred : Associated ((ι 1 - 1) * mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ)
          ((ι 1 - 1) * (P * Δ')) := by
        rw [← mul_assoc, mul_comm (ι 1 - 1) P, hP]
        exact associated_mapDomain_castSucc_of_eq_one
          (hΔ.isMultivariableAlexanderPolynomial le_rfl)
          (hΔ'.isMultivariableAlexanderPolynomial_of_pos one_pos)
      have hassoc := hred.of_mul_left (Associated.refl _) hne
      refine ⟨hassoc, fun h => ?_⟩
      rw [h, hι0, sub_self, mul_eq_zero, or_iff_left hne] at hP
      rw [hP, zero_mul] at hassoc
      exact (associated_zero_iff_eq_zero _).1 hassoc
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := torres_formula_proved hM o le_rfl L
    rw [show L.sublink Fin.castSuccEmb = L.component 0 from Link.ext fun i t => by
      rw [Subsingleton.elim i 0]; rfl] at h₄ h₅ h
    refine ⟨h₁ 0, h₂, h₃, h₄, h₅, fun l hl => ?_⟩
    have hl' : ∀ i : Fin 1, IsLinkingNumber o L i.castSucc (Fin.last 1) l := fun i => by
      rw [Subsingleton.elim i 0]
      exact hl
    have hne : (single 1 1 - 1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) ≠ 0 := sub_ne_zero.2 fun h =>
      one_ne_zero (congrFun (single_left_injective one_ne_zero h) (0 : Fin 1))
    obtain ⟨Δ₀, hΔ₀⟩ := h₂
    obtain ⟨Δ₀', hΔ₀'⟩ := h₄
    obtain ⟨P, hP, -⟩ := (h (fun _ => l) Δ₀ Δ₀' hl' hΔ₀ hΔ₀').1 rfl
    refine ⟨P, hP, fun Δ Δ' hΔ hΔ' => ?_⟩
    obtain ⟨P', hP', hΔP⟩ := (h (fun _ => l) Δ Δ' hl' hΔ hΔ').1 rfl
    rw [mul_right_cancel₀ hne (hP'.trans hP.symm)] at hΔP
    have h0 : (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) = fun s i => s i.castSucc :=
      funext₂ fun s i => congrArg s (by rw [Subsingleton.elim i 0]; rfl)
    rw [h0]
    exact hΔP

end Knot.Link
