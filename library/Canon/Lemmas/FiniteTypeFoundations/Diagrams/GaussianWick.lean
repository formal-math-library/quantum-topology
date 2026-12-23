import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingAssoc
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.WickTranslation

/-!
# Pairing with the exponential of a quadratic

Pairing with the exponential of the struts of a symmetric matrix glues the legs in pairs with the
entries as weights.

## Main definitions and results

* `DiagramSpace.quadStruts w`, `DiagramSpace.expQuad w M`: the struts and their exponential.
* `DiagramSpace.wick_pairing`: gluing commutes with the pairing.
* `DiagramSpace.pairing_expQuad`: the pairing with the exponential is the gluing.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C S T : Type}

/-- **A gluing of the colours of the second factor** can be done before the pairing. -/
theorem wick_pairing (B : Sym2 T → k) (x : DiagramSpace k (C ⊕ S))
    (y : DiagramSpace k (T ⊕ S)) :
    wick 0 B (pairing k C T S x y) =
      recolour k (Sum.elim id Empty.elim) (pairing k C Empty S x
        (recolour k Sum.inr (wick 0 B (recolour k Sum.swap y)))) := by
  rw [pairing_eq_wick, wick_wick_block, pairing_eq_wick, ← wick_recolour_left,
    map_mul (recolour k (Equiv.sumAssoc C T (S ⊕ S))), map_mul (recolour k (Sum.map _ id))]
  simp only [recolour_recolour_apply]
  rw [← wick_recolour_left, mul_comm (recolour k _ x) (wick 0 B _), ← wick_mul_inl,
    wick_wick_block, ← blockWeight_swap B (crossWeight k S), ← wick_recolour_right]
  simp only [map_mul, recolour_recolour_apply]
  rw [mul_comm]
  congr 3 <;>
    (refine congrArg (recolour k) (funext fun z => ?_); rcases z with z | z <;> rfl)

variable [Fintype S]

/-- The struts `∑ i j, w (i, j) • (i — j)` of a weight of the pairs of colours. -/
def quadStruts (w : Sym2 S → k) : DiagramSpace k S :=
  ∑ i, ∑ j, w s(i, j) • strut k i j

variable [Algebra ℚ k]

/-- The terms of degree less than `M` of the exponential of half the struts of a weight. -/
def expQuad (w : Sym2 S → k) (M : ℕ) : DiagramSpace k S :=
  ∑ i ∈ Finset.range M, algebraMap ℚ k (((2 ^ i * i.factorial : ℕ) : ℚ)⁻¹) • quadStruts w ^ i

omit [Algebra ℚ k] in
/-- The links from glued colours to copies of them are the struts of a shift. -/
theorem recolour_swap_linkStruts :
    recolour k Sum.swap (linkStruts k (id : S → S)) =
      shiftStruts (fun _ : S => (1 : k)) id id := by
  simp only [linkStruts, shiftStruts, map_sum, recolour_strut, one_smul, id]
  rfl

/-- The exponential of the links glued is the exponential of the quadratic. -/
theorem wick_expLinks (w : Sym2 S → k) (M : ℕ) :
    wick 0 w (recolour k Sum.swap (expLinks k (id : S → S) (2 * M))) = expQuad w M := by
  have hone : wick 0 w (1 : DiagramSpace k (S ⊕ S)) = 1 := by
    rw [wick_apply, one_def, glueExp_of_forall_eq_zero _ _ _ _ (fun l => l.elim0), ← one_def,
      map_one]
  have hpow : ∀ n, algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
      wick 0 w (shiftStruts (fun _ : S => (1 : k)) id id ^ n) =
      if Even n then algebraMap ℚ k (((2 ^ (n / 2) * (n / 2).factorial : ℕ) : ℚ)⁻¹) •
        quadStruts w ^ (n / 2) else 0 := by
    intro n
    have h := wick_pow_mul 0 w (fun _ : S => (1 : k)) id id n (1 : DiagramSpace k (S ⊕ S))
    rw [mul_one] at h
    rw [h]
    have hquad : shiftQuad w (fun _ : S => (1 : k)) id id = quadStruts w := by
      simp only [shiftQuad, quadStruts, one_mul, id]
    have hD : ∀ j, (⇑(shiftMove w (fun _ : S => (1 : k)) (id : S → S) (id : S → S)))^[j]
        (1 : DiagramSpace k (S ⊕ S)) = if j = 0 then 1 else 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, if_neg j.succ_ne_zero]
        split_ifs
        · exact Derivation.map_one_eq_zero _
        · exact map_zero _
    simp only [hD, hquad]
    split_ifs with he
    · obtain ⟨i, rfl⟩ := he
      rw [show (i + i) / 2 = i by omega, Finset.sum_eq_single i]
      · rw [if_pos (by omega), show i + i - 2 * i = 0 by omega, if_pos rfl, hone, mul_one,
          Nat.factorial_zero, mul_one]
      · intro j _ hj
        by_cases h : 2 * j ≤ i + i
        · rw [if_pos h, if_neg (by omega), map_zero, mul_zero, smul_zero]
        · rw [if_neg h]
      · intro hi
        exact absurd (Finset.mem_range.mpr (by omega)) hi
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨t, rfl⟩ := he
      by_cases h : 2 * j ≤ 2 * t + 1
      · rw [if_pos h, if_neg (by omega), map_zero, mul_zero, smul_zero]
      · rw [if_neg h]
  simp only [expLinks, map_sum, map_smul, map_pow, recolour_swap_linkStruts, hpow, expQuad]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => n / 2) (fun i => 2 * i) ?_ ?_ ?_ ?_ fun n _ => rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, even_two_mul i⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨t, rfl⟩ := hn.2
    omega
  · intro i _
    omega

/-- **The pairing with the exponential of a quadratic** glues the legs in pairs with its
weights. -/
theorem pairing_expQuad (w : Sym2 S → k) {K M : ℕ} (hM : K ≤ M) (x : DiagramSpace k (C ⊕ S)) :
    recolour k (Sum.elim id Empty.elim) (pairing k C Empty S (degreeTrunc k _ K x)
        (recolour k Sum.inr (expQuad w M))) =
      wick 0 w (degreeTrunc k _ K x) := by
  rw [← wick_expLinks, ← wick_pairing, pairing_expLinks _ (by omega), Sum.map_id_id, recolour_id_apply]

end DiagramSpace

end FiniteTypeFoundations

end
