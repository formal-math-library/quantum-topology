import Canon.Bridge.Proofs.Export.Invariant.EvenColourSum
import Canon.Export.Invariant.EvenKirbyColourSum.Statements
import Canon.Lemmas.LinkPoly.MultiBracket

/-!
# Even colours on a closed braid: proof
-/

open scoped LaurentPolynomial

namespace Export

/-- The quantum dimensions are the brackets of the unknot, the index being even, so both sides are
the sum of coloured brackets of the closure diagram.

Route: the even colours of Blanchet-Habegger-Masbaum-Vogel and Kirby-Melvin;
`Export.sum_unknot_mul_quantumTraceB` carries over the older sum of coloured traces of an
ascending word, and evaluation at `s` commutes with the multi-bracket. No departure. -/
theorem sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket_proved (k : ℕ) (_hk : Odd k) (n : ℕ)
    (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool))
    (htouched : ∀ p : Fin n, ∃ a ∈ w, p.val = a.1.val ∨ p.val = a.1.val + 1)
    (hasc : ∀ u x v, w = u ++ x :: v → x.1.val = 0 ∨ ∃ y ∈ u, x.1.val ≤ y.1.val + 1)
    (J : Type) [Fintype J] [DecidableEq J] (component : Fin n → J)
    (hsurj : Function.Surjective component)
    (hcomp : ∀ p q, component p = component q ↔
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle p q)
    (s ζ : ℂˣ) (hs : s ^ 2 = ζ) :
    ∑ b : J → Fin (k / 2 + 1),
        (∏ j, (Polynomial.Chebyshev.S ℂ (2 * ((b j : ℕ) : ℤ))).eval
          ((ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ))) *
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
            (ColoredJones.quantumTraceB w fun p => 2 * (b (component p) : ℕ) + 1) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s
        (LinkPoly.multiBracket (Braid.closureDiagram w)
          fun _ => evenKirbyColouring (k + 2)) := by
  subst hs
  have hw : ∀ p, Canon.BraidWord.IsTouched w p := fun p => by
    obtain ⟨g, hg, h⟩ := htouched p
    obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hg
    exact ⟨c, h.imp Fin.ext Fin.ext⟩
  have hpar (x : ℂ) (n : ℕ) : (Polynomial.Chebyshev.S ℂ (n : ℤ)).eval (-x) =
      (-1) ^ n * (Polynomial.Chebyshev.S ℂ (n : ℤ)).eval x := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih₀ ih₁ =>
      push_cast at ih₁ ⊢
      simp only [add_assoc, one_add_one_eq_two, Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_X, ih₀, ih₁]
      ring
  have heven (i : ℕ) : (Polynomial.Chebyshev.S ℂ (2 * (i : ℤ))).eval
      (((s ^ 2 : ℂˣ) : ℂ) + (((s ^ 2)⁻¹ : ℂˣ) : ℂ)) =
      (Polynomial.Chebyshev.S ℂ (2 * (i : ℤ))).eval
        (-((s ^ 2 : ℂˣ) : ℂ) - ((s ^ 2)⁻¹ : ℂˣ)) := by
    rw [← neg_add', show (2 * (i : ℤ)) = ((2 * i : ℕ) : ℤ) by push_cast; rfl, hpar]
    simp [pow_mul]
  simp only [heven]
  rw [sum_unknot_mul_quantumTraceB w hn hw hasc hsurj
    (fun p q => by rw [hcomp, toPerm_ofWord_eq_toPerm_mk]) s _, LinkPoly.eval₂_multiBracket]
  congr 1
  funext _
  rw [evenKirbyColouring, show (k + 2 - 1) / 2 = k / 2 + 1 by
    rcases _hk with ⟨m, rfl⟩; omega, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.Chebyshev.map_S, Nat.cast_mul]
  congr 2
  conv_rhs => rw [← Polynomial.eval_map_apply, Polynomial.Chebyshev.map_S]
  simp [LaurentPolynomial.eval₂_T]

end Export
