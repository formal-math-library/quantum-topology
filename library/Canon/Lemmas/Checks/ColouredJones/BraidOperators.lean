import Canon.Lemmas.ColoredJones.BraidWord
import Canon.Lemmas.ColoredJones.LinkUniqueness

/-!
# The operators of coloured braids are determined by the generators

Garoufalidis and Lê attach to every braid `β` on `m` strands of colours `n₁, …, nₘ` an operator
`τ(β)` between tensor products of the modules `V(nᵢ)`.  It is the only one for which a generator
acts by the braiding operator `B₊` on two neighbouring strands, its inverse by `B₋`, and a product
of braids by the composite.  This file states these rules for functions of braids and shows that
the functions which satisfy them are those that are `ColoredJones.tau w` on the braid of every
word `w`.

## Main definitions

* `Checks.ColouredJones.IsBraidOperator F`: the rules, for the matrix entries `F β n a b`.

## Main results

* `Checks.ColouredJones.isBraidOperator_iff`: the rules hold exactly for the entries of `tau`.
* `Checks.ColouredJones.exists_isBraidOperator`: there are such operators.
-/

open LaurentPolynomial ColoredJones Braid BraidGroup

namespace Checks.ColouredJones

variable {m : ℕ}

/-- The colours at the end of the braid `β` whose strands carry the colours `n` at the start. -/
def endColours (β : BraidGroup m) (n : Fin m → ℕ) : Fin m → ℕ := n ∘ ⇑(toPerm m β)⁻¹

/-- The rules for the operators `τ(β)` of coloured braids.  `F β n a b` is the coefficient of the
basis vector `e_b` in the image of `e_a`, for labels `a` below the colours `n` at the start and `b`
below those at the end. -/
structure IsBraidOperator
    (F : BraidGroup m → (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ) : Prop where
  /-- The trivial braid acts by the identity. -/
  one (n a b : Fin m → ℕ) : a ∈ states n → b ∈ states n → F 1 n a b = if a = b then 1 else 0
  /-- The generator `σ i` acts by `B₊` on the strands `i` and `i + 1`. -/
  generator (i : Fin (m - 1)) (n a b : Fin m → ℕ) : a ∈ states n → b ∈ states (endColours (σ i) n) →
    F (σ i) n a b = if ∀ j, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j then
      crossingPlus (n (leftStrand i)) (n (rightStrand i)) (a (leftStrand i)) (a (rightStrand i))
        (b (leftStrand i)) (b (rightStrand i)) else 0
  /-- The inverse of `σ i` acts by `B₋` on the strands `i` and `i + 1`. -/
  inverse (i : Fin (m - 1)) (n a b : Fin m → ℕ) :
    a ∈ states n → b ∈ states (endColours (σ i)⁻¹ n) →
    F (σ i)⁻¹ n a b = if ∀ j, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j then
      crossingMinus (n (leftStrand i)) (n (rightStrand i)) (a (leftStrand i)) (a (rightStrand i))
        (b (leftStrand i)) (b (rightStrand i)) else 0
  /-- A product of braids acts by the composite, the second factor first. -/
  mul (β γ : BraidGroup m) (n a b : Fin m → ℕ) :
    a ∈ states n → b ∈ states (endColours (β * γ) n) →
    F (β * γ) n a b = ∑ c ∈ states (endColours γ n), F γ n a c * F β (endColours γ n) c b

/-- The colours at the end of the braid of a word are those at the end of the word. -/
theorem endColours_mk (w : List (Fin (m - 1) × Bool)) (n : Fin m → ℕ) :
    endColours (mk m (FreeGroup.mk w)) n = colourAfter w n :=
  (colourAfter_eq_comp_toPerm w n).symm

/-- The colours pass through the second factor of a product first. -/
theorem endColours_mul (β γ : BraidGroup m) (n : Fin m → ℕ) :
    endColours (β * γ) n = endColours β (endColours γ n) := by
  rw [endColours, map_mul, mul_inv_rev]
  rfl

/-- **The rules determine the operators**: the functions of braids that satisfy them are those
with the entries of `ColoredJones.tau` on every braid word. -/
theorem isBraidOperator_iff
    {F : BraidGroup m → (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ} :
    IsBraidOperator F ↔ ∀ (w : List (Fin (m - 1) × Bool)) (n a b : Fin m → ℕ),
      a ∈ states n → b ∈ states (colourAfter w n) →
        F (mk m (FreeGroup.mk w)) n a b = tau w n a b := by
  constructor
  · intro h w
    induction w with
    | nil => exact fun n a b ha hb => h.one n a b ha hb
    | cons g w ih =>
      intro n a b ha hb
      have hg : mk m (FreeGroup.mk (g :: w)) =
          mk m (FreeGroup.mk [g]) * mk m (FreeGroup.mk w) := by
        rw [← map_mul, FreeGroup.mul_mk]
        rfl
      rw [← endColours_mk, hg] at hb
      rw [hg, h.mul _ _ n a b ha hb, tau_cons, endColours_mk]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [ih n a c ha hc]
      rw [endColours_mul, endColours_mk w] at hb
      obtain ⟨i, _ | _⟩ := g
      · rw [← σ_inv_eq_mk_letter] at hb ⊢
        rw [h.inverse i _ c b hc hb]
        rfl
      · rw [← σ_eq_mk_letter] at hb ⊢
        rw [h.generator i _ c b hc hb]
        rfl
  · intro h
    refine ⟨fun n a b ha hb => h [] n a b ha hb, fun i n a b ha hb => ?_, fun i n a b ha hb => ?_,
      fun β γ n a b ha hb => ?_⟩
    · rw [σ_eq_mk_letter, endColours_mk] at hb
      rw [σ_eq_mk_letter, h _ n a b ha hb, tau_singleton _ n a b ha]
      rfl
    · rw [σ_inv_eq_mk_letter, endColours_mk] at hb
      rw [σ_inv_eq_mk_letter, h _ n a b ha hb, tau_singleton _ n a b ha]
      rfl
    · obtain ⟨u, rfl⟩ := mk_surjective m β
      obtain ⟨v, rfl⟩ := mk_surjective m γ
      obtain ⟨u, rfl⟩ := Quot.exists_rep u
      obtain ⟨v, rfl⟩ := Quot.exists_rep v
      change b ∈ states (endColours (mk m (FreeGroup.mk u) * mk m (FreeGroup.mk v)) n) at hb
      change F (mk m (FreeGroup.mk u) * mk m (FreeGroup.mk v)) n a b =
        ∑ c ∈ states (endColours (mk m (FreeGroup.mk v)) n), F (mk m (FreeGroup.mk v)) n a c *
          F (mk m (FreeGroup.mk u)) (endColours (mk m (FreeGroup.mk v)) n) c b
      rw [← map_mul, FreeGroup.mul_mk, endColours_mk] at hb
      rw [← map_mul, FreeGroup.mul_mk, h _ n a b ha hb, tau_append u v n a b hb, endColours_mk]
      rw [colourAfter_append] at hb
      exact Finset.sum_congr rfl fun c hc => by rw [h v n a c ha hc, h u _ c b hc hb]

/-- **The operators of coloured braids are well defined**: there are functions of braids that
satisfy the rules, although the rules speak of the factors of a product. -/
theorem exists_isBraidOperator (m : ℕ) :
    ∃ F : BraidGroup m → (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → LaurentPolynomial ℤ,
      IsBraidOperator F := by
  have hw : ∀ β : BraidGroup m, ∃ w : List (Fin (m - 1) × Bool), mk m (FreeGroup.mk w) = β := by
    intro β
    obtain ⟨u, rfl⟩ := mk_surjective m β
    obtain ⟨w, rfl⟩ := Quot.exists_rep u
    exact ⟨w, rfl⟩
  choose W hW using hw
  refine ⟨fun β => tau (W β), isBraidOperator_iff.2 fun w n a b ha hb => ?_⟩
  exact tau_congr (hW _) n a b ha (by rwa [colourAfter_congr (hW _)])

end Checks.ColouredJones
