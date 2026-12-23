/-
Closed subsets of a product of two Grassmannians are cut out by bihomogeneous polynomials.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Bihomogeneous equations

A Zariski closed subset of a product of two Grassmannians is the common zero set of bihomogeneous
polynomials in the two families of Plücker coordinates.  The vanishing of such a polynomial at a
point does not depend on the coframes.

## Main result

* `Checks.isZariskiClosedPair_iff_bihomogeneous`.
-/

open Module MvPolynomial Module.Grassmannian FurtherTheory

namespace Checks

section

variable {K σ τ : Type*} [Field K]

/-- The bidegrees of the variables: those of the first family have `(1, 0)`, those of the second
have `(0, 1)`. -/
def bidegree : σ ⊕ τ → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)

/-- A bihomogeneous polynomial has bihomogeneous values. -/
theorem isBihomogeneous_of_isWeightedHomogeneous {p : MvPolynomial (σ ⊕ τ) K} {N : ℕ × ℕ}
    (h : p.IsWeightedHomogeneous bidegree N) : IsBihomogeneous p N.1 N.2 := fun c d e => by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hN := h (mem_support_iff.1 hm)
  have hprod : ∏ i ∈ m.support, Sum.elim (fun _ : σ => c) (fun _ : τ => d) i ^ m i =
      c ^ N.1 * d ^ N.2 := by
    rw [← hN, Finsupp.weight_apply, Finsupp.sum, Prod.fst_sum, Prod.snd_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases i with i | i <;> simp [bidegree]
  rw [← hprod, mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rcases i with i | i <;> simp [biscale, mul_pow]

/-- A polynomial agrees with a bihomogeneous one where two given variables take the value `1`, and
the latter vanishes where one of them does. -/
theorem exists_isWeightedHomogeneous (s : σ) (t : τ) (p : MvPolynomial (σ ⊕ τ) K) :
    ∃ (q : MvPolynomial (σ ⊕ τ) K) (N : ℕ × ℕ), q.IsWeightedHomogeneous bidegree N ∧
      (∀ e, e (Sum.inl s) = 1 → e (Sum.inr t) = 1 → eval e q = eval e p) ∧
      ∀ e, e (Sum.inl s) = 0 ∨ e (Sum.inr t) = 0 → eval e q = 0 := by
  have hs' : (X (Sum.inl s) : MvPolynomial (σ ⊕ τ) K).IsWeightedHomogeneous bidegree (1, 0) :=
    isWeightedHomogeneous_X K _ _
  have ht' : (X (Sum.inr t) : MvPolynomial (σ ⊕ τ) K).IsWeightedHomogeneous bidegree (0, 1) :=
    isWeightedHomogeneous_X K _ _
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c * (X (Sum.inl s) * X (Sum.inr t)), _,
      (isWeightedHomogeneous_C _ c).mul (hs'.mul ht'), fun e hs ht => by simp [hs, ht],
      fun e he => ?_⟩
    rcases he with he | he <;> simp [he]
  | add p q hp hq =>
    obtain ⟨p', N, hp', hp1, hp0⟩ := hp
    obtain ⟨q', N', hq', hq1, hq0⟩ := hq
    refine ⟨p' * (X (Sum.inl s) ^ N'.1 * X (Sum.inr t) ^ N'.2) +
      q' * (X (Sum.inl s) ^ N.1 * X (Sum.inr t) ^ N.2), N + N', ?_, fun e hs ht => ?_,
      fun e he => ?_⟩
    · refine IsWeightedHomogeneous.add ?_ ?_
      · convert hp'.mul ((hs'.pow N'.1).mul (ht'.pow N'.2)) using 1
        simp
      · convert hq'.mul ((hs'.pow N.1).mul (ht'.pow N.2)) using 1
        simp [add_comm]
    · simp [hs, ht, hp1 e hs ht, hq1 e hs ht]
    · simp [hp0 e he, hq0 e he]
  | mul_X p i hp =>
    obtain ⟨p', N, hp', hp1, hp0⟩ := hp
    exact ⟨p' * X i, _, hp'.mul (isWeightedHomogeneous_X K _ i),
      fun e hs ht => by simp [hp1 e hs ht], fun e he => by simp [hp0 e he]⟩

end

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}

/-- The **bihomogeneous equations**: a subset of a product of two Grassmannians is closed exactly
when it is the common zero set of bihomogeneous polynomials in the Plücker coordinates, where it is
enough that a polynomial vanishes at one pair of coframes of a point. -/
theorem isZariskiClosedPair_iff_bihomogeneous {S : Set (Grassmannian K V a × Grassmannian K V b)} :
    IsZariskiClosedPair S ↔ ∃ P : Set (MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K),
      (∀ p ∈ P, ∃ N, p.IsWeightedHomogeneous bidegree N) ∧
      ∀ W, W ∈ S ↔ ∀ p ∈ P, ∃ φ ψ, W.1.IsCoframe φ ∧ W.2.IsCoframe ψ ∧
        eval (pairCoord φ ψ) p = 0 := by
  have hindep : ∀ {p : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K} {N : ℕ × ℕ}
      (_ : p.IsWeightedHomogeneous bidegree N) {W : Grassmannian K V a × Grassmannian K V b}
      {φ φ' : Fin a → Dual K V} {ψ ψ' : Fin b → Dual K V}, W.1.IsCoframe φ → W.2.IsCoframe ψ →
      W.1.IsCoframe φ' → W.2.IsCoframe ψ' → eval (pairCoord φ ψ) p = 0 →
      eval (pairCoord φ' ψ') p = 0 := by
    intro p N hp W φ φ' ψ ψ' hφ hψ hφ' hψ' h
    obtain ⟨c, d, -, -, hcd⟩ := exists_pairCoord_eq_biscale hφ hψ hφ' hψ'
    rw [hcd, isBihomogeneous_of_isWeightedHomogeneous hp, h, mul_zero]
  refine ⟨fun ⟨P, hP⟩ => ?_, fun ⟨P, hPh, hP⟩ => ⟨P, fun W φ ψ hφ hψ => (hP W).trans ?_⟩⟩
  · refine ⟨{q | (∃ N, q.IsWeightedHomogeneous bidegree N) ∧ ∀ W ∈ S, ∀ φ ψ, W.1.IsCoframe φ →
      W.2.IsCoframe ψ → eval (pairCoord φ ψ) q = 0}, fun q hq => hq.1, fun W => ⟨fun hW q hq => ?_,
      fun hW => ?_⟩⟩
    · obtain ⟨φ, hφ⟩ := exists_isCoframe W.1
      obtain ⟨ψ, hψ⟩ := exists_isCoframe W.2
      exact ⟨φ, ψ, hφ, hψ, hq.2 W hW φ ψ hφ hψ⟩
    · obtain ⟨φ₀, hφ₀⟩ := exists_isCoframe W.1
      obtain ⟨ψ₀, hψ₀⟩ := exists_isCoframe W.2
      obtain ⟨v, hv⟩ := hφ₀.exists_pluckerCoord_ne_zero
      obtain ⟨w, hw⟩ := hψ₀.exists_pluckerCoord_ne_zero
      obtain ⟨φ₁, hφ₁, hv₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hφ₀ hv
      obtain ⟨ψ₁, hψ₁, hw₁, -⟩ := exists_isCoframe_pluckerCoord_eq_one hψ₀ hw
      refine (hP W φ₁ ψ₁ hφ₁ hψ₁).2 fun p hp => ?_
      obtain ⟨q, N, hq, hq1, hq0⟩ := exists_isWeightedHomogeneous v w p
      obtain ⟨φ, ψ, hφ, hψ, h⟩ := hW q ⟨⟨N, hq⟩, fun U hU φ ψ hφ hψ =>
        eval_pairCoord_eq_zero_of_normalised (isBihomogeneous_of_isWeightedHomogeneous hq) hq0
          (fun φ' ψ' hφ' hψ' hv' hw' =>
            (hq1 _ hv' hw').trans ((hP U φ' ψ' hφ' hψ').1 hU p hp)) hφ hψ⟩
      exact (hq1 _ hv₁ hw₁).symm.trans (hindep hq hφ hψ hφ₁ hψ₁ h)
  · refine forall₂_congr fun p hp => ⟨fun ⟨φ', ψ', hφ', hψ', h⟩ => ?_, fun h => ⟨φ, ψ, hφ, hψ, h⟩⟩
    obtain ⟨N, hN⟩ := hPh p hp
    exact hindep hN hφ' hψ' hφ hψ h

end Checks
