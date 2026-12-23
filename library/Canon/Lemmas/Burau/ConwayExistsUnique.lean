import Canon.Lemmas.Braid.SkeinUniqueness
import Canon.Lemmas.Burau.ConwayFamily

/-!
# Conway's two properties on closed braids

Conway's polynomial is defined by two properties: it is `1` on the unknot, and it satisfies the
skein relation `C(L₊) - C(L₋) = z C(L₀)`.  On closed braids, an invariant of links with at least
one component is a function on the braids with at least one strand that is constant on the
classes of Markov equivalence, and the three links of a skein triple are the closures of
`α σᵢ γ`, `α σᵢ⁻¹ γ` and `α γ`.  The braid on no strand, whose closure is the empty link, enters
none of the two properties, and the functions here are not defined on it.

## Main statements

* `Braid.existsUnique_conwaySkein`: there is exactly one function with these properties.
* `Braid.existsUnique_skein_markovEquiv`: the same for a value `u` on the unknot and a factor
  `z ≠ 0` in the skein relation.  Existence comes from the Alexander polynomial of the Burau
  representation (`Burau.exists_conwayFamily`), uniqueness from
  `Braid.eq_of_skein_of_markovEquiv`.
* `Burau.eq_mul_comp_of_skein_of_markovEquiv`: the function in terms of the Alexander polynomial
  of the closed braid.
* `Burau.eq_of_skein_of_markovEquiv_of_aeval`: for Conway's two properties the function is the
  polynomial `C` with `C(T - T⁻¹) = Δ(T²)`, or `-T Δ(T²)` for an even number of components.
-/

open LaurentPolynomial
open Polynomial (aeval X)
open Braid.BraidGroup (σ)

namespace Braid

open BraidGroup

/-- The extension by zero, to the braids with any number of strands, of a function on the braids
with at least one strand: the braid on no strand gets the value `0`. -/
noncomputable def extendByZero {R : Type*} [Zero R]
    (F : (n : ℕ) → [NeZero n] → BraidGroup n → R) (x : Σ n, BraidGroup n) : R :=
  open Classical in if h : x.1 = 0 then 0 else @F x.1 ⟨h⟩ x.2

/-- On a braid with at least one strand the extension by zero is the function itself. -/
theorem extendByZero_mk {R : Type*} [Zero R] (F : (n : ℕ) → [NeZero n] → BraidGroup n → R)
    (n : ℕ) [NeZero n] (β : BraidGroup n) : extendByZero F ⟨n, β⟩ = F n β :=
  dif_neg (NeZero.ne n)

/-- The extension by zero of a function on the braids with at least one strand that is constant
on the classes of Markov equivalence is constant on the classes of Markov equivalence. -/
theorem extendByZero_markovEquiv {R : Type*} [Zero R]
    {F : (n : ℕ) → [NeZero n] → BraidGroup n → R}
    (hM : ∀ (k n : ℕ) [NeZero k] [NeZero n] (α : BraidGroup k) (γ : BraidGroup n),
      MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ)
    (x y : Σ n, BraidGroup n) (h : MarkovEquiv x y) : extendByZero F x = extendByZero F y := by
  obtain ⟨k, α⟩ := x
  obtain ⟨n, γ⟩ := y
  by_cases hk : k = 0
  · have hn : n = 0 := h.fst_eq_zero_iff.mp hk
    rw [extendByZero, extendByZero, dif_pos hk, dif_pos hn]
  · have hn : n ≠ 0 := fun hn => hk (h.fst_eq_zero_iff.mpr hn)
    have : NeZero k := ⟨hk⟩
    have : NeZero n := ⟨hn⟩
    rw [extendByZero_mk, extendByZero_mk]
    exact hM k n α γ h

/-- The extension by zero of a function on the braids with at least one strand that satisfies
the skein relation `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` satisfies it on the braids with any
number of strands: a braid group with a generator has at least two strands. -/
theorem extendByZero_skein {R : Type*} [Ring R] {z : R}
    {F : (n : ℕ) → [NeZero n] → BraidGroup n → R}
    (hS : ∀ (n : ℕ) [NeZero n] (α γ : BraidGroup n) (i : Fin (n - 1)),
      F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = z * F n (α * γ))
    (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)) :
    extendByZero F ⟨n, α * σ i * γ⟩ - extendByZero F ⟨n, α * (σ i)⁻¹ * γ⟩ =
      z * extendByZero F ⟨n, α * γ⟩ := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact i.elim0
  have : NeZero n := ⟨hn⟩
  rw [extendByZero_mk, extendByZero_mk, extendByZero_mk]
  exact hS n α γ i

/-- **Existence and uniqueness of a Markov invariant with a skein relation.**  For integer
polynomials `u` and `z ≠ 0` there is exactly one function `F` on the braids with at least one
strand, with values in the integer polynomials, that is constant on the classes of Markov
equivalence, is `u` at the braid on one strand and satisfies the skein relation
`F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)`.  For `u = 1` and `z` the variable this is Conway's
definition of the Conway polynomial, read on closed braids. -/
theorem existsUnique_skein_markovEquiv (u z : Polynomial ℤ) (hz : z ≠ 0) :
    ∃! F : (n : ℕ) → [NeZero n] → BraidGroup n → Polynomial ℤ,
      (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : BraidGroup k) (γ : BraidGroup n),
          MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ) ∧ F 1 1 = u ∧
        ∀ (n : ℕ) [NeZero n] (α γ : BraidGroup n) (i : Fin (n - 1)),
          F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = z * F n (α * γ) := by
  obtain ⟨c, -, hcM, -, hc1, hcS⟩ := Burau.exists_conwayFamily
  refine ⟨fun n _ β => u * (c ⟨n, β⟩).comp z, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k n _ _ α γ h
    dsimp only
    rw [hcM _ _ h]
  · dsimp only
    rw [hc1, Polynomial.one_comp, mul_one]
  · intro n _ α γ i
    dsimp only
    rw [← mul_sub, ← Polynomial.sub_comp, hcS, Polynomial.mul_comp, Polynomial.X_comp]
    ring
  · intro G hG
    funext n inst β
    have hn : n ≠ 0 := NeZero.ne n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h := eq_of_skein_of_markovEquiv (F := extendByZero G)
      (G := fun x => u * (c x).comp z) hz (extendByZero_markovEquiv hG.1)
      (fun x y hxy => by rw [hcM x y hxy]) (extendByZero_skein hG.2.2)
      (fun n α γ i => by
        rw [← mul_sub, ← Polynomial.sub_comp, hcS, Polynomial.mul_comp, Polynomial.X_comp]
        ring)
      (by rw [extendByZero_mk, hG.2.1, hc1, Polynomial.one_comp, mul_one]) k β
    rw [extendByZero_mk] at h
    exact h

/-- **Conway's polynomial exists and is unique**, on closed braids: there is exactly one
function `F` on the braids with at least one strand, with values in the integer polynomials in
`z`, that is constant on the classes of Markov equivalence, is `1` at the braid on one strand,
which closes to the unknot, and satisfies Conway's skein relation
`F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)`. -/
theorem existsUnique_conwaySkein :
    ∃! F : (n : ℕ) → [NeZero n] → BraidGroup n → Polynomial ℤ,
      (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : BraidGroup k) (γ : BraidGroup n),
          MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ) ∧ F 1 1 = 1 ∧
        ∀ (n : ℕ) [NeZero n] (α γ : BraidGroup n) (i : Fin (n - 1)),
          F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = X * F n (α * γ) :=
  existsUnique_skein_markovEquiv 1 X Polynomial.X_ne_zero

end Braid

namespace Burau

/-- A Markov invariant with a skein relation in terms of the Alexander polynomial: a function
`F` on braids that is constant on the classes of Markov equivalence, is `u` at the braid on one
strand and satisfies `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` with `z ≠ 0` takes at a braid `β` on
at least one strand the value `u * C(z)`, where `C` is the polynomial with
`C(T - T⁻¹) = Δ(T²)` or `-T Δ(T²)`, according to the parity of the number of strands minus one
minus the exponent sum, for the Alexander polynomial `Δ` of the closure of `β`. -/
theorem eq_mul_comp_of_skein_of_markovEquiv {u z : Polynomial ℤ} (hz : z ≠ 0)
    {F : (Σ n, Braid.BraidGroup n) → Polynomial ℤ}
    (hM : ∀ x y, Braid.MarkovEquiv x y → F x = F y) (h1 : F ⟨1, 1⟩ = u)
    (hS : ∀ (n : ℕ) (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
      F ⟨n, α * σ i * γ⟩ - F ⟨n, α * (σ i)⁻¹ * γ⟩ = z * F ⟨n, α * γ⟩)
    {n : ℕ} (β : Braid.BraidGroup (n + 1)) {C : Polynomial ℤ}
    (hC : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even ((((n + 1 - 1 : ℕ) : ℤ)) -
          Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    F ⟨n + 1, β⟩ = u * C.comp z := by
  obtain ⟨c, hc, hcM, -, hc1, hcS⟩ := exists_conwayFamily
  have hCc : c ⟨n + 1, β⟩ = C := aeval_T_sub_T_neg_injective ((hc (n + 1) β).trans hC.symm)
  rw [← hCc]
  refine Braid.eq_of_skein_of_markovEquiv (G := fun x => u * (c x).comp z) hz hM
    (fun x y hxy => by rw [hcM x y hxy]) hS (fun n α γ i => ?_) ?_ n β
  · rw [← mul_sub, ← Polynomial.sub_comp, hcS, Polynomial.mul_comp, Polynomial.X_comp]
    ring
  · rw [h1, hc1, Polynomial.one_comp, mul_one]

/-- Conway's two properties determine the Conway polynomial of a closed braid in terms of its
Alexander polynomial: a function `F` on the braids with at least one strand that is constant on
the classes of Markov equivalence, is `1` at the braid on one strand, and satisfies Conway's
skein relation `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` takes at a braid `β` on `m ≥ 1` strands with
exponent sum `e` the value `C` with `C(T - T⁻¹) = Δ(T²)` when `m - 1 - e` is even and
`C(T - T⁻¹) = -T Δ(T²)` when it is odd, where `Δ` is the Alexander polynomial of the closure
of `β`. -/
theorem eq_of_skein_of_markovEquiv_of_aeval
    {F : (n : ℕ) → [NeZero n] → Braid.BraidGroup n → Polynomial ℤ}
    (hM : ∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
      Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ)
    (h1 : F 1 1 = 1)
    (hS : ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
      F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = X * F n (α * γ))
    {m : ℕ} [NeZero m] {β : Braid.BraidGroup m} {C : Polynomial ℤ}
    (hC : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    F m β = C := by
  have hm : m ≠ 0 := NeZero.ne m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := eq_mul_comp_of_skein_of_markovEquiv (F := Braid.extendByZero F)
    Polynomial.X_ne_zero (Braid.extendByZero_markovEquiv hM)
    (by rw [Braid.extendByZero_mk, h1]) (Braid.extendByZero_skein hS) β hC
  rw [Braid.extendByZero_mk, one_mul, Polynomial.comp_X] at h
  exact h

end Burau
