import Canon.Alexander.ConwayPolynomial
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Braid.SkeinResolution
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.Burau.Markov
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Burau.Skein
import Canon.Lemmas.Burau.Symmetry
import Canon.Lemmas.Burau.Values
import Canon.Lemmas.LaurentPolynomial.ConwayVariable
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.LinkPoly.Conway
import Mathlib.Tactic

/-!
# Tests for the Conway polynomial of a closed braid

* Conway's two properties and the invariance under Markov equivalence hold for
  `Burau.conwayPolynomial`, and every function on the braids with at least one strand that has
  these properties is `Burau.conwayPolynomial`.  A function on the braids with any number of
  strands that has them agrees with it on the braids with at least one strand, and may take any
  value on the braid on no strand: the two properties give the empty link no value.
* The relation with the Alexander polynomial of the Burau representation: for every braid
  `C(T - T⁻¹) = Δ(T²)`, or `-T Δ(T²)` for an even number of components, and a polynomial with
  this property is the Conway polynomial.
* For a braid whose closure is a knot, `Δ(x) = C(x^{1/2} - x^{-1/2})`, the constant term of `C`
  is `1` and `C` is even.
* Values: the unknot (on one and on two strands), the trefoil, the figure-eight knot, the knot
  `5₁`, the two Hopf links, the torus link of type `(2, 4)` and the unlink of two components.
* Conway's skein relation `C(α σᵢ γ) - C(α σᵢ⁻¹ γ) = z C(α γ)` on computed values; along the
  torus links of type `(2, k)` it gives the knot `7₁` of the source's table.
* The closure of the inverse braid, the mirror image with the orientation reversed, has the
  Conway polynomial `C(-z)`, which is `C(z)` for a knot; the mirror image of the trefoil is
  computed by the skein relation.
* The Conway polynomial does not change under conjugation and stabilisation of the braid.
* A braid with an added strand that crosses nothing closes to a split link and has the value
  `0`. The torus link of type `(2, 4)`, its mirror image and the two links obtained from them
  by reversing one component have the four values of the source; reversing all components,
  which reads the braid word backwards, changes nothing.
* The skein relation at `d` marked crossings: the alternating sum over the resolutions of a
  singular braid with `d` double points is `z^d` times the Conway polynomial of the smoothed
  braid, so the coefficient of `zⁿ` is an invariant of order at most `n` in the sense of
  Vassiliev.
* For the trefoil and the figure-eight knot the value is the one that the state sum
  `LinkPoly.conway` gives on the standard diagram of the knot.
-/

namespace Burau

open LaurentPolynomial
open Polynomial (aeval X)
open Braid.BraidGroup (σ inclSucc toPerm exponentSum)

/-! ### Conway's two properties -/

/-- The Conway polynomial has the properties by which it is defined: it takes the same value on
Markov equivalent braids with at least one strand, it is `1` on the braid on one strand, and it
satisfies Conway's skein relation. -/
theorem conwayPolynomial_markovEquiv_and_unknot_and_skein :
    (∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
        Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → conwayPolynomial α = conwayPolynomial γ) ∧
      conwayPolynomial (1 : Braid.BraidGroup 1) = 1 ∧
      ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
        conwayPolynomial (α * σ i * γ) - conwayPolynomial (α * (σ i)⁻¹ * γ) =
          X * conwayPolynomial (α * γ) :=
  Braid.existsUnique_conwaySkein.choose_spec.1

/-- The choice in the definition is harmless: a function on the braids with at least one strand
that is constant on the classes of Markov equivalence, is `1` on the braid on one strand, and
satisfies Conway's skein relation is the Conway polynomial. -/
theorem eq_conwayPolynomial_of_skein
    {F : (n : ℕ) → [NeZero n] → Braid.BraidGroup n → Polynomial ℤ}
    (hM : ∀ (k n : ℕ) [NeZero k] [NeZero n] (α : Braid.BraidGroup k) (γ : Braid.BraidGroup n),
      Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩ → F k α = F n γ)
    (h1 : F 1 1 = 1)
    (hS : ∀ (n : ℕ) [NeZero n] (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
      F n (α * σ i * γ) - F n (α * (σ i)⁻¹ * γ) = X * F n (α * γ))
    {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) : F m β = conwayPolynomial β :=
  congrFun (congrFun (congrFun
    (Braid.existsUnique_conwaySkein.choose_spec.2 F ⟨hM, h1, hS⟩) m) inferInstance) β

/-- The same for an invariant of all links, the empty link among them: a function on the braids
with any number of strands that is constant on the classes of Markov equivalence, is `1` on the
braid on one strand and satisfies Conway's skein relation is the Conway polynomial on every
braid with at least one strand, whatever its value on the braid on no strand. -/
theorem eq_conwayPolynomial_of_skein_of_pos {F : (Σ n, Braid.BraidGroup n) → Polynomial ℤ}
    (hM : ∀ x y, Braid.MarkovEquiv x y → F x = F y) (h1 : F ⟨1, 1⟩ = 1)
    (hS : ∀ (n : ℕ) (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
      F ⟨n, α * σ i * γ⟩ - F ⟨n, α * (σ i)⁻¹ * γ⟩ = X * F ⟨n, α * γ⟩)
    {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) : F ⟨m, β⟩ = conwayPolynomial β :=
  eq_conwayPolynomial_of_skein (F := fun n _ γ => F ⟨n, γ⟩) (fun _ _ _ _ _ _ h => hM _ _ h) h1
    (fun n _ α γ i => hS n α γ i) β

/-- The two properties give the empty link no value: for every polynomial `p` there is a
function on the braids with any number of strands that is constant on the classes of Markov
equivalence, is `1` on the braid on one strand, satisfies Conway's skein relation, and takes the
value `p` on the braid on no strand, whose closure is the empty link.  This is why the Conway
polynomial is defined on the braids with at least one strand only. -/
theorem exists_skein_markovEquiv_apply_zero_eq (p : Polynomial ℤ) :
    ∃ F : (Σ n, Braid.BraidGroup n) → Polynomial ℤ,
      (∀ x y, Braid.MarkovEquiv x y → F x = F y) ∧ F ⟨1, 1⟩ = 1 ∧
        (∀ (n : ℕ) (α γ : Braid.BraidGroup n) (i : Fin (n - 1)),
          F ⟨n, α * σ i * γ⟩ - F ⟨n, α * (σ i)⁻¹ * γ⟩ = X * F ⟨n, α * γ⟩) ∧
        F ⟨0, 1⟩ = p := by
  obtain ⟨hM, h1, hS⟩ := conwayPolynomial_markovEquiv_and_unknot_and_skein
  classical
  refine ⟨fun x => if h : x.1 = 0 then p else @conwayPolynomial x.1 ⟨h⟩ x.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, α⟩ ⟨n, γ⟩ h
    dsimp only
    by_cases hk : k = 0
    · have hn : n = 0 := h.fst_eq_zero_iff.mp hk
      rw [dif_pos hk, dif_pos hn]
    · have hn : n ≠ 0 := fun hn => hk (h.fst_eq_zero_iff.mpr hn)
      rw [dif_neg hk, dif_neg hn]
      exact @hM k n ⟨hk⟩ ⟨hn⟩ α γ h
  · dsimp only
    rw [dif_neg one_ne_zero]
    exact h1
  · intro n α γ i
    have hn : n ≠ 0 := by
      rintro rfl
      exact i.elim0
    dsimp only
    rw [dif_neg hn, dif_neg hn, dif_neg hn]
    exact @hS n ⟨hn⟩ α γ i
  · exact dif_pos rfl

/-! ### The Alexander polynomial -/

/-- Two polynomials with the same value at `T - T⁻¹` are equal, so a polynomial `C` is
determined by the Laurent polynomial `C(x^{1/2} - x^{-1/2})`. -/
theorem conwayPolynomial_condition_unique {C₁ C₂ : Polynomial ℤ}
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C₁ =
      aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C₂) : C₁ = C₂ :=
  aeval_T_sub_T_neg_injective h

/-- The Conway polynomial from the Alexander polynomial `Δ` of the Burau representation: a
polynomial `C` with `C(T - T⁻¹) = Δ(T²)`, or with `C(T - T⁻¹) = -T Δ(T²)` when `m - 1 - e` is
odd, for a braid on `m` strands with exponent sum `e`, is the Conway polynomial of the closure
of the braid. -/
theorem conwayPolynomial_eq_of_condition {m : ℕ} [NeZero m] {β : Braid.BraidGroup m}
    {C : Polynomial ℤ}
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C := by
  obtain ⟨hM, h1, hS⟩ := conwayPolynomial_markovEquiv_and_unknot_and_skein
  exact eq_of_skein_of_markovEquiv_of_aeval (F := fun _ _ γ => conwayPolynomial γ) hM h1 hS h

/-- When `m - 1 - e` is even, a polynomial `C` with `C(T - T⁻¹) = Δ(T²)` is the Conway
polynomial. -/
theorem conwayPolynomial_eq_of_even_of_aeval_eq {m : ℕ} [NeZero m] {β : Braid.BraidGroup m}
    {C : Polynomial ℤ}
    (he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)))
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C :=
  conwayPolynomial_eq_of_condition (by rw [if_pos he, one_mul, h])

/-- When `m - 1 - e` is odd, a polynomial `C` with `C(T - T⁻¹) = -T Δ(T²)` is the Conway
polynomial. -/
theorem conwayPolynomial_eq_of_not_even_of_aeval_eq {m : ℕ} [NeZero m]
    {β : Braid.BraidGroup m}
    {C : Polynomial ℤ}
    (he : ¬ Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)))
    (h : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      -T 1 * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β)) :
    conwayPolynomial β = C :=
  conwayPolynomial_eq_of_condition (by rw [if_neg he, h])

/-! ### Knots -/

/-- For a braid on `m` strands whose permutation is one cycle through all strands, so that its
closure is a knot, `m - 1` has the parity of the exponent sum. -/
theorem even_pred_sub_exponentSum_of_isCycleOn {m : ℕ} (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) :
    Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β 1]
    simp
  obtain ⟨g, rfl⟩ := Braid.BraidGroup.mk_surjective m β
  obtain ⟨w, rfl⟩ : ∃ w : List (Fin (m - 1) × Bool), FreeGroup.mk w = g := Quot.exists_rep g
  have hw : (Braid.strandPerm w).IsCycleOn Set.univ := by
    rw [Braid.strandPerm_eq_toPerm_inv]
    exact h.inv
  have h2 := ColoredJones.even_of_isCycleOn hm w hw
  rw [toAdd_exponentSum_mk_eq_wordExponent, Nat.cast_pred hm]
  exact h2

/-- The relation of the source between the Conway polynomial `C` and the Alexander polynomial
`Δ` of a knot: for a braid whose permutation is one cycle through all strands,
`C(T - T⁻¹) = Δ(T²)`, that is `Δ(x) = C(x^{1/2} - x^{-1/2})`. -/
theorem aeval_conwayPolynomial_of_isCycleOn {m : ℕ} [NeZero m] (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) :
    aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (conwayPolynomial β) =
      AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  have he := even_pred_sub_exponentSum_of_isCycleOn β h
  obtain ⟨C, hC⟩ := exists_aeval_eq_mapDomain_of_invert_eq (invert_alexander β he)
  rw [conwayPolynomial_eq_of_even_of_aeval_eq he hC, hC]

/-- The value at `T = 1` is not changed by doubling all exponents. -/
theorem eval₂_one_mapDomain_two_mul_eq (p : LaurentPolynomial ℤ) :
    eval₂ (RingHom.id ℤ) 1 (AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) p) =
      eval₂ (RingHom.id ℤ) 1 p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hp, hq]
  | C_mul_T n a => rw [mapDomain_two_mul_C_mul_T]; simp

/-- The Conway polynomial of a knot has constant term `1`: for a braid whose permutation is
one cycle through all strands, `C(0) = Δ(1) = 1`. -/
theorem coeff_zero_conwayPolynomial_of_isCycleOn {m : ℕ} [NeZero m] (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) : (conwayPolynomial β).coeff 0 = 1 := by
  have hC := congrArg (eval₂ (RingHom.id ℤ) 1) (aeval_conwayPolynomial_of_isCycleOn β h)
  rw [eval₂_one_mapDomain_two_mul_eq, eval₂_one_alexander_of_isCycleOn β h] at hC
  rw [← hC, Polynomial.aeval_def, Polynomial.hom_eval₂, map_sub, eval₂_T, eval₂_T]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_at_zero]

/-- The Conway polynomial of a knot is even: for a braid whose permutation is one cycle
through all strands it is unchanged by `z ↦ -z`. -/
theorem conwayPolynomial_comp_neg_X_of_isCycleOn {m : ℕ} [NeZero m] (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) :
    (conwayPolynomial β).comp (-X) = conwayPolynomial β := by
  have he := even_pred_sub_exponentSum_of_isCycleOn β h
  have hC := aeval_conwayPolynomial_of_isCycleOn β h
  apply conwayPolynomial_condition_unique
  have hz : -(T 1 - T (-1) : LaurentPolynomial ℤ) = invert (T 1 - T (-1)) := by simp
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, hz, Polynomial.aeval_algHom_apply, hC,
    invert_mapDomain_two_mul, invert_alexander β he]

/-! ### Values -/

/-- The Alexander polynomial of the closure of `σ 0 ^ k` on two strands, the torus link of type
`(2, k)`, before the simplification of the power of `t`. -/
theorem alexander_two_σ_pow_eq (k : ℕ) :
    alexander ((σ 0 : Braid.BraidGroup 2) ^ k) =
      T ((1 - (k : ℤ)) / 2) * ∑ j ∈ Finset.range k, (-T 1) ^ j := by
  rw [alexander_eq, alex_two_σ_pow, Braid.BraidGroup.toAdd_exponentSum_σ_pow, tUnit_val,
    Units.val_one, mul_one]
  rfl

/-- The unknot as the closure of the braid on one strand: the Conway polynomial is `1`. -/
theorem conwayPolynomial_unknot : conwayPolynomial (1 : Braid.BraidGroup 1) = 1 := by
  have h : alexander (1 : Braid.BraidGroup 1) = 1 := by
    rw [alexander_eq, alex_one_strand, map_one]
    simp
  apply conwayPolynomial_eq_of_even_of_aeval_eq
  · rw [map_one]; simp
  · rw [h, map_one, ← mapDomainRingHom_mulLeft_two_apply, map_one]

/-- The unknot as the closure of the generator on two strands: the Conway polynomial is
`1`. -/
theorem conwayPolynomial_σ_two : conwayPolynomial (σ 0 : Braid.BraidGroup 2) = 1 := by
  have h : alexander (σ 0 : Braid.BraidGroup 2) = 1 := by
    have h1 := alexander_two_σ_pow_eq 1
    rw [pow_one] at h1
    rw [h1]
    simp
  apply conwayPolynomial_eq_of_even_of_aeval_eq
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ]; decide
  · rw [h, map_one, ← mapDomainRingHom_mulLeft_two_apply, map_one]

/-- The trefoil as the closure of the braid `σ 0 ^ 3` on two strands: the Conway polynomial is
`1 + z²`. -/
theorem conwayPolynomial_trefoil :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) = 1 + X ^ 2 := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; exact T_zero
  have h3 : (T 1 * T 1 : LaurentPolynomial ℤ) = T 2 := by rw [← T_add]; rfl
  have h4 : (T (-1) * T (-1) : LaurentPolynomial ℤ) = T (-2) := by rw [← T_add]; rfl
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 3) = T 1 + T (-1) - 1 := by
    rw [alexander_two_σ_pow_eq]
    rw [show ((1 : ℤ) - ((3 : ℕ) : ℤ)) / 2 = -1 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (T 1 - 1 : LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (T 1 + T (-1) - 1 : LaurentPolynomial ℤ) = T 2 + T (-2) - 1 := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_add, map_one,
      mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_T, mapDomain_two_mul_T]
    rfl
  apply conwayPolynomial_eq_of_even_of_aeval_eq
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · rw [h, hd]
    simp only [map_add, map_one, map_pow, Polynomial.aeval_X]
    linear_combination h3 + h4 - 2 * h1

/-- The knot `5₁` as the closure of the braid `σ 0 ^ 5` on two strands: the Conway polynomial
is `1 + 3z² + z⁴`. -/
theorem conwayPolynomial_cinquefoil :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 5) = 1 + 3 * X ^ 2 + X ^ 4 := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have e2 : (T 2 : LaurentPolynomial ℤ) = T 1 ^ 2 := by rw [T_pow]; rfl
  have e3 : (T (-2) : LaurentPolynomial ℤ) = T (-1) ^ 2 := by rw [T_pow]; rfl
  have e4 : (T 4 : LaurentPolynomial ℤ) = T 1 ^ 4 := by rw [T_pow]; rfl
  have e5 : (T (-4) : LaurentPolynomial ℤ) = T (-1) ^ 4 := by rw [T_pow]; rfl
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 5) = T 2 - T 1 + 1 - T (-1) + T (-2) := by
    rw [alexander_two_σ_pow_eq]
    rw [show ((1 : ℤ) - ((5 : ℕ) : ℤ)) / 2 = -2 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [e2, e3]
    linear_combination (-T (-1) + (T 1 * T (-1) + 1) - T 1 * (T 1 * T (-1) + 1) +
      T 1 ^ 2 * (T 1 * T (-1) + 1) : LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (T 2 - T 1 + 1 - T (-1) + T (-2) : LaurentPolynomial ℤ) =
      T 4 - T 2 + 1 - T (-2) + T (-4) := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_add, map_sub, map_add, map_sub, map_one]
    simp only [mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rfl
  apply conwayPolynomial_eq_of_even_of_aeval_eq
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · rw [h, hd]
    simp only [map_add, map_mul, map_one, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [e2, e3, e4, e5]
    linear_combination (-4 * T 1 ^ 2 - 4 * T (-1) ^ 2 + 6 * T 1 * T (-1)) * h1

/-- The figure-eight knot as the closure of the braid `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹` on three
strands: the Conway polynomial is `1 - z²`. -/
theorem conwayPolynomial_figureEight :
    conwayPolynomial (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) = 1 - X ^ 2 := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have h3 : (T 1 * T 1 : LaurentPolynomial ℤ) = T 2 := by rw [← T_add]; rfl
  have h4 : (T (-1) * T (-1) : LaurentPolynomial ℤ) = T (-2) := by rw [← T_add]; rfl
  have he : Multiplicative.toAdd (exponentSum 3
      (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3)) = 0 := by
    simp only [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ,
      Braid.BraidGroup.toAdd_exponentSum_σ_inv]
    norm_num
  have h : alexander (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) =
      3 - T 1 - T (-1) := by
    rw [alexander_eq, alex_figureEight, tUnit_inv_val, he]
    rw [show (((3 - 1 : ℕ) : ℤ) - 0) / 2 = 1 from by norm_num]
    linear_combination (3 - T (-1) : LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (3 - T 1 - T (-1) : LaurentPolynomial ℤ) = 3 - T 2 - T (-2) := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_sub, map_ofNat,
      mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply,
      mapDomain_two_mul_T, mapDomain_two_mul_T]
    rfl
  apply conwayPolynomial_eq_of_even_of_aeval_eq
  · rw [he]; decide
  · rw [h, hd]
    simp only [map_sub, map_one, map_pow, Polynomial.aeval_X]
    linear_combination (-1 : LaurentPolynomial ℤ) * h3 - h4 + 2 * h1

/-- The positive Hopf link as the closure of the braid `σ 0 ^ 2` on two strands, a link of two
components: `m - 1 - e` is odd, the Alexander polynomial of the braid is `t⁻¹ - 1`, and the
Conway polynomial is `z`. -/
theorem conwayPolynomial_hopf : conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 2) = X := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; exact T_zero
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 2) = T (-1) - 1 := by
    rw [alexander_two_σ_pow_eq]
    rw [show ((1 : ℤ) - ((2 : ℕ) : ℤ)) / 2 = -1 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (-1 : LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (T (-1) - 1 : LaurentPolynomial ℤ) = T (-2) - 1 := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_one,
      mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rfl
  have h5 : (T 1 * T (-2) : LaurentPolynomial ℤ) = T (-1) := by rw [← T_add]; rfl
  apply conwayPolynomial_eq_of_not_even_of_aeval_eq
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · rw [h, hd, Polynomial.aeval_X]
    linear_combination h5

/-- The Alexander determinant of the braid `(σ 0)⁻¹ * (σ 0)⁻¹` on two strands. -/
theorem alex_two_σ_inv_mul_σ_inv :
    alex (tUnit : (LaurentPolynomial ℤ)ˣ) 1 ((σ 0)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 2) =
      T (-1) - T (-2) := by
  have h2 : (T (-1) * T (-1) : LaurentPolynomial ℤ) = T (-2) := by rw [← T_add]; rfl
  rw [alex_succ, map_mul, map_inv, rep_σ, Units.val_mul, gen_inv_two, tUnit_inv_val, inv_one,
    Units.val_one]
  simp [Matrix.det_unique]
  linear_combination -h2

/-- The negative Hopf link as the closure of the braid `(σ 0)⁻¹ * (σ 0)⁻¹` on two strands, the
mirror image of the positive Hopf link: the Conway polynomial is `-z`. -/
theorem conwayPolynomial_hopf_neg :
    conwayPolynomial ((σ 0)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 2) = -X := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have h2 : (T 1 * T (-2) : LaurentPolynomial ℤ) = T (-1) := by rw [← T_add]; rfl
  have he : Multiplicative.toAdd (exponentSum 2
      ((σ 0)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 2)) = -2 := by
    simp only [Braid.BraidGroup.toAdd_exponentSum_mul, Braid.BraidGroup.toAdd_exponentSum_σ_inv]
    norm_num
  have h : alexander ((σ 0)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 2) = 1 - T (-1) := by
    rw [alexander_eq, alex_two_σ_inv_mul_σ_inv, he]
    rw [show (((2 - 1 : ℕ) : ℤ) - -2) / 2 = 1 from by norm_num]
    linear_combination h1 - h2
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (1 - T (-1) : LaurentPolynomial ℤ) = 1 - T (-2) := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_one,
      mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rfl
  apply conwayPolynomial_eq_of_not_even_of_aeval_eq
  · rw [he]; decide
  · rw [h, hd, map_neg, Polynomial.aeval_X]
    linear_combination -h2

/-- The torus link of type `(2, 4)` as the closure of the braid `σ 0 ^ 4` on two strands, a
link of two components: the Conway polynomial is `2z + z³`. -/
theorem conwayPolynomial_torus_two_four :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 4) = 2 * X + X ^ 3 := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; exact T_zero
  have e2 : (T (-2) : LaurentPolynomial ℤ) = T (-1) ^ 2 := by rw [T_pow]; rfl
  have e3 : (T (-4) : LaurentPolynomial ℤ) = T (-1) ^ 4 := by rw [T_pow]; rfl
  have e4 : (T 2 : LaurentPolynomial ℤ) = T 1 ^ 2 := by rw [T_pow]; rfl
  have h : alexander ((σ 0 : Braid.BraidGroup 2) ^ 4) = T (-2) - T (-1) + 1 - T 1 := by
    rw [alexander_two_σ_pow_eq]
    rw [show ((1 : ℤ) - ((4 : ℕ) : ℤ)) / 2 = -2 from by norm_num]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [e2]
    linear_combination (-T (-1) + (T 1 * T (-1) + 1) - T 1 * (T 1 * T (-1) + 1) :
      LaurentPolynomial ℤ) * h1
  have hd : AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k)
      (T (-2) - T (-1) + 1 - T 1 : LaurentPolynomial ℤ) = T (-4) - T (-2) + 1 - T 2 := by
    rw [← mapDomainRingHom_mulLeft_two_apply, map_sub, map_add, map_sub, map_one]
    simp only [mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rfl
  apply conwayPolynomial_eq_of_not_even_of_aeval_eq
  · rw [Braid.BraidGroup.toAdd_exponentSum_σ_pow]; decide
  · rw [h, hd]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
    rw [e2, e3, e4]
    linear_combination (-3 * T 1 + 2 * T (-1) + T (-1) ^ 3 : LaurentPolynomial ℤ) * h1

/-- The unlink of two components as the closure of the trivial braid on two strands, a split
link: the Alexander polynomial vanishes and the Conway polynomial is `0`. -/
theorem conwayPolynomial_unlink : conwayPolynomial (1 : Braid.BraidGroup 2) = 0 := by
  have h : alexander (1 : Braid.BraidGroup 2) = 0 := by
    have h1 := alexander_two_σ_pow_eq 0
    rw [pow_zero] at h1
    rw [h1]
    simp
  apply conwayPolynomial_eq_of_not_even_of_aeval_eq
  · rw [map_one]; decide
  · rw [h, map_zero, AddMonoidAlgebra.mapDomain_zero, mul_zero]

/-- The Conway polynomial tells the trefoil from the unknot and from the figure-eight knot. -/
theorem conwayPolynomial_trefoil_ne :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) ≠ conwayPolynomial (1 : Braid.BraidGroup 1) ∧
      conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) ≠
        conwayPolynomial (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) := by
  rw [conwayPolynomial_trefoil, conwayPolynomial_unknot, conwayPolynomial_figureEight]
  constructor
  · intro h
    have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 2) h
    simp [Polynomial.coeff_one] at h2
  · intro h
    have h2 := congrArg (fun p : Polynomial ℤ => p.coeff 2) h
    simp [Polynomial.coeff_one] at h2

/-! ### Every braid: the Alexander polynomial, and Conway's skein relation -/

/-- The relation between the Conway polynomial `C` and the Alexander polynomial `Δ` of the
Burau representation, for the closure of every braid: `C(T - T⁻¹) = Δ(T²)` when `m - 1 - e` is
even and `C(T - T⁻¹) = -T Δ(T²)` when it is odd, that is, for an even number of components. -/
theorem aeval_conwayPolynomial_eq {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    aeval (T 1 - T (-1) : LaurentPolynomial ℤ) (conwayPolynomial β) =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_ite_mul_mapDomain_alexander β
  rw [conwayPolynomial_eq_of_condition hC, hC]

/-- **Conway's skein relation**, the relation by which the source defines the Conway
polynomial: the closures of `α σᵢ γ`, `α σᵢ⁻¹ γ` and `α γ` differ at one crossing, which is
positive, negative and smoothed, and `C(α σᵢ γ) - C(α σᵢ⁻¹ γ) = z C(α γ)`. -/
theorem conwayPolynomial_skein {m : ℕ} [NeZero m] (α γ : Braid.BraidGroup m)
    (i : Fin (m - 1)) :
    conwayPolynomial (α * σ i * γ) - conwayPolynomial (α * (σ i)⁻¹ * γ) =
      X * conwayPolynomial (α * γ) :=
  conwayPolynomial_markovEquiv_and_unknot_and_skein.2.2 m α γ i

/-- The skein relation at the first crossing of a braid:
`C(σᵢ γ) - C(σᵢ⁻¹ γ) = z C(γ)`. -/
theorem conwayPolynomial_σ_mul_sub {m : ℕ} [NeZero m] (γ : Braid.BraidGroup m)
    (i : Fin (m - 1)) :
    conwayPolynomial (σ i * γ) - conwayPolynomial ((σ i)⁻¹ * γ) = X * conwayPolynomial γ := by
  have h := conwayPolynomial_skein 1 γ i
  rwa [one_mul, one_mul, one_mul] at h

/-- The skein relation on the computed values: the trefoil, the unknot and the positive Hopf
link are the closures of `σ 0 ^ 3`, `σ 0` and `σ 0 ^ 2`, and `(1 + z²) - 1 = z · z`. -/
theorem conwayPolynomial_trefoil_sub_unknot :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) -
        conwayPolynomial (σ 0 : Braid.BraidGroup 2) =
      X * conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 2) := by
  rw [conwayPolynomial_trefoil, conwayPolynomial_σ_two, conwayPolynomial_hopf]
  ring

/-- The skein relation along the closures of the powers of the generator on two strands, the
torus links of type `(2, k)`: `C(σ 0 ^ (k + 2)) = C(σ 0 ^ k) + z C(σ 0 ^ (k + 1))`. -/
theorem conwayPolynomial_two_σ_pow_add_two (k : ℕ) :
    conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ (k + 2)) =
      conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ k) +
        X * conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ (k + 1)) := by
  have h := conwayPolynomial_σ_mul_sub ((σ 0 : Braid.BraidGroup 2) ^ (k + 1)) 0
  have e1 : (σ 0 * σ 0 ^ (k + 1) : Braid.BraidGroup 2) = σ 0 ^ (k + 2) := (pow_succ' _ _).symm
  have e2 : ((σ 0)⁻¹ * σ 0 ^ (k + 1) : Braid.BraidGroup 2) = σ 0 ^ k := by
    rw [pow_succ', inv_mul_cancel_left]
  rw [e1, e2] at h
  linear_combination h

/-! ### Mirror images -/

/-- The unknot as the closure of the inverse generator on two strands: by the skein relation
and the value `0` on the unlink of two components, its Conway polynomial is that of the closure
of `σ 0`, namely `1`. -/
theorem conwayPolynomial_σ_inv_two : conwayPolynomial ((σ 0)⁻¹ : Braid.BraidGroup 2) = 1 := by
  have h := conwayPolynomial_σ_mul_sub (1 : Braid.BraidGroup 2) 0
  rw [mul_one, mul_one, conwayPolynomial_σ_two, conwayPolynomial_unlink, mul_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- The mirror image of the trefoil, the closure of `(σ 0)⁻¹ ^ 3` on two strands, computed as
in the source by the skein relation from the unknot and the negative Hopf link: its Conway
polynomial is `1 - z · (-z) = 1 + z²`, that of the trefoil. -/
theorem conwayPolynomial_trefoil_mirror :
    conwayPolynomial (((σ 0)⁻¹ : Braid.BraidGroup 2) ^ 3) = 1 + X ^ 2 := by
  have h := conwayPolynomial_σ_mul_sub ((σ 0)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 2) 0
  have e1 : (σ 0 * ((σ 0)⁻¹ * (σ 0)⁻¹) : Braid.BraidGroup 2) = (σ 0)⁻¹ := by group
  have e2 : ((σ 0)⁻¹ * ((σ 0)⁻¹ * (σ 0)⁻¹) : Braid.BraidGroup 2) = (σ 0)⁻¹ ^ 3 := by group
  rw [e1, e2, conwayPolynomial_σ_inv_two, conwayPolynomial_hopf_neg] at h
  linear_combination -h

/-- The powers of the unit `-t` are the monomials `± t ^ j`. -/
theorem neg_tUnit_zpow_val (j : ℤ) :
    (((-tUnit) ^ j : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      (if Even j then 1 else -1) * T j := by
  have h : (-tUnit : (LaurentPolynomial ℤ)ˣ) = -1 * tUnit := by rw [neg_one_mul]
  rw [h, mul_zpow, Units.val_mul, tUnit_zpow_val]
  congr 1
  rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [if_pos ⟨r, rfl⟩, zpow_add, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, Units.val_one]
  · rw [if_neg (Int.not_even_iff_odd.mpr ⟨r, rfl⟩), zpow_add_one, two_mul, zpow_add, ← mul_zpow,
      neg_mul_neg, one_mul, one_zpow, one_mul, Units.val_neg, Units.val_one]

/-- The Alexander polynomial of the inverse braid, whose closure is the mirror image of the
closure of the braid with the orientation reversed: it is the same polynomial for an odd
number of components and its negative for an even number. -/
theorem alexander_inv_eq {m : ℕ} (β : Braid.BraidGroup m) :
    alexander β⁻¹ =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) then 1 else -1) *
        alexander β := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : Subsingleton (Braid.BraidGroup 0) :=
      Braid.BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    rw [Subsingleton.elim β⁻¹ β, Subsingleton.elim β 1, map_one]
    simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set e : ℤ := Multiplicative.toAdd (exponentSum (n + 1) β) with he
  have hT : (T (((n : ℤ) - -e) / 2) : LaurentPolynomial ℤ) * T (-e) = T (((n : ℤ) - e) / 2) := by
    rw [← T_add]
    congr 1
    omega
  have hs : ((-1 : LaurentPolynomial ℤ)) ^ n * (if Even (-e) then 1 else -1) =
      (if Even ((n : ℤ) - e) then 1 else -1) := by
    by_cases hn : Even n <;> by_cases he' : Even e
    · simp [hn.neg_one_pow, Int.even_sub, Int.even_coe_nat, hn, he']
    · simp [hn.neg_one_pow, Int.even_sub, Int.even_coe_nat, hn, he']
    · simp [(Nat.not_even_iff_odd.mp hn).neg_one_pow, Int.even_sub, Int.even_coe_nat, hn, he']
    · simp [(Nat.not_even_iff_odd.mp hn).neg_one_pow, Int.even_sub, Int.even_coe_nat, hn, he']
  rw [alexander_eq, alexander_eq, alex_inv, det_rep, map_inv, toAdd_inv, mul_one,
    neg_tUnit_zpow_val, Nat.add_sub_cancel, ← he]
  linear_combination ((-1 : LaurentPolynomial ℤ) ^ n * (if Even (-e) then 1 else -1) *
    alex tUnit 1 β) * hT + (T (((n : ℤ) - e) / 2) * alex tUnit 1 β) * hs

/-- The mirror image: the closure of the inverse braid is the mirror image of the closure of
the braid with the orientation reversed, and its Conway polynomial is `C(-z)`. -/
theorem conwayPolynomial_inv {m : ℕ} [NeZero m] (β : Braid.BraidGroup m) :
    conwayPolynomial β⁻¹ = (conwayPolynomial β).comp (-X) := by
  apply conwayPolynomial_eq_of_condition
  have hz : -(T 1 - T (-1) : LaurentPolynomial ℤ) = invert (T 1 - T (-1)) := by simp
  have hT : (T (-1) : LaurentPolynomial ℤ) * T 2 = T 1 := by rw [← T_add]; rfl
  rw [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, hz, Polynomial.aeval_algHom_apply,
    aeval_conwayPolynomial_eq, alexander_inv_eq, map_inv, toAdd_inv, sub_neg_eq_add]
  by_cases he : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β))
  · have he' : Even (((m - 1 : ℕ) : ℤ) + Multiplicative.toAdd (exponentSum m β)) := by
      obtain ⟨k, hk⟩ := he
      exact ⟨k + Multiplicative.toAdd (exponentSum m β), by omega⟩
    rw [if_pos he, if_pos he', if_pos he, one_mul, one_mul, one_mul, invert_mapDomain_two_mul,
      invert_alexander β he]
  · have he' : ¬ Even (((m - 1 : ℕ) : ℤ) + Multiplicative.toAdd (exponentSum m β)) := by
      rw [Int.not_even_iff_odd] at he ⊢
      obtain ⟨k, hk⟩ := he
      exact ⟨k + Multiplicative.toAdd (exponentSum m β), by omega⟩
    have ho := Int.not_even_iff_odd.mp he
    rw [if_neg he, if_neg he', if_neg he, map_mul, map_neg, invert_T, invert_mapDomain_two_mul,
      invert_alexander_of_odd β ho, neg_one_mul, ← mapDomainRingHom_mulLeft_two_apply,
      ← mapDomainRingHom_mulLeft_two_apply, map_neg, map_neg, map_mul,
      mapDomainRingHom_mulLeft_two_apply, mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T]
    rw [show (2 * 1 : ℤ) = 2 from rfl]
    linear_combination AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) * hT

/-- The Conway polynomial of the mirror image of a knot is that of the knot: for a braid whose
permutation is one cycle through all strands, the inverse braid has the same Conway
polynomial. -/
theorem conwayPolynomial_inv_of_isCycleOn {m : ℕ} [NeZero m] (β : Braid.BraidGroup m)
    (h : (toPerm m β).IsCycleOn Set.univ) : conwayPolynomial β⁻¹ = conwayPolynomial β := by
  rw [conwayPolynomial_inv, conwayPolynomial_comp_neg_X_of_isCycleOn β h]

/-! ### Markov moves -/

/-- The Conway polynomial depends on the braid only through its Alexander polynomial and the
parity of the number of strands minus one minus the exponent sum. -/
theorem conwayPolynomial_congr {m n : ℕ} [NeZero m] [NeZero n] {β : Braid.BraidGroup m}
    {γ : Braid.BraidGroup n}
    (hpar : Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β)) ↔
      Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n γ)))
    (hΔ : alexander β = alexander γ) : conwayPolynomial β = conwayPolynomial γ := by
  obtain ⟨C, hC⟩ := exists_aeval_eq_ite_mul_mapDomain_alexander γ
  have hC' : aeval (T 1 - T (-1) : LaurentPolynomial ℤ) C =
      (if Even (((m - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum m β))
        then 1 else -T 1) * AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (alexander β) := by
    by_cases he : Even (((n - 1 : ℕ) : ℤ) - Multiplicative.toAdd (exponentSum n γ))
    · rw [if_pos (hpar.2 he), hΔ, hC, if_pos he]
    · rw [if_neg (fun h => he (hpar.1 h)), hΔ, hC, if_neg he]
  rw [conwayPolynomial_eq_of_condition hC, conwayPolynomial_eq_of_condition hC']

/-- The Conway polynomial is an invariant of Markov equivalence: two braids, on any numbers of
strands, that are related by conjugations, stabilisations and destabilisations have the same
Conway polynomial. By Markov's theorem these are the braids with isotopic closures. -/
theorem conwayPolynomial_eq_of_markovEquiv {k n : ℕ} [NeZero k] [NeZero n]
    {α : Braid.BraidGroup k} {γ : Braid.BraidGroup n}
    (h : Braid.MarkovEquiv ⟨k, α⟩ ⟨n, γ⟩) : conwayPolynomial α = conwayPolynomial γ :=
  conwayPolynomial_markovEquiv_and_unknot_and_skein.1 k n α γ h

/-- Conjugate braids, which have isotopic closures, have the same Conway polynomial. -/
theorem conwayPolynomial_conj {m : ℕ} [NeZero m] (α β : Braid.BraidGroup m) :
    conwayPolynomial (α * β * α⁻¹) = conwayPolynomial β :=
  (conwayPolynomial_eq_of_markovEquiv
    (Braid.MarkovEquiv.of_move (Braid.MarkovMove.conj' α β))).symm

/-- A positive stabilisation, which adds a strand and a positive crossing of the two last
strands and does not change the closure, does not change the Conway polynomial. -/
theorem conwayPolynomial_inclSucc_mul_σ {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    conwayPolynomial (inclSucc (n + 1) γ * σ (n := n + 2) (Fin.last n)) =
      conwayPolynomial γ :=
  (conwayPolynomial_eq_of_markovEquiv (Braid.MarkovEquiv.stab γ)).symm

/-- A negative stabilisation, which adds a strand and a negative crossing of the two last
strands and does not change the closure, does not change the Conway polynomial. -/
theorem conwayPolynomial_inclSucc_mul_σ_inv {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    conwayPolynomial (inclSucc (n + 1) γ * (σ (n := n + 2) (Fin.last n))⁻¹) =
      conwayPolynomial γ :=
  (conwayPolynomial_eq_of_markovEquiv (Braid.MarkovEquiv.stab_inv γ)).symm

/-! ### Split links, and the orientation of the components -/

/-- A split link: adding a strand without crossings adds an unknot that is not linked with the
rest. The two stabilisations of a braid close to the same link, so by the skein relation the
Conway polynomial of the split link is `0`, as in the first example of the source. -/
theorem conwayPolynomial_inclSucc {n : ℕ} (γ : Braid.BraidGroup (n + 1)) :
    conwayPolynomial (inclSucc (n + 1) γ) = 0 := by
  have h := conwayPolynomial_skein (inclSucc (n + 1) γ) 1 (Fin.last n)
  rw [mul_one, mul_one, mul_one, conwayPolynomial_inclSucc_mul_σ,
    conwayPolynomial_inclSucc_mul_σ_inv, sub_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left Polynomial.X_ne_zero

/-- The mirror image of the torus link of type `(2, 4)`, the closure of `(σ 0)⁻¹ ^ 4` on two
strands: the Conway polynomial is `-2z - z³`. -/
theorem conwayPolynomial_torus_two_four_mirror :
    conwayPolynomial (((σ 0)⁻¹ : Braid.BraidGroup 2) ^ 4) = -(2 * X) - X ^ 3 := by
  rw [inv_pow, conwayPolynomial_inv, conwayPolynomial_torus_two_four]
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.ofNat_comp]
  ring

/-- The chain of three unknots, the closure of `(σ 0)⁻¹ * (σ 1)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹` on
three strands: the Conway polynomial is `z²`. -/
theorem conwayPolynomial_chain_neg :
    conwayPolynomial ((σ 0)⁻¹ * (σ 1)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹ : Braid.BraidGroup 3) = X ^ 2 := by
  have h := conwayPolynomial_skein ((σ 0)⁻¹ : Braid.BraidGroup 3) ((σ 1)⁻¹ * (σ 0)⁻¹) 1
  have hi : inclSucc 2 (σ 0) = (σ 0 : Braid.BraidGroup 3) := Braid.BraidGroup.inclSucc_σ 2 0
  have hl : (σ (n := 3) (Fin.last 1) : Braid.BraidGroup 3) = σ 1 := rfl
  have e1 : ((σ 0)⁻¹ * σ 1 * ((σ 1)⁻¹ * (σ 0)⁻¹) : Braid.BraidGroup 3) =
      inclSucc 2 ((σ 0)⁻¹ * (σ 0)⁻¹) := by
    rw [map_mul, map_inv, hi]
    group
  have e2 : ((σ 0)⁻¹ * (σ 1)⁻¹ * ((σ 1)⁻¹ * (σ 0)⁻¹) : Braid.BraidGroup 3) =
      (σ 0)⁻¹ * (σ 1)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹ := by group
  have e3 : ((σ 0)⁻¹ * ((σ 1)⁻¹ * (σ 0)⁻¹) : Braid.BraidGroup 3) =
      σ 0 * (inclSucc 2 ((σ 0)⁻¹ * (σ 0)⁻¹) * (σ (n := 3) (Fin.last 1))⁻¹) * (σ 0)⁻¹ := by
    rw [map_mul, map_inv, hi, hl]
    group
  rw [e1, e2, e3, conwayPolynomial_inclSucc, conwayPolynomial_conj,
    conwayPolynomial_inclSucc_mul_σ_inv, conwayPolynomial_hopf_neg] at h
  linear_combination -h

/-- The Conway polynomial does not change when the orientations of all components are
reversed, as the source states for the inverse of a knot. Reading a braid word backwards gives
a braid whose closure is the closure of the braid with all orientations reversed: there are
homomorphisms `r n` from the braid groups to their opposite groups that fix the generators,
and `r m β` has the Conway polynomial of `β`, since the reversed braids satisfy the two
properties again. -/
theorem exists_conwayPolynomial_unop_eq :
    ∃ r : ∀ n, Braid.BraidGroup n →* (Braid.BraidGroup n)ᵐᵒᵖ,
      (∀ (n : ℕ) (i : Fin (n - 1)), r n (σ i) = MulOpposite.op (σ i)) ∧
      ∀ (m : ℕ) [NeZero m] (β : Braid.BraidGroup m),
        conwayPolynomial (r m β).unop = conwayPolynomial β := by
  let r : ∀ n, Braid.BraidGroup n →* (Braid.BraidGroup n)ᵐᵒᵖ := fun n =>
    Braid.BraidGroup.lift (fun i => MulOpposite.op (σ i))
      (fun i j h => by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, Braid.BraidGroup.σ_comm h])
      (fun i j h => by
        rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          ← MulOpposite.op_mul, ← mul_assoc, ← mul_assoc, Braid.BraidGroup.σ_braid h])
  have hr : ∀ (n : ℕ) (i : Fin (n - 1)), r n (σ i) = MulOpposite.op (σ i) := fun n i =>
    Braid.BraidGroup.lift_σ _ _ _ i
  have hincl : ∀ (n : ℕ) (γ : Braid.BraidGroup n),
      (r (n + 1) (inclSucc n γ)).unop = inclSucc n (r n γ).unop := by
    intro n γ
    have h : (r (n + 1)).comp (inclSucc n) = (MonoidHom.op (inclSucc n)).comp (r n) := by
      apply Braid.BraidGroup.hom_ext
      intro i
      simp [hr, Braid.BraidGroup.inclSucc_σ]
    exact congrArg MulOpposite.unop (DFunLike.congr_fun h γ)
  obtain ⟨-, h1, -⟩ := conwayPolynomial_markovEquiv_and_unknot_and_skein
  refine ⟨r, hr, fun m _ β => ?_⟩
  refine eq_conwayPolynomial_of_skein (F := fun n _ γ => conwayPolynomial (r n γ).unop)
    (fun k n _ _ α γ h => ?_) ?_ (fun n _ α γ i => ?_) β
  · have key : ∀ x y : Σ n, Braid.BraidGroup n, Braid.MarkovEquiv x y →
        (fun x : Σ n, Braid.BraidGroup n => if h : x.1 = 0 then (0 : Polynomial ℤ)
          else @conwayPolynomial x.1 ⟨h⟩ (r x.1 x.2).unop) x =
        (fun x : Σ n, Braid.BraidGroup n => if h : x.1 = 0 then (0 : Polynomial ℤ)
          else @conwayPolynomial x.1 ⟨h⟩ (r x.1 x.2).unop) y := by
      intro x y hxy
      refine Braid.MarkovEquiv.eq_of_invariant
        (fun n γ => if h : n = 0 then (0 : Polynomial ℤ)
          else @conwayPolynomial n ⟨h⟩ (r n γ).unop)
        (fun n α γ => ?_) (fun n γ => ?_) (fun n γ => ?_) hxy
      · by_cases hn : n = 0
        · rw [dif_pos hn, dif_pos hn]
        · have : NeZero n := ⟨hn⟩
          rw [dif_neg hn, dif_neg hn]
          simp only [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, ← mul_assoc]
          exact conwayPolynomial_conj _ _
      · rw [dif_neg (Nat.succ_ne_zero _), dif_neg (Nat.succ_ne_zero _)]
        simp only [map_mul, MulOpposite.unop_mul, hr, MulOpposite.unop_op, hincl]
        rw [← conwayPolynomial_conj (σ (n := n + 2) (Fin.last n))⁻¹, inv_inv,
          inv_mul_cancel_left, conwayPolynomial_inclSucc_mul_σ]
      · rw [dif_neg (Nat.succ_ne_zero _), dif_neg (Nat.succ_ne_zero _)]
        simp only [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, hr,
          MulOpposite.unop_op, hincl]
        rw [← conwayPolynomial_conj (σ (n := n + 2) (Fin.last n)), mul_inv_cancel_left,
          conwayPolynomial_inclSucc_mul_σ_inv]
    have h2 := key ⟨k, α⟩ ⟨n, γ⟩ h
    dsimp only at h2
    rwa [dif_neg (NeZero.ne k), dif_neg (NeZero.ne n)] at h2
  · simp only [map_one, MulOpposite.unop_one, h1]
  · simp only [map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_inv, hr,
      MulOpposite.unop_op, ← mul_assoc]
    exact conwayPolynomial_skein _ _ i

/-! ### Finite type -/

/-- Conway's skein relation at `d` marked crossings of a braid
`u₀ σ^{±1} u₁ σ^{±1} ⋯ u_{d-1} σ^{±1} v`, the resolutions of a singular braid with `d` double
points: the alternating sum of the Conway polynomials over the `2^d` choices of the signs of
the marked crossings is `z^d` times the Conway polynomial of the braid `u₀ u₁ ⋯ u_{d-1} v`, in
which the marked crossings are smoothed. -/
theorem sum_resolutions_conwayPolynomial {m d : ℕ} [NeZero m] (u : Fin d → Braid.BraidGroup m)
    (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : Polynomial ℤ) else -1) *
        conwayPolynomial
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v) =
      X ^ d * conwayPolynomial ((List.ofFn u).prod * v) :=
  Braid.sum_resolutions_of_skein (fun α γ i => conwayPolynomial_skein α γ i) u i v

/-- The coefficient `cₙ` of `zⁿ` in the Conway polynomial is an invariant of order at most `n`
in the sense of Vassiliev, for links given as closed braids: its alternating sum over the
resolutions of a singular braid with `d > n` double points is zero.  For `d ≤ n` the sum is
the coefficient `c_{n-d}` of the braid with the double points smoothed; in particular the
value of `cₙ` on a singular braid with exactly `n` double points, its symbol, is the constant
term of the Conway polynomial of the smoothed braid. -/
theorem coeff_sum_resolutions_conwayPolynomial {m d : ℕ} [NeZero m]
    (u : Fin d → Braid.BraidGroup m)
    (i : Fin d → Fin (m - 1)) (v : Braid.BraidGroup m) (n : ℕ) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : ℤ) else -1) *
        (conwayPolynomial
          ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v)).coeff n =
      if d ≤ n then (conwayPolynomial ((List.ofFn u).prod * v)).coeff (n - d) else 0 := by
  have h := congrArg (fun p : Polynomial ℤ => p.coeff n) (sum_resolutions_conwayPolynomial u i v)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul'] at h
  rw [← h]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hc : (∏ j, if ε j then (1 : Polynomial ℤ) else -1) =
      Polynomial.C (∏ j, if ε j then (1 : ℤ) else -1) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hc, Polynomial.coeff_C_mul]

/-! ### The state sum of a diagram -/

/-- The Conway polynomial of the standard diagram of the right-handed trefoil, computed by the
state sum `LinkPoly.conway`, is `1 + z²`. -/
theorem conway_trefoilRight_eq :
    LinkPoly.conway Diagram.Example.trefoilRight Diagram.Example.trefoilRightOrientation =
      1 + X ^ 2 := by
  have h0 : LinkPoly.conway.coeff Diagram.Example.trefoilRight
      Diagram.Example.trefoilRightOrientation 0 = 1 := by decide
  have h1 : LinkPoly.conway.coeff Diagram.Example.trefoilRight
      Diagram.Example.trefoilRightOrientation 1 = 0 := by decide
  have h2 : LinkPoly.conway.coeff Diagram.Example.trefoilRight
      Diagram.Example.trefoilRightOrientation 2 = 1 := by decide
  have h3 : LinkPoly.conway.coeff Diagram.Example.trefoilRight
      Diagram.Example.trefoilRightOrientation 3 = 0 := by decide
  rw [LinkPoly.conway]
  change ∑ k ∈ Finset.Iic 3, Polynomial.monomial k (LinkPoly.conway.coeff
    Diagram.Example.trefoilRight Diagram.Example.trefoilRightOrientation k) = _
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3]
  simp [Polynomial.monomial_one_right_eq_X_pow]

/-- The Conway polynomial of the standard diagram of the figure-eight knot, computed by the
state sum `LinkPoly.conway`, is `1 - z²`. -/
theorem conway_figureEight_eq :
    LinkPoly.conway Diagram.Example.figureEight Diagram.Example.figureEightOrientation =
      1 - X ^ 2 := by
  have h0 : LinkPoly.conway.coeff Diagram.Example.figureEight
      Diagram.Example.figureEightOrientation 0 = 1 := by decide
  have h1 : LinkPoly.conway.coeff Diagram.Example.figureEight
      Diagram.Example.figureEightOrientation 1 = 0 := by decide
  have h2 : LinkPoly.conway.coeff Diagram.Example.figureEight
      Diagram.Example.figureEightOrientation 2 = -1 := by decide
  have h3 : LinkPoly.conway.coeff Diagram.Example.figureEight
      Diagram.Example.figureEightOrientation 3 = 0 := by decide
  have h4 : LinkPoly.conway.coeff Diagram.Example.figureEight
      Diagram.Example.figureEightOrientation 4 = 0 := by decide
  rw [LinkPoly.conway]
  change ∑ k ∈ Finset.Iic 4, Polynomial.monomial k (LinkPoly.conway.coeff
    Diagram.Example.figureEight Diagram.Example.figureEightOrientation k) = _
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
  simp [Polynomial.monomial_neg, Polynomial.monomial_one_right_eq_X_pow, sub_eq_add_neg]

/-- For the trefoil the two routes to the Conway polynomial agree: the state sum of the
diagram, and the change of variable `z = x^{1/2} - x^{-1/2}` in the Alexander polynomial of the
braid `σ 0 ^ 3`. -/
theorem conway_trefoilRight_eq_conwayPolynomial :
    LinkPoly.conway Diagram.Example.trefoilRight Diagram.Example.trefoilRightOrientation =
      conwayPolynomial ((σ 0 : Braid.BraidGroup 2) ^ 3) := by
  rw [conway_trefoilRight_eq, conwayPolynomial_trefoil]

/-- For the figure-eight knot the two routes to the Conway polynomial agree: the state sum of
the diagram, and the change of variable `z = x^{1/2} - x^{-1/2}` in the Alexander polynomial of
the braid `σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹`. -/
theorem conway_figureEight_eq_conwayPolynomial :
    LinkPoly.conway Diagram.Example.figureEight Diagram.Example.figureEightOrientation =
      conwayPolynomial (σ 0 * (σ 1)⁻¹ * σ 0 * (σ 1)⁻¹ : Braid.BraidGroup 3) := by
  rw [conway_figureEight_eq, conwayPolynomial_figureEight]

end Burau
