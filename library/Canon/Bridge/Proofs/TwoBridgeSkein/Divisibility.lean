/-
The trace difference along an element that commutes with a meridian of a two-bridge knot group.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Reduced

/-!
# The longitude in the character ring of a two-bridge knot group

Let `a, b` be the pair of a two-bridge knot group, `x` the trace at `a` and `y` that at `a * b`.
Every element acts as a combination of `1`, `a`, `b`, `a * b` whose coefficients are polynomials
in `x` and `y`. For an element `c` that commutes with `a` the last two coefficients vanish off
the characters with a common eigenvector, so they are multiples of the non-abelian factor of the
equation of the characters, and with the equation the difference of the traces at `a * c` and at
`a * c⁻¹` becomes a multiple of `x ^ 2 - 4`. As the equation has a unit for its leading
coefficient in `y`, no polynomial in `x` kills a function on the characters.

## Main results

* `Canon.CharacterVariety.exists_pairCoordinates`
* `Canon.CharacterVariety.IsTwoBridgePair.exists_trace_sub_eq`
* `Canon.CharacterVariety.IsTwoBridgePair.evalEval_eq_zero_of_mul`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

variable {G : Type} [Group G]

/-- The products in reversed order of two matrices of size two, by their traces. -/
theorem mul_add_mul_comm_fin_two {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B + B * A = B.trace • A + A.trace • B +
      ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two] <;> ring

/-- The determinant of the commutator difference of two matrices of size two. -/
theorem det_mul_sub_mul_comm_fin_two {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B - B * A).det = -((A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace +
      A.trace ^ 2 * B.det + B.trace ^ 2 * A.det - 4 * A.det * B.det) := by
  simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.trace_fin_two, Fin.sum_univ_two]
  ring

/-- The inverse of a matrix of determinant one of size two, by its trace. -/
theorem coe_inv_eq_trace_smul_sub {R : Type*} [CommRing R] (g : SL(2, R)) :
    (g⁻¹).1 = g.1.trace • (1 : Matrix (Fin 2) (Fin 2) R) - g.1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two]

/-- For two matrices of determinant one and of one trace, every element of the group they generate
is a combination of `1`, the two and their product, with polynomial coefficients. -/
theorem exists_pairCoordinates {a b : G} (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (c : G) :
    ∃ C₀ C₁ C₂ C₃ : ℂ[X][X], ∀ ρ : G →* SL(2, ℂ), (ρ b).1.trace = (ρ a).1.trace →
      (ρ c).1 = C₀.evalEval (ρ a).1.trace (ρ (a * b)).1.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        C₁.evalEval (ρ a).1.trace (ρ (a * b)).1.trace • (ρ a).1 +
        C₂.evalEval (ρ a).1.trace (ρ (a * b)).1.trace • (ρ b).1 +
        C₃.evalEval (ρ a).1.trace (ρ (a * b)).1.trace • ((ρ a).1 * (ρ b).1) := by
  have hc : c ∈ Subgroup.closure ({a, b} : Set G) := hgen ▸ Subgroup.mem_top c
  induction hc using Subgroup.closure_induction_left with
  | one => exact ⟨1, 0, 0, 0, fun ρ _ => by simp⟩
  | mul_left z hz w _ ih =>
    obtain ⟨C₀, C₁, C₂, C₃, h⟩ := ih
    rcases hz with rfl | rfl
    · refine ⟨-C₁, C₀ + C X * C₁, -C₃, C₂ + C X * C₃, fun ρ htr => ?_⟩
      have hA := mul_self_eq_trace_smul_sub_one (ρ z).2
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, h ρ htr]
      simp only [mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, hA, sub_mul, smul_mul_assoc,
        one_mul, evalEval_add, evalEval_neg, evalEval_mul, evalEval_C, eval_X]
      module
    · refine ⟨C₁ * (X - C X ^ 2) - C₂ - C X * C₃, C X * C₁ + C₃,
        C₀ + C X * C₁ + C X * C₂ + X * C₃, -C₁, fun ρ htr => ?_⟩
      have hB := mul_self_eq_trace_smul_sub_one (ρ z).2
      have hBA : (ρ z).1 * (ρ a).1 = (ρ a).1.trace • (ρ a).1 + (ρ a).1.trace • (ρ z).1 +
          ((ρ (a * z)).1.trace - (ρ a).1.trace ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (ρ a).1 * (ρ z).1 := by
        rw [eq_sub_iff_add_eq, add_comm, mul_add_mul_comm_fin_two, htr, sq, map_mul,
          Matrix.SpecialLinearGroup.coe_mul]
      rw [map_mul (f := ρ) z w, Matrix.SpecialLinearGroup.coe_mul, h ρ htr]
      simp only [mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, hBA, hB, htr, sub_mul, add_mul,
        smul_mul_assoc, one_mul, mul_assoc (ρ a).1 (ρ z).1 (ρ z).1, mul_sub,
        evalEval_add, evalEval_sub, evalEval_neg, evalEval_mul, evalEval_pow, evalEval_C,
        evalEval_X, eval_X]
      module
  | inv_mul_cancel z hz w _ ih =>
    obtain ⟨C₀, C₁, C₂, C₃, h⟩ := ih
    rcases hz with rfl | rfl
    · refine ⟨C X * C₀ + C₁, -C₀, C X * C₂ + C₃, -C₂, fun ρ htr => ?_⟩
      have hA := mul_self_eq_trace_smul_sub_one (ρ z).2
      rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, h ρ htr, coe_inv_eq_trace_smul_sub]
      simp only [mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, hA, sub_mul, smul_mul_assoc,
        one_mul, evalEval_add, evalEval_neg, evalEval_mul, evalEval_C, eval_X]
      module
    · refine ⟨C X * C₀ - (C₁ * (X - C X ^ 2) - C₂ - C X * C₃), -C₃,
        -C₀ - C X * C₁ - X * C₃, C₁ + C X * C₃, fun ρ htr => ?_⟩
      have hB := mul_self_eq_trace_smul_sub_one (ρ z).2
      have hBA : (ρ z).1 * (ρ a).1 = (ρ a).1.trace • (ρ a).1 + (ρ a).1.trace • (ρ z).1 +
          ((ρ (a * z)).1.trace - (ρ a).1.trace ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
            (ρ a).1 * (ρ z).1 := by
        rw [eq_sub_iff_add_eq, add_comm, mul_add_mul_comm_fin_two, htr, sq, map_mul,
          Matrix.SpecialLinearGroup.coe_mul]
      rw [map_mul (f := ρ) z⁻¹ w, map_inv, Matrix.SpecialLinearGroup.coe_mul, h ρ htr,
        coe_inv_eq_trace_smul_sub]
      simp only [mul_add, Matrix.mul_smul, mul_one, ← mul_assoc, hBA, hB, htr, sub_mul, add_mul,
        smul_mul_assoc, one_mul, mul_assoc (ρ a).1 (ρ z).1 (ρ z).1, mul_sub,
        evalEval_add, evalEval_sub, evalEval_neg, evalEval_mul, evalEval_pow, evalEval_C,
        evalEval_X, eval_X]
      module

namespace IsTwoBridgePair

variable {l : List ℤ} {a b : G} (h : IsTwoBridgePair l a b)
  (hd : Odd (continuedFractionPair l).2)

include h hd

/-- For an element that commutes with the first generator, the traces at the products with it and
with its inverse differ by a multiple of `x ^ 2 - 4`. -/
theorem exists_trace_sub_eq {c : G} (hc : Commute a c) :
    ∃ P : ℂ[X][X], ∀ ρ : G →* SL(2, ℂ),
      ((ρ a).1.trace ^ 2 - 4) * P.evalEval (ρ a).1.trace (ρ (a * b)).1.trace =
        (ρ (a * c)).1.trace - (ρ (a * c⁻¹)).1.trace := by
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  have hf := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := exists_squareRoot hf hd
  obtain ⟨C₀, C₁, C₂, C₃, hcoord⟩ := exists_pairCoordinates h.closure_eq_top c
  set K := squareExpand (abelianForm m) with hK
  set Q := squareExpand Φ with hQ
  have hsq : Squarefree (K * Q) := by
    rw [hK, hQ, ← map_mul]
    exact squarefree_squareExpand hd hΦ
  have hzero : ∀ ρ : G →* SL(2, ℂ),
      K.evalEval (ρ a).1.trace (ρ (a * b)).1.trace *
        Q.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 := fun ρ => by
    rw [← evalEval_mul, hK, hQ, ← map_mul]
    exact h.eval_eq_zero hΦ ρ
  -- the non-abelian factor has no factor in common with either line of abelian characters
  have hline : ∀ r : ℂ[X], r = C 2 ∨ r = X ^ 2 - C 2 → IsRelPrime Q (X - C r) := by
    intro r hr
    refine ((prime_X_sub_C r).irreducible.isRelPrime_iff_not_dvd.2 fun hdvd => ?_).symm
    have hroot : (relationPolynomial l (5 / 2 : ℂ)).IsRoot (r.eval (5 / 2)) := by
      rw [isRoot_relationPolynomial_iff hΦ, map_mul, evalEval_mul, ← hQ]
      obtain ⟨k, hk⟩ := hdvd
      simp [hk, evalEval_C]
    obtain ⟨φ, hφa, hφab⟩ := h.exists_units_hom hroot (by
      rcases hr with rfl | rfl
      · exact .inl (by simp)
      · exact .inr (by simp [sq]))
    have hK0 := h.evalEval_units hΦ φ
    rw [hφa, hφab, evalEval_squareExpand_abelianForm] at hK0
    have hKdvd : X - C r ∣ K := by
      rw [hK, abelianForm]
      by_cases hm : Even m
      · rw [if_pos hm] at hK0 ⊢
        rcases hr with rfl | rfl
        · simp [squareExpand, map_ofNat]
        · norm_num at hK0
      · rw [if_neg hm] at hK0 ⊢
        rcases hr with rfl | rfl
        · norm_num at hK0
        · refine ⟨-1, ?_⟩
          simp [squareExpand, map_ofNat]
          ring
    exact (prime_X_sub_C r).not_isUnit (hsq _ (mul_dvd_mul hKdvd hdvd))
  have hdvd : Q ∣ C₂ ∧ Q ∣ C₃ := by
    have key : ∀ ρ : G →* SL(2, ℂ),
        ((ρ (a * b)).1.trace - 2) * ((ρ (a * b)).1.trace - ((ρ a).1.trace ^ 2 - 2)) = 0 ∨
          C₂.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 ∧
            C₃.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 := by
      intro ρ
      rw [or_iff_not_imp_left]
      intro hne
      set A := (ρ a).1
      set B := (ρ b).1
      set c₂ := C₂.evalEval A.trace (ρ (a * b)).1.trace
      set c₃ := C₃.evalEval A.trace (ρ (a * b)).1.trace
      have hcomm : A * (ρ c).1 = (ρ c).1 * A := by
        have := congrArg (fun g => (ρ g).1) hc.eq
        simpa [map_mul] using this
      rw [hcoord ρ (h.trace_eq ρ)] at hcomm
      have hprod : (c₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₃ • A) * (A * B - B * A) = 0 := by
        simp only [add_mul, mul_add, Matrix.mul_smul, smul_mul_assoc, mul_one, one_mul,
          mul_assoc] at hcomm
        simp only [add_mul, mul_sub, smul_mul_assoc, one_mul]
        rw [← sub_eq_zero] at hcomm
        rw [← hcomm]
        abel
      have hdet : IsUnit (A * B - B * A).det := by
        refine Ne.isUnit fun h0 => hne ?_
        rw [det_mul_sub_mul_comm_fin_two, (ρ a).2, (ρ b).2, h.trace_eq ρ] at h0
        simp only [A, B, map_mul, Matrix.SpecialLinearGroup.coe_mul] at h0 ⊢
        linear_combination -h0
      have hlin : c₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₃ • A = 0 := by
        rw [← Matrix.mul_nonsing_inv_cancel_right _ 
            (c₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c₃ • A) hdet,
          hprod, Matrix.zero_mul]
      by_cases h3 : c₃ = 0
      · refine ⟨?_, h3⟩
        simpa [h3] using congrFun (congrFun hlin 0) 0
      · refine absurd hdet ?_
        have hA : A = (-c₂ / c₃) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [div_eq_inv_mul, ← smul_smul, eq_inv_smul_iff₀ h3, neg_smul]
          exact eq_neg_of_add_eq_zero_right hlin
        simp [hA]
    set R : ℂ[X][X] := (X - C (C 2)) * (X - C (X ^ 2 - C 2)) with hR
    have hRQ : IsRelPrime Q R :=
      IsRelPrime.mul_right (hline _ (.inl rfl)) (hline _ (.inr rfl))
    have hmul : ∀ D : ℂ[X][X],
        (∀ ρ : G →* SL(2, ℂ), R.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 ∨
          D.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0) → Q ∣ D := fun D hD => by
      refine hRQ.dvd_of_dvd_mul_left ((dvd_mul_left Q K).trans ?_)
      rw [hK, hQ, ← map_mul]
      exact h.dvd_of_forall_eval_eq_zero hd hΦ fun ρ => by
        rw [evalEval_mul]
        rcases hD ρ with h0 | h0 <;> rw [h0] <;> simp
    exact ⟨hmul C₂ fun ρ => (key ρ).imp (fun h0 => by
        simpa [hR, evalEval_C, -map_mul] using h0) And.left,
      hmul C₃ fun ρ => (key ρ).imp (fun h0 => by
        simpa [hR, evalEval_C, -map_mul] using h0) And.right⟩
  obtain ⟨⟨k₂, hk₂⟩, k₃, hk₃⟩ := hdvd
  refine ⟨if Even m then C₁ - C₂ else C₁ + C₂ + C X * C₃, fun ρ => ?_⟩
  have h0 := hzero ρ
  rw [hK, evalEval_squareExpand_abelianForm] at h0
  have htA : (ρ (a * c)).1.trace = ((ρ a).1 * (ρ c).1).trace := by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
  have htB : (ρ b).1.trace = (ρ a).1.trace := h.trace_eq ρ
  have htAB : (ρ (a * b)).1.trace = ((ρ a).1 * (ρ b).1).trace := by
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
  rw [map_mul (f := ρ) a c⁻¹, map_inv, trace_mul_inv_sl, ← map_mul, htA, hcoord ρ htB]
  simp only [mul_add, Matrix.mul_smul, mul_one, ← mul_assoc,
    mul_self_eq_trace_smul_sub_one (ρ a).2, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, htB, ← htAB,
    smul_eq_mul]
  have e₂ : C₂.evalEval (ρ a).1.trace (ρ (a * b)).1.trace =
      Q.evalEval (ρ a).1.trace (ρ (a * b)).1.trace *
        k₂.evalEval (ρ a).1.trace (ρ (a * b)).1.trace := by rw [hk₂, evalEval_mul]
  have e₃ : C₃.evalEval (ρ a).1.trace (ρ (a * b)).1.trace =
      Q.evalEval (ρ a).1.trace (ρ (a * b)).1.trace *
        k₃.evalEval (ρ a).1.trace (ρ (a * b)).1.trace := by rw [hk₃, evalEval_mul]
  set x := (ρ a).1.trace
  set y := (ρ (a * b)).1.trace
  split_ifs with hm
  · rw [if_pos hm] at h0
    simp only [evalEval_sub, e₂, e₃]
    linear_combination -(2 * k₂.evalEval x y + x * k₃.evalEval x y) * h0
  · rw [if_neg hm] at h0
    simp only [evalEval_add, evalEval_mul, evalEval_C, eval_X, e₂, e₃]
    linear_combination (2 * k₂.evalEval x y + x * k₃.evalEval x y) * h0

/-- A polynomial in the trace of the first generator that is not zero divides no function on the
characters but zero. -/
theorem evalEval_eq_zero_of_mul {q : ℂ[X]} (hq : q ≠ 0) {p : ℂ[X][X]}
    (hp : ∀ ρ : G →* SL(2, ℂ),
      q.eval (ρ a).1.trace * p.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0)
    (ρ : G →* SL(2, ℂ)) : p.evalEval (ρ a).1.trace (ρ (a * b)).1.trace = 0 := by
  obtain ⟨m, -, hG⟩ := exists_slopes_endTraces l
  have hf := (hG _ isTwistStable_isSlopeTrace hasSlopes_base).1
  obtain ⟨Φ, hΦ⟩ := exists_squareRoot hf hd
  set g := squareExpand (abelianForm m * Φ) with hg
  have hlc : IsUnit g.leadingCoeff := by
    have hK : IsUnit (abelianForm m).leadingCoeff := by
      rw [(natDegree_abelianForm m).2]; split_ifs <;> simp
    rw [hg, map_mul, leadingCoeff_mul, (show (squareExpand Φ).Monic from hΦ.monic.map
        _).leadingCoeff, mul_one,
      squareExpand, coe_mapRingHom, leadingCoeff_map_of_leadingCoeff_ne_zero _ (hK.map _).ne_zero]
    exact hK.map _
  obtain ⟨u, hu⟩ := hlc
  set g' := g * C (↑u⁻¹ : ℂ[X])
  have hg' : g'.Monic := monic_mul_C_of_leadingCoeff_mul_eq_one (by rw [← hu, Units.mul_inv])
  have hdvd : g' ∣ C q * p := by
    refine (IsUnit.mul_right_dvd ((Units.isUnit u⁻¹).map C)).2 ?_
    exact h.dvd_of_forall_eval_eq_zero hd hΦ fun σ => by
      rw [evalEval_mul, evalEval_C, hp σ]
  have hrem : p %ₘ g' = 0 := by
    rw [← (modByMonic_eq_zero_iff_dvd hg')] at hdvd
    rw [← smul_eq_C_mul, smul_modByMonic] at hdvd
    exact (smul_eq_zero.1 hdvd).resolve_left hq
  obtain ⟨k, rfl⟩ := (modByMonic_eq_zero_iff_dvd hg').1 hrem
  rw [evalEval_mul, evalEval_mul, h.eval_eq_zero hΦ ρ, zero_mul, zero_mul]

end IsTwoBridgePair

end Canon.CharacterVariety

end
