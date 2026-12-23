import Canon.Lemmas.ComplementaryLemmas.ToricSectors.Torus
import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Lemmas.ToricCode.RectangleEntanglement

/-!
# States of the toric code with definite charges

In a state of the toric code with definite charges every vertex operator and every face operator
has the value `1` or `-1`; where it is `-1` there is a charge. Operators on a ball do not tell two
such states apart when neither has a charge in the ball, and in a state without charges the
operators on two balls with room between them are uncorrelated.

## Main definitions

* `ComplementaryLemmas.ToricSectors.check`: the vertex and the face operators.
* `ComplementaryLemmas.ToricSectors.IsDefinite`: states with definite charges.
* `ComplementaryLemmas.ToricSectors.NoChargeIn`: there is no charge in a ball.
* `ComplementaryLemmas.ToricSectors.IsChargeFree`: unit vectors of the code space.

## Main results

* `ComplementaryLemmas.ToricSectors.inner_apply_eq_of_noChargeIn`: expectation values in a ball without
  charges.
* `ComplementaryLemmas.ToricSectors.inner_apply_apply_of_far`: operators far apart are uncorrelated.
-/

noncomputable section

open ToricCode Quantum InnerProductSpace

namespace ComplementaryLemmas.ToricSectors

variable {L : ℕ}

/-- The state space of the qubits on the edges of the `L × L` torus. -/
abbrev Register (L : ℕ) : Type := EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)

variable [NeZero L]

/-! ### The operators that see the charges -/

variable (L) in
/-- The operator that sees the charges of a kind: the vertex operator for the electric kind `false`,
the face operator for the magnetic kind `true`. -/
def check (t : Bool) (v : ZMod L × ZMod L) : Register L →L[ℂ] Register L :=
  bif t then plaquetteOp L v else vertexOp L v

/-- The string of Pauli operators from which the operators `check t` are made: `σˣ` for the electric
kind `false`, `σᶻ` for the magnetic kind `true`. -/
def string (t : Bool) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) : Register L →L[ℂ] Register L :=
  bif t then pauliZString b else pauliXString b

theorem check_eq_string (t : Bool) (v : ZMod L × ZMod L) :
    check L t v = string t (pattern L t v) := by
  cases t
  · exact vertexOp_eq_pauliXString L v
  · exact plaquetteOp_eq_pauliZString L v

theorem star_string (t : Bool) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    star (string t b) = string t b := by
  cases t
  · exact star_pauliXString b
  · exact star_pauliZString b

theorem string_eq_pauliString (t : Bool) (b : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    string t b = pauliString (bif t then 0 else b) (bif t then b else 0) := by
  cases t
  · simp [string, pauliString, pauliZString_zero]
  · simp [string, pauliString, pauliXString_zero]

/-- A string of a sum of patterns fixes what the strings of the patterns fix. -/
theorem string_sum_apply {κ : Type*} (t : Bool) (T : Finset κ)
    (b : κ → ZMod L × ZMod L × Fin 2 → ZMod 2) {ψ : Register L}
    (h : ∀ i ∈ T, string t (b i) ψ = ψ) : string t (∑ i ∈ T, b i) ψ = ψ := by
  have h0 : string t (0 : ZMod L × ZMod L × Fin 2 → ZMod 2) = 1 := by
    cases t
    exacts [pauliXString_zero, pauliZString_zero]
  have hadd (b b' : ZMod L × ZMod L × Fin 2 → ZMod 2) :
      string t (b + b') = string t b * string t b' := by
    cases t
    exacts [(pauliXString_mul b b').symm, (pauliZString_mul b b').symm]
  induction T using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, h0, one_apply_eq_self]
  | cons i T hi ih =>
    rw [Finset.sum_cons, hadd, mul_apply_eq_comp, ih fun j hj => h j (Finset.mem_cons_of_mem hj),
      h i (Finset.mem_cons_self i T)]

/-! ### States with definite charges -/

/-- A state with definite charges: every vertex and every face operator has the value `1` or `-1`
on it. -/
def IsDefinite (ψ : Register L) : Prop :=
  ‖ψ‖ = 1 ∧ ∀ t v, check L t v ψ = ψ ∨ check L t v ψ = -ψ

/-- There is no charge in the ball of `k` steps around `c`: the vertex and face operators on its
edges fix the state. -/
def NoChargeIn (c : ZMod L × ZMod L) (k : ℕ) (ψ : Register L) : Prop :=
  ∀ t v, InBall c k (pattern L t v) → check L t v ψ = ψ

/-- A state without charges: a unit vector of the code space. -/
def IsChargeFree (ψ : Register L) : Prop :=
  ‖ψ‖ = 1 ∧ ψ ∈ codeSpace L

variable (L) in
/-- There are states without charges. -/
theorem exists_isChargeFree : ∃ Ω : Register L, IsChargeFree Ω :=
  (exists_norm_eq_one_mem_codeSpace L).imp fun _ h => ⟨h.2, h.1⟩

theorem IsChargeFree.check_apply {Ω : Register L} (h : IsChargeFree Ω) (t : Bool)
    (v : ZMod L × ZMod L) : check L t v Ω = Ω := by
  cases t
  exacts [h.2.1 v, h.2.2 v]

theorem IsChargeFree.isDefinite {Ω : Register L} (h : IsChargeFree Ω) : IsDefinite Ω :=
  ⟨h.1, fun t v => Or.inl (h.check_apply t v)⟩

theorem IsChargeFree.noChargeIn {Ω : Register L} (h : IsChargeFree Ω) (c : ZMod L × ZMod L)
    (k : ℕ) : NoChargeIn c k Ω :=
  fun t v _ => h.check_apply t v

/-- In a ball without charges, a string that commutes with the vertex and face operators fixes the
state. -/
theorem NoChargeIn.string_apply {k : ℕ} (hL : 2 * k + 2 ≤ L) {c : ZMod L × ZMod L} {t : Bool}
    {b : ZMod L × ZMod L × Fin 2 → ZMod 2} (h0 : InBall c k b)
    (hb : ∀ v, pattern L (!t) v ⬝ᵥ b = 0) {ψ : Register L} (hψ : NoChargeIn c k ψ) :
    string t b ψ = ψ := by
  obtain ⟨T, hT, rfl⟩ := exists_sum_pattern hL t hb h0
  exact string_sum_apply t T _ fun v hv => by rw [← check_eq_string, hψ t v (hT v hv)]

/-! ### Expectation values -/

/-- An operator that anticommutes with an involution has expectation zero in its eigenvectors. -/
theorem inner_apply_eq_zero {A O : Register L →L[ℂ] Register L} {ψ : Register L}
    (hA : star A = A) (hψ : A ψ = ψ ∨ A ψ = -ψ) (h : A * O = -(O * A)) : ⟪ψ, O ψ⟫_ℂ = 0 := by
  have h1 : ⟪A ψ, O (A ψ)⟫_ℂ = -⟪ψ, O (A (A ψ))⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hA,
      ← mul_apply_eq_comp A O, h, neg_apply, inner_neg_right, mul_apply_eq_comp]
  have h2 : ⟪ψ, O ψ⟫_ℂ = -⟪ψ, O ψ⟫_ℂ := by
    rcases hψ with hψ | hψ
    · simpa only [hψ] using h1
    · simpa only [hψ, map_neg, inner_neg_left, inner_neg_right, neg_neg] using h1
  exact self_eq_neg.mp h2

/-- The flips and the signs of a pair of bit patterns: the patterns of kind `false`, which make
electric charges, are signs, and those of kind `true`, which make magnetic charges, are flips. -/
def pauli (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) : Register L →L[ℂ] Register L :=
  pauliString (x true) (x false)

/-- A Pauli string commutes with the operator that sees a charge of kind `t` up to the sign of its
charge there. -/
theorem check_mul_pauli (t : Bool) (v : ZMod L × ZMod L)
    (x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2) :
    check L t v * pauli x = bitSign (pattern L t v ⬝ᵥ x t) • (pauli x * check L t v) := by
  rw [check_eq_string, string_eq_pauliString, pauli, pauliString_mul_comm]
  cases t
  · simp [dotProduct_comm]
  · simp

/-- A Pauli string with a charge somewhere has expectation zero in every state with definite
charges. -/
theorem inner_pauli_apply {x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} {ψ : Register L}
    (hψ : IsDefinite ψ) {t : Bool} {v : ZMod L × ZMod L} (h : pattern L t v ⬝ᵥ x t ≠ 0) :
    ⟪ψ, pauli x ψ⟫_ℂ = 0 := by
  refine inner_apply_eq_zero (A := check L t v) (by rw [check_eq_string, star_string])
    (hψ.2 t v) ?_
  rw [check_mul_pauli, (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ h, bitSign_one]
  module

/-- An operator on a ball is a combination of Pauli strings in the ball. -/
theorem induction_pauli {k : ℕ} {c : ZMod L × ZMod L} {S : Finset (ZMod L × ZMod L × Fin 2)}
    (hS : ∀ e ∈ S, steps (e.1, e.2.1) c ≤ k) {O : Register L →L[ℂ] Register L}
    (hO : SupportedOn S O) {P : (Register L →L[ℂ] Register L) → Prop}
    (hP : ∀ x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2, (∀ t, InBall c k (x t)) → P (pauli x))
    (h0 : P 0) (hadd : ∀ A B, P A → P B → P (A + B)) (hsmul : ∀ (a : ℂ) A, P A → P (a • A)) :
    P O := by
  refine Submodule.span_induction ?_ h0 (fun A B _ _ => hadd A B) (fun a A _ => hsmul a A)
    hO.mem_span_pauliString
  rintro _ ⟨e, z, h, rfl⟩
  refine hP (fun t => bif t then e else z) fun t q hq => hS q (by_contra fun hqS => hq ?_)
  cases t
  exacts [(h q hqS).2, (h q hqS).1]

/-- Without charges in the ball, a Pauli string in the ball that makes no charges fixes the state.
-/
theorem NoChargeIn.pauli_apply {k : ℕ} (hL : 2 * k + 2 ≤ L) {c : ZMod L × ZMod L}
    {x : Bool → ZMod L × ZMod L × Fin 2 → ZMod 2} (h0 : ∀ t, InBall c k (x t))
    (hx : ∀ t v, pattern L t v ⬝ᵥ x t = 0) {ψ : Register L} (hψ : NoChargeIn c k ψ) :
    pauli x ψ = ψ := by
  have h1 : pauliXString (x true) ψ = ψ := hψ.string_apply hL (t := false) (h0 true) (hx true)
  have h2 : pauliZString (x false) ψ = ψ := hψ.string_apply hL (t := true) (h0 false) (hx false)
  rw [pauli, pauliString, mul_apply_eq_comp, h2, h1]

/-- Operators on a ball have the same expectation in any two states with definite charges and none
of them in the ball. -/
theorem inner_apply_eq_of_noChargeIn {k : ℕ} (hL : 2 * k + 2 ≤ L) {c : ZMod L × ZMod L}
    {S : Finset (ZMod L × ZMod L × Fin 2)} (hS : ∀ e ∈ S, steps (e.1, e.2.1) c ≤ k)
    {O : Register L →L[ℂ] Register L} (hO : SupportedOn S O) {ψ φ : Register L}
    (hψ : IsDefinite ψ) (hφ : IsDefinite φ) (hψ' : NoChargeIn c k ψ) (hφ' : NoChargeIn c k φ) :
    ⟪ψ, O ψ⟫_ℂ = ⟪φ, O φ⟫_ℂ := by
  refine induction_pauli hS hO (P := fun O => ⟪ψ, O ψ⟫_ℂ = ⟪φ, O φ⟫_ℂ) (fun x hx => ?_) ?_
    (fun A B hA hB => ?_) fun a A hA => ?_
  · by_cases h : ∃ t v, pattern L t v ⬝ᵥ x t ≠ 0
    · obtain ⟨t, v, h⟩ := h
      rw [inner_pauli_apply hψ h, inner_pauli_apply hφ h]
    · push Not at h
      rw [hψ'.pauli_apply hL hx h, hφ'.pauli_apply hL hx h, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hψ.1, hφ.1]
  · simp only [zero_apply, inner_zero_right]
  · simp only [add_apply, inner_add_right, hA, hB]
  · simp only [smul_apply, inner_smul_right, hA]

/-- The pattern of a place does not meet both of two balls with room between them. -/
theorem dotProduct_eq_zero_of_far {k : ℕ} {c c' : ZMod L × ZMod L} (hc : 2 * k + 2 ≤ steps c c')
    {t : Bool} {v : ZMod L × ZMod L} {b b' : ZMod L × ZMod L × Fin 2 → ZMod 2}
    (hb : InBall c k b) (hb' : InBall c' k b') (h : pattern L t v ⬝ᵥ b ≠ 0) :
    pattern L t v ⬝ᵥ b' = 0 := by
  by_contra h'
  obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨q', -, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have h1 := inBall_pattern (left_ne_zero_of_mul hq) q' (left_ne_zero_of_mul hq')
  have h2 := hb q (right_ne_zero_of_mul hq)
  have h3 := hb' q' (right_ne_zero_of_mul hq')
  have h4 := steps_triangle c (q.1, q.2.1) c'
  have h5 := steps_triangle (q.1, q.2.1) (q'.1, q'.2.1) c'
  rw [steps_comm c (q.1, q.2.1)] at h4
  rw [steps_comm] at h1
  omega

/-- In a state without charges, operators on two balls with room between them are uncorrelated. -/
theorem inner_apply_apply_of_far {k : ℕ} (hL : 2 * k + 2 ≤ L) {c c' : ZMod L × ZMod L}
    (hc : 2 * k + 2 ≤ steps c c') {S S' : Finset (ZMod L × ZMod L × Fin 2)}
    (hS : ∀ e ∈ S, steps (e.1, e.2.1) c ≤ k) (hS' : ∀ e ∈ S', steps (e.1, e.2.1) c' ≤ k)
    {A B : Register L →L[ℂ] Register L} (hA : SupportedOn S A) (hB : SupportedOn S' B)
    {Ω : Register L} (hΩ : IsChargeFree Ω) :
    ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ := by
  refine induction_pauli hS hA (P := fun A => ⟪Ω, A (B Ω)⟫_ℂ = ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ)
    (fun x hx => ?_) ?_ (fun A A' h h' => ?_) fun a A h => ?_
  · refine induction_pauli hS' hB
      (P := fun B => ⟪Ω, pauli x (B Ω)⟫_ℂ = ⟪Ω, pauli x Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ)
      (fun y hy => ?_) ?_ (fun B B' h h' => ?_) fun a B h => ?_
    · by_cases h : ∃ t v, pattern L t v ⬝ᵥ x t ≠ 0
      · obtain ⟨t, v, h⟩ := h
        have hxy : pauli x * pauli y = bitSign (x false ⬝ᵥ y true) • pauli (x + y) :=
          pauliString_mul _ _ _ _
        rw [inner_pauli_apply hΩ.isDefinite h, zero_mul, ← mul_apply_eq_comp, hxy, smul_apply,
          inner_smul_right, inner_pauli_apply hΩ.isDefinite (t := t) (v := v), mul_zero]
        rwa [Pi.add_apply, dotProduct_add, dotProduct_eq_zero_of_far hc (hx t) (hy t) h, add_zero]
      · push Not at h
        have hX : pauliXString (x true) Ω = Ω :=
          (hΩ.noChargeIn c k).string_apply hL (t := false) (hx true) (h true)
        have hZ : pauliZString (x false) Ω = Ω :=
          (hΩ.noChargeIn c k).string_apply hL (t := true) (hx false) (h false)
        have key (φ : Register L) : ⟪Ω, pauli x φ⟫_ℂ = ⟪Ω, φ⟫_ℂ := by
          rw [pauli, pauliString, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, star_pauliXString, hX,
            ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            star_pauliZString, hZ]
        rw [key, key, inner_self_eq_norm_sq_to_K, hΩ.1]
        simp
    · simp only [zero_apply, map_zero, inner_zero_right, mul_zero]
    · simp only [add_apply, map_add, inner_add_right, h, h', mul_add]
    · simp only [smul_apply, map_smul, inner_smul_right, h]
      ring
  · simp only [zero_apply, inner_zero_right, zero_mul]
  · simp only [add_apply, inner_add_right, h, h', add_mul]
  · simp only [smul_apply, inner_smul_right, h, mul_assoc]

end ComplementaryLemmas.ToricSectors

end
