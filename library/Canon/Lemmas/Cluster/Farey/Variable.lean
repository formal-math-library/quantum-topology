/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Length
import Canon.RingTheory.ClusterAlgebra.ExchangePattern

/-!
# Cluster variables and coefficients of pairs of tagged cusps

Given a value of the positive elements in a field and in a coefficient semifield that agree on
monomials, the cluster variable of a pair of tagged cusps is the value of its length in the
field divided by that in the semifield, and the coefficient of a quadrilateral is the semifield
value of its cross ratio.  Both are independent of representatives and invariant under deck
transformations.  For a crossing quadruple they satisfy the exchange relation, and the
coefficients of the neighbouring quadrilaterals satisfy the mutation rule: these are the
Plücker relation read in the field and in the semifield.

## Main definitions

* `Cluster.Farey.Chart.Evaluation`: compatible values in a field and in a semifield.
* `Cluster.Farey.Chart.Evaluation.clusterVar`, `coefficient`.

## Main results

* `Cluster.Farey.Chart.Evaluation.clusterVar_mul_clusterVar`: the exchange relation.
* `Cluster.Farey.Chart.Evaluation.coefficient_flip_swap`, `coefficient_flip_left`,
  `coefficient_flip_right`: the mutation of coefficients.
* `Cluster.Farey.Chart.natAbs_intLength_eq_one_of_clusterVar_eq`: the criterion for a variable to be
  that of an edge.
-/

namespace Cluster.Farey.Chart

open ClusterAlgebra

variable {D L : Type*} [Field L] (C : Chart D L)

/-- Values of the positive elements in a coefficient semifield and in a field, additive and
multiplicative, agreeing on monomials through the map `coeff` of the semifield into the field;
in the semifield the variables of darts have the value one. -/
structure Evaluation (P F : Type*) [CoefficientSemifield P] [Field F] where
  /-- The map of the coefficient group into the field. -/
  coeff : P →* F
  /-- The value in the semifield. -/
  toP : L → P
  /-- The value in the field. -/
  toF : L → F
  toP_add : ∀ {a b}, a ∈ C.pos → b ∈ C.pos → toP (a + b) = toP a + toP b
  toP_mul : ∀ {a b}, a ∈ C.pos → b ∈ C.pos → toP (a * b) = toP a * toP b
  toF_add : ∀ {a b}, a ∈ C.pos → b ∈ C.pos → toF (a + b) = toF a + toF b
  toF_mul : ∀ {a b}, a ∈ C.pos → b ∈ C.pos → toF (a * b) = toF a * toF b
  toF_ne_zero : ∀ {a}, a ∈ C.pos → toF a ≠ 0
  toF_mono : ∀ {m}, m ∈ C.mono → toF m = coeff (toP m)
  toP_x : ∀ d, toP (C.x d) = 1

namespace Evaluation

variable {C} {P F : Type*} [CoefficientSemifield P] [Field F] (E : C.Evaluation P F)

/-- The image of a coefficient in the field is not zero. -/
theorem coeff_ne_zero (a : P) : E.coeff a ≠ 0 :=
  ((Group.isUnit a).map E.coeff).ne_zero

/-- The normalised value in the field of a positive element. -/
noncomputable def normalized (a : L) : F :=
  E.toF a / E.coeff (E.toP a)

/-- The normalised value is multiplicative. -/
theorem normalized_mul {a b : L} (ha : a ∈ C.pos) (hb : b ∈ C.pos) :
    E.normalized (a * b) = E.normalized a * E.normalized b := by
  rw [normalized, E.toF_mul ha hb, E.toP_mul ha hb, map_mul, ← div_mul_div_comm]
  rfl

/-- The normalised value of a monomial is one. -/
theorem normalized_mono {m : L} (hm : m ∈ C.mono) : E.normalized m = 1 := by
  rw [normalized, E.toF_mono hm, div_self (E.coeff_ne_zero _)]

/-- The cluster variable of a pair of tagged cusps. -/
noncomputable def clusterVar (d : D) (p q : Tagged) : F :=
  E.normalized (C.length d p q)

/-- The coefficient of the quadrilateral `p q r s` at its diagonal `p r`. -/
noncomputable def coefficient (d : D) (p q r s : Tagged) : P :=
  E.toP (C.length d p q) * E.toP (C.length d r s) /
    (E.toP (C.length d p s) * E.toP (C.length d q r))

/-- The cluster variable is symmetric. -/
theorem clusterVar_comm (d : D) (p q : Tagged) : E.clusterVar d q p = E.clusterVar d p q := by
  rw [Evaluation.clusterVar, Evaluation.clusterVar, C.length_comm]

/-- The coefficient does not change under the half turn of the quadrilateral. -/
theorem coefficient_half_turn (d : D) (p q r s : Tagged) :
    E.coefficient d r s p q = E.coefficient d p q r s := by
  simp only [coefficient]
  rw [C.length_comm d q r, C.length_comm d p s, mul_comm (E.toP (C.length d r s)),
    mul_comm (E.toP (C.length d p s))]

/-- The coefficient of the flipped quadrilateral is the inverse. -/
theorem coefficient_flip_swap (d : D) (p q r s : Tagged) :
    E.coefficient d q r s p = (E.coefficient d p q r s)⁻¹ := by
  simp only [coefficient]
  rw [C.length_comm d p s, C.length_comm d p q, inv_div,
    mul_comm (E.toP (C.length d q r)) (E.toP (C.length d p s))]

section

variable [Finite D]

/-- Renaming one cusp does not change the variable. -/
theorem clusterVar_congr {d : D} {p p' q : Tagged} (h : SameTagged p p') (hpq : Apart p q) :
    E.clusterVar d p' q = E.clusterVar d p q := by
  obtain ⟨ε, -, m, hm, hall⟩ := h.exists_length_eq (C := C) d
  rw [Evaluation.clusterVar, (hall q).1, E.normalized_mul (C.mono_le hm) (C.length_mem hpq),
    E.normalized_mono hm, one_mul]
  rfl

/-- Deck transformations do not change variables. -/
theorem clusterVar_translate {d : D} {γ : List Move} (hγ : C.dest d γ = d) {p q : Tagged}
    (h : Apart p q) : E.clusterVar d (translate γ p) (translate γ q) = E.clusterVar d p q := by
  obtain ⟨m, hm, hall⟩ : ∃ m ∈ C.mono, ∀ p q, C.length d (translate γ p) (translate γ q) =
      m * C.length d p q ∧ True :=
    ⟨_, C.weight_mem d γ, fun p q => ⟨(C.length_translate d hγ p q).1, trivial⟩⟩
  rw [Evaluation.clusterVar, (hall p q).1, E.normalized_mul (C.mono_le hm) (C.length_mem h),
    E.normalized_mono hm, one_mul]
  rfl

/-- Renaming the first cusp does not change the coefficient. -/
theorem coefficient_congr {d : D} {p p' q r s : Tagged} (h : SameTagged p p') (hpq : Apart p q)
    (hps : Apart p s) : E.coefficient d p' q r s = E.coefficient d p q r s := by
  obtain ⟨ε, -, m, hm, hall⟩ := h.exists_length_eq (C := C) d
  simp only [coefficient, (hall q).1, (hall s).1, E.toP_mul (C.mono_le hm) (C.length_mem hpq),
    E.toP_mul (C.mono_le hm) (C.length_mem hps)]
  rw [mul_assoc, mul_assoc, mul_div_mul_left_eq_div]

/-- Deck transformations do not change coefficients. -/
theorem coefficient_translate {d : D} {γ : List Move} (hγ : C.dest d γ = d) {p q r s : Tagged}
    (hpq : Apart p q) (hrs : Apart r s) (hps : Apart p s) (hqr : Apart q r) :
    E.coefficient d (translate γ p) (translate γ q) (translate γ r) (translate γ s) =
      E.coefficient d p q r s := by
  obtain ⟨m, hm, hall⟩ : ∃ m ∈ C.mono, ∀ p q, C.length d (translate γ p) (translate γ q) =
      m * C.length d p q ∧ True :=
    ⟨_, C.weight_mem d γ, fun p q => ⟨(C.length_translate d hγ p q).1, trivial⟩⟩
  simp only [coefficient, (hall p q).1, (hall r s).1, (hall p s).1, (hall q r).1,
    E.toP_mul (C.mono_le hm) (C.length_mem hpq), E.toP_mul (C.mono_le hm) (C.length_mem hrs),
    E.toP_mul (C.mono_le hm) (C.length_mem hps), E.toP_mul (C.mono_le hm) (C.length_mem hqr)]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (E.toP m) (E.toP (C.length d p s)),
    mul_div_mul_left_eq_div]

omit [Finite D] in
/-- The cusps of a crossing quadruple are at different places. -/
theorem Crosses.apart {d : D} {p q r s : Tagged} (h : C.Crosses d p q r s) :
    Apart p q ∧ Apart r s ∧ Apart p s ∧ Apart q r ∧ Apart p r ∧ Apart q s := by
  have key : ∀ {a b : Tagged}, C.intLength d a b ≠ 0 → Apart a b := by
    intro a b hab h0
    apply hab
    rw [intLength, C.intVec_eq, C.intVec_eq]
    simp only [det₂] at h0 ⊢
    linear_combination C.mult d a * C.mult d b * h0
  obtain ⟨h1, h2⟩ := h
  refine ⟨key ?_, key ?_, key ?_, key ?_, key ?_, key ?_⟩ <;> intro h0 <;>
    simp only [h0, mul_zero, zero_mul, lt_irrefl] at h1 h2

/-- **The exchange relation** of a crossing quadruple. -/
theorem clusterVar_mul_clusterVar {d : D} {p q r s : Tagged} (h : C.Crosses d p q r s) :
    E.clusterVar d p r * E.clusterVar d q s =
      (E.coeff (E.coefficient d p q r s) * (E.clusterVar d p q * E.clusterVar d r s) +
        E.clusterVar d p s * E.clusterVar d q r) / E.coeff (E.coefficient d p q r s + 1) := by
  obtain ⟨hpq, hrs, hps, hqr, hpr, hqs⟩ := Crosses.apart h
  have key := C.length_plucker h
  have mA := C.pos.mul_mem (C.length_mem (d := d) hpq) (C.length_mem (d := d) hrs)
  have mB := C.pos.mul_mem (C.length_mem (d := d) hps) (C.length_mem (d := d) hqr)
  have hprod : E.clusterVar d p r * E.clusterVar d q s =
      E.normalized (C.length d p q * C.length d r s + C.length d p s * C.length d q r) := by
    rw [Evaluation.clusterVar, Evaluation.clusterVar,
      ← E.normalized_mul (C.length_mem hpr) (C.length_mem hqs), key]
  have hP : E.toP (C.length d p q * C.length d r s + C.length d p s * C.length d q r) =
      (E.coefficient d p q r s + 1) * (E.toP (C.length d p s) * E.toP (C.length d q r)) := by
    rw [E.toP_add mA mB, E.toP_mul (C.length_mem hpq) (C.length_mem hrs),
      E.toP_mul (C.length_mem hps) (C.length_mem hqr), CoefficientSemifield.add_mul, one_mul,
      coefficient, div_mul_cancel]
  rw [hprod, normalized, hP, E.toF_add mA mB, E.toF_mul (C.length_mem hpq) (C.length_mem hrs),
    E.toF_mul (C.length_mem hps) (C.length_mem hqr)]
  simp only [Evaluation.clusterVar, normalized, coefficient, map_mul]
  rw [map_div, map_mul, map_mul]
  have := E.coeff_ne_zero (E.toP (C.length d p q))
  have := E.coeff_ne_zero (E.toP (C.length d r s))
  have := E.coeff_ne_zero (E.toP (C.length d p s))
  have := E.coeff_ne_zero (E.toP (C.length d q r))
  field_simp

/-- The mutation of the coefficient at the side `p q`, with third cusp `t` beyond it. -/
theorem coefficient_flip_left {d : D} {p q r s t : Tagged} (h : C.Crosses d p q r s) :
    E.coefficient d p t q s = E.coefficient d p t q r * (E.coefficient d p q r s + 1) := by
  obtain ⟨hpq, hrs, hps, hqr, hpr, hqs⟩ := Crosses.apart h
  have key : E.toP (C.length d p r) * E.toP (C.length d q s) =
      (E.coefficient d p q r s + 1) * (E.toP (C.length d p s) * E.toP (C.length d q r)) := by
    rw [← E.toP_mul (C.length_mem hpr) (C.length_mem hqs), C.length_plucker h,
      E.toP_add (C.pos.mul_mem (C.length_mem hpq) (C.length_mem hrs))
        (C.pos.mul_mem (C.length_mem hps) (C.length_mem hqr)),
      E.toP_mul (C.length_mem hpq) (C.length_mem hrs),
      E.toP_mul (C.length_mem hps) (C.length_mem hqr), CoefficientSemifield.add_mul, one_mul,
      coefficient, div_mul_cancel]
  rw [← div_eq_iff_eq_mul] at key
  rw [← key]
  simp only [coefficient]
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  ac_rfl

/-- The mutation of the coefficient at the side `q r`, with third cusp `t` beyond it. -/
theorem coefficient_flip_right {d : D} {p q r s t : Tagged} (h : C.Crosses d p q r s) :
    E.coefficient d q t r s = E.coefficient d q t r p *
      (E.coefficient d p q r s / (E.coefficient d p q r s + 1)) := by
  obtain ⟨hpq, hrs, hps, hqr, hpr, hqs⟩ := Crosses.apart h
  have key : E.toP (C.length d p r) * E.toP (C.length d q s) =
      (E.coefficient d p q r s + 1) * (E.toP (C.length d p s) * E.toP (C.length d q r)) := by
    rw [← E.toP_mul (C.length_mem hpr) (C.length_mem hqs), C.length_plucker h,
      E.toP_add (C.pos.mul_mem (C.length_mem hpq) (C.length_mem hrs))
        (C.pos.mul_mem (C.length_mem hps) (C.length_mem hqr)),
      E.toP_mul (C.length_mem hpq) (C.length_mem hrs),
      E.toP_mul (C.length_mem hps) (C.length_mem hqr), CoefficientSemifield.add_mul, one_mul,
      coefficient, div_mul_cancel]
  rw [← div_eq_iff_eq_mul] at key
  rw [← key]
  simp only [coefficient]
  rw [C.length_comm d p q, C.length_comm d p r, div_div_div_eq, div_mul_div_comm,
    div_eq_div_iff_mul_eq_mul]
  ac_rfl

end

end Evaluation

/-- A comparison with an edge: if the value in `ℚ` of the normalised length is one, the integer
determinant is a unit. -/
theorem natAbs_intLength_eq_one_of_clusterVar_eq [Finite D] {P F : Type*} [CoefficientSemifield P]
    [Field F] (E : C.Evaluation P F) {d : D} {p q : Tagged} (h : Apart p q)
    {a : L} (ha : a ∈ C.pos) (hva : C.pos.value a = 1)
    (hν : ∀ {a b : L}, a ∈ C.pos → b ∈ C.pos → E.normalized a = E.normalized b →
      C.pos.value a = C.pos.value b)
    (heq : E.clusterVar d p q = E.normalized a) : (C.intLength d p q).natAbs = 1 := by
  have := hν (C.length_mem h) ha heq
  rw [C.value_length h, hva] at this
  exact_mod_cast this

end Cluster.Farey.Chart
