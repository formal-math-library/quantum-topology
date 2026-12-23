/-
Sheaves of algebras with connection on the projective line.
-/
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Horizontal
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.Derivation

/-!
# An algebra with connection on the projective line is constant

In the setting of `Canon.Lemmas.ClassicalLanglands.Bundle.Pencil`, let `L` be an `R`-algebra, `t`
multiplication by a unit `u`, the charts subalgebras `P`, `Q`, and `δ` a derivation with `δ u = 1`.
Suppose that the sheaf is locally bounded: each element lies in a part bounded as in
`Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Horizontal`, as it does when the sheaf is a union
of vector bundles with connection, for instance the functions on a torsor with connection. Over a
`ℚ`-algebra `R` the sections then form a horizontal subalgebra `V = P ⊓ Q` and `P = V[u]`:
`IsLocallyBoundedConnection.injective_aeval`, `IsLocallyBoundedConnection.mem_range_aeval`,
`IsLocallyBoundedConnection.derivation_aeval`.
-/

noncomputable section

open Polynomial

namespace ClassicalLanglands.Pencil

variable {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] {u : Lˣ} {P Q : Subalgebra R L}
  {δ : Derivation R L L}

variable (R u) in
/-- Multiplication by a unit. -/
abbrev mulEquiv : L ≃ₗ[R] L :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft R (u : L)) (LinearMap.mulLeft R ((u⁻¹ : Lˣ) : L))
    (LinearMap.ext fun x ↦ by simp) (LinearMap.ext fun x ↦ by simp)

/-- Powers of multiplication by a unit. -/
theorem mulEquiv_zpow_apply (n : ℤ) (x : L) : (mulEquiv R u ^ n) x = ((u ^ n : Lˣ) : L) * x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← apply_zpow, ih, add_comm, zpow_add, zpow_one]; simp [mul_assoc]
  | pred n ih =>
    refine (mulEquiv R u).injective ?_
    rw [apply_zpow, sub_add_cancel, ih]
    conv_lhs => rw [show -(n : ℤ) = 1 + (-(n : ℤ) - 1) by omega, zpow_add, zpow_one]
    simp [mul_assoc]

/-- The hypotheses of a connection on a locally bounded sheaf of algebras on the projective
line, in pencil form. -/
structure IsLocallyBoundedConnection (u : Lˣ) (P Q : Subalgebra R L) (δ : Derivation R L L) :
    Prop where
  /-- The coordinate is a function on the first chart. -/
  coord_mem : (u : L) ∈ P
  /-- Its inverse is a function on the second. -/
  inv_mem : ((u⁻¹ : Lˣ) : L) ∈ Q
  /-- The derivation is the derivative in the coordinate. -/
  deriv_coord : δ u = 1
  /-- It keeps the first chart. -/
  deriv_mem : ∀ x ∈ P, δ x ∈ P
  /-- The derivative in the inverse coordinate keeps the second. -/
  sq_mul_deriv_mem : ∀ x ∈ Q, (u : L) * (u * δ x) ∈ Q
  /-- Each element lies in a part stable under the derivation without sections in a negative
  twist. -/
  bot : ∀ x, ∃ (S : Submodule R L) (N : ℕ), x ∈ S ∧ (∀ y ∈ S, δ y ∈ S) ∧
    Subalgebra.toSubmodule P ⊓ S ⊓
      twistChart (mulEquiv R u) (Subalgebra.toSubmodule Q) (N + 1) = ⊥
  /-- Each element lies in a part stable under the coordinate without first cohomology in a
  positive twist. -/
  top : ∀ x, ∃ (S : Submodule R L) (N : ℕ), x ∈ S ∧ (∀ y ∈ S, (u : L) * y ∈ S) ∧
    S ≤ Subalgebra.toSubmodule P ⊔
      twistChart (mulEquiv R u) (Subalgebra.toSubmodule Q) (1 - N)
  /-- A function on the first chart has a pole of finite order at infinity. -/
  exhaustive : ∀ x ∈ P, ∃ n : ℕ, ((u⁻¹ : Lˣ) : L) ^ n * x ∈ Q

namespace IsLocallyBoundedConnection

variable (h : IsLocallyBoundedConnection u P Q δ)
include h

/-- The second chart is stable under the inverse coordinate. -/
theorem symm_mem (x : L) (hx : x ∈ Subalgebra.toSubmodule Q) :
    (mulEquiv R u).symm x ∈ Subalgebra.toSubmodule Q :=
  Q.mul_mem h.inv_mem hx

/-- The first chart is stable under the coordinate. -/
theorem apply_mem (x : L) (hx : x ∈ Subalgebra.toSubmodule P) :
    mulEquiv R u x ∈ Subalgebra.toSubmodule P :=
  P.mul_mem h.coord_mem hx

/-- The Leibniz rule at the coordinate. -/
theorem deriv_mulEquiv (x : L) :
    (δ : L →ₗ[R] L) (mulEquiv R u x) = x + mulEquiv R u ((δ : L →ₗ[R] L) x) := by
  simp [h.deriv_coord, add_comm]

variable [Algebra ℚ R]

/-- No section vanishes at infinity. -/
theorem twistSections_eq_bot :
    twistSections (mulEquiv R u) (Subalgebra.toSubmodule P) (Subalgebra.toSubmodule Q) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨S, N, hxS, hS, hN⟩ := h.bot x
  rw [← Pencil.twistSections_eq_bot (δ := (δ : L →ₗ[R] L)) h.symm_mem h.deriv_mulEquiv
    (fun y (hy : y ∈ Subalgebra.toSubmodule P ⊓ S) ↦ ⟨h.deriv_mem y hy.1, hS y hy.2⟩)
    h.sq_mul_deriv_mem N hN]
  exact ⟨⟨hx.1, hxS⟩, hx.2⟩

/-- No first cohomology after one negative twist. -/
theorem sup_comap_eq_top :
    Subalgebra.toSubmodule P ⊔
      (Subalgebra.toSubmodule Q).comap (mulEquiv R u).toLinearMap = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨S, N, hxS, hS, hN⟩ := h.top x
  exact le_sup_comap (δ := (δ : L →ₗ[R] L)) h.symm_mem h.deriv_mulEquiv h.deriv_mem
    h.sq_mul_deriv_mem h.apply_mem hS N hN hxS

/-- The sections are horizontal. -/
theorem derivation_eq_zero {x : L} (hx : x ∈ P ⊓ Q) : δ x = 0 :=
  delta_eq_zero_of_mem_sections (δ := (δ : L →ₗ[R] L)) h.symm_mem h.sq_mul_deriv_mem
    h.deriv_mulEquiv h.deriv_mem h.twistSections_eq_bot hx

omit h [Algebra ℚ R] in
/-- The evaluation of the pencil is evaluation at the coordinate. -/
theorem evaluation_eq_aeval (p : (↥(P ⊓ Q))[X]) :
    ∃ v : ℕ →₀ sections (Subalgebra.toSubmodule P) (Subalgebra.toSubmodule Q),
      evaluation (t := mulEquiv R u) v = aeval (u : L) p ∧ (v = 0 → p = 0) := by
  refine ⟨∑ i ∈ p.support, Finsupp.single i ⟨(p.coeff i : L), (p.coeff i).2⟩, ?_, fun hv ↦ ?_⟩
  · rw [map_sum, aeval_def, eval₂_eq_sum, sum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evaluation_single, ← zpow_natCast (mulEquiv R u), mulEquiv_zpow_apply, zpow_natCast,
      Units.val_pow_eq_pow_val, mul_comm]
    rfl
  · refine Polynomial.ext fun i ↦ ?_
    by_cases hi : i ∈ p.support
    · have := congrArg (fun w ↦ ((w : ℕ →₀ sections (Subalgebra.toSubmodule P)
        (Subalgebra.toSubmodule Q)) i : L)) hv
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hi] at this
      exact Subtype.ext (by simpa using this)
    · simpa [mem_support_iff] using hi

/-- Evaluation at the coordinate is injective on polynomials with horizontal coefficients. -/
theorem injective_aeval : Function.Injective (aeval (R := ↥(P ⊓ Q)) (u : L)) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp ↦ ?_
  obtain ⟨v, hv, hv0⟩ := evaluation_eq_aeval (u := u) p
  refine hv0 ((bijective_codRestrict_evaluation (t := mulEquiv R u) h.symm_mem h.apply_mem
    h.twistSections_eq_bot h.sup_comap_eq_top ?_).injective ?_)
  · intro x hx
    obtain ⟨n, hn⟩ := h.exhaustive x hx
    refine ⟨n, ?_⟩
    rw [show (mulEquiv R u).symm = (mulEquiv R u)⁻¹ from rfl, inv_pow, ← zpow_natCast,
      ← zpow_neg, mulEquiv_zpow_apply, zpow_neg, zpow_natCast, ← inv_pow]
    simpa using hn
  · exact Subtype.ext (by simpa [hp] using hv)

/-- The first chart is the algebra of polynomials in the coordinate over the sections. -/
theorem mem_range_aeval {x : L} : x ∈ Set.range (aeval (R := ↥(P ⊓ Q)) (u : L)) ↔ x ∈ P := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact P.add_mem hp hq
    | monomial i a =>
      rw [aeval_monomial]
      exact P.mul_mem a.2.1 (P.pow_mem h.coord_mem i)
  · obtain ⟨v, hv⟩ := surjective_evaluation (t := mulEquiv R u) h.apply_mem h.symm_mem
      h.sup_comap_eq_top (fun x hx ↦ by
        obtain ⟨n, hn⟩ := h.exhaustive x hx
        refine ⟨n, ?_⟩
        rw [show (mulEquiv R u).symm = (mulEquiv R u)⁻¹ from rfl, inv_pow, ← zpow_natCast,
          ← zpow_neg, mulEquiv_zpow_apply, zpow_neg, zpow_natCast, ← inv_pow]
        simpa using hn) hx
    refine ⟨∑ i ∈ v.support, monomial i ⟨(v i : L), (v i).2⟩, ?_⟩
    rw [← hv]
    conv_rhs => rw [← v.sum_single, Finsupp.sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evaluation_single, aeval_monomial, ← zpow_natCast (mulEquiv R u), mulEquiv_zpow_apply,
      zpow_natCast, Units.val_pow_eq_pow_val, mul_comm]
    rfl

/-- The derivation is the derivative of the polynomial. -/
theorem derivation_aeval (p : (↥(P ⊓ Q))[X]) :
    δ (aeval (u : L) p) = aeval (u : L) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial i a =>
    rw [aeval_monomial, δ.leibniz, δ.leibniz_pow, h.deriv_coord,
      show δ (algebraMap (↥(P ⊓ Q)) L a) = 0 from h.derivation_eq_zero a.2, derivative_monomial,
      aeval_monomial]
    simp [nsmul_eq_mul]
    ring

end IsLocallyBoundedConnection

end ClassicalLanglands.Pencil
