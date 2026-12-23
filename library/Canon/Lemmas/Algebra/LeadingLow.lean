/-
Combinations of the essential members below a vector, in an algebra reached by lifts.
-/
import Canon.Lemmas.Algebra.LeadingLift

/-!
# Combinations below a vector

In the setting of `Canon.Lemmas.Algebra.LeadingLift`, a family `c` of elements of an algebra
with vectors `vec` in a partially ordered cancellative commutative monoid and a set `ess` of
essential members, the combinations of the essential members with vectors below `v` form the
submodule in which the remainders of the leading terms live.  This file collects what the
arguments by leading terms use about these submodules.

* `Skein.GradedDomain.map_mem_span_image_lt`, `Skein.GradedDomain.pow_apply_mem_span_image_lt`:
  a linear map which adds a vector `ω` to leading terms carries the combinations below `v` to
  combinations below `ω + v`, and its `N`-th power carries them below `N • ω + v`.
* `Skein.GradedDomain.span_image_lt_le_span_image_lt`: when the essential members are members of
  a basis whose degree is at most the degree of their vectors, the combinations below `v` are
  combinations of members of the basis of degree below any bound for the degrees of the vectors
  below `v`.
* `Skein.GradedDomain.deg_nsmul_add`: an additive degree on the vectors of a family closed under
  addition of vectors, evaluated at `N • vec sω + vec s`.
-/

open Submodule

namespace Skein.GradedDomain

section Low

variable {R A ι L V D : Type*} [CommRing R] [Ring A] [Algebra R A]

section Map

variable [AddCommMonoid V] [PartialOrder V] [IsOrderedCancelAddMonoid V]

/-- **A map which adds a vector to leading terms, on combinations below a vector.**  Let `μ` be
a linear map that carries every member `c s` to a multiple of a member with the vector
`ω + vec s`, up to essential members with smaller vectors, every member being a multiple of an
essential member with a vector at most its own.  Then `μ` carries a combination of essential
members with vectors below `v` to one of essential members with vectors below `ω + v`. -/
theorem map_mem_span_image_lt (c : L → A) (vec : L → V) (ess : Set L)
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (μ : A →ₗ[R] A) (ω : V)
    (hμ : ∀ s, ∃ s', vec s' = ω + vec s ∧ ∃ a : R, a ≠ 0 ∧
      μ (c s) - a • c s' ∈ span R (c '' {t | t ∈ ess ∧ vec t < ω + vec s}))
    {v : V} {y : A} (hy : y ∈ span R (c '' {t | t ∈ ess ∧ vec t < v})) :
    μ y ∈ span R (c '' {t | t ∈ ess ∧ vec t < ω + v}) := by
  have hle : span R (c '' {t | t ∈ ess ∧ vec t < v}) ≤
      (span R (c '' {t | t ∈ ess ∧ vec t < ω + v})).comap μ := by
    rw [span_le]
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    obtain ⟨s', hv', a, -, h⟩ := hμ t
    obtain ⟨t', ht', hvt', r, hr⟩ := hess s'
    have hlt : ω + vec t < ω + v := add_lt_add_of_le_of_lt le_rfl ht
    have h1 : μ (c t) = (μ (c t) - a • c s') + a • c s' := by abel
    change μ (c t) ∈ span R (c '' {t | t ∈ ess ∧ vec t < ω + v})
    rw [h1]
    have hsub : {t'' | t'' ∈ ess ∧ vec t'' < ω + vec t} ⊆ {t'' | t'' ∈ ess ∧ vec t'' < ω + v} :=
      fun t'' ht'' => ⟨ht''.1, ht''.2.trans hlt⟩
    refine add_mem (span_mono (Set.image_mono hsub) h) (smul_mem _ _ ?_)
    rw [hr]
    exact smul_mem _ _ (subset_span ⟨t', ⟨ht', lt_of_le_of_lt hvt' (hv' ▸ hlt)⟩, rfl⟩)
  exact hle hy

/-- **The powers of a map which adds a vector to leading terms, on combinations below a
vector.**  In the setting of `Skein.GradedDomain.map_mem_span_image_lt`, the `N`-th power of `μ`
carries a combination of essential members with vectors below `v` to one of essential members
with vectors below `N • ω + v`. -/
theorem pow_apply_mem_span_image_lt (c : L → A) (vec : L → V) (ess : Set L)
    (hess : ∀ s, ∃ t ∈ ess, vec t ≤ vec s ∧ ∃ r : R, c s = r • c t)
    (μ : A →ₗ[R] A) (ω : V)
    (hμ : ∀ s, ∃ s', vec s' = ω + vec s ∧ ∃ a : R, a ≠ 0 ∧
      μ (c s) - a • c s' ∈ span R (c '' {t | t ∈ ess ∧ vec t < ω + vec s}))
    (N : ℕ) {v : V} {y : A} (hy : y ∈ span R (c '' {t | t ∈ ess ∧ vec t < v})) :
    (μ ^ N) y ∈ span R (c '' {t | t ∈ ess ∧ vec t < N • ω + v}) := by
  induction N with
  | zero => rwa [pow_zero, Module.End.one_apply, zero_nsmul, zero_add]
  | succ N ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul', add_assoc]
    exact map_mem_span_image_lt c vec ess hess μ ω hμ ih

end Map

/-- **Combinations below a vector, in a basis.**  Let the essential members of the family `c`
be members of the basis `b`, `c t = b (cls t)`, the degree `d` of the member being at most the
degree of the vector of `t`.  If the vectors below `v` of the essential members have degree
below `δ`, the combinations of the essential members with vectors below `v` are combinations of
members of the basis of degree below `δ`. -/
theorem span_image_lt_le_span_image_lt [LT V] [Preorder D] (b : Module.Basis ι R A) (c : L → A)
    (vec : L → V) (ess : Set L) (cls : L → ι) (hc : ∀ t ∈ ess, c t = b (cls t)) (deg : V → D)
    (d : ι → D) (hd : ∀ t ∈ ess, d (cls t) ≤ deg (vec t)) {v : V} {δ : D}
    (hv : ∀ t ∈ ess, vec t < v → deg (vec t) < δ) :
    span R (c '' {t | t ∈ ess ∧ vec t < v}) ≤ span R (b '' {l | d l < δ}) := by
  rw [span_le]
  rintro _ ⟨t, ⟨hte, hlt⟩, rfl⟩
  exact subset_span ⟨cls t, lt_of_le_of_lt (hd t hte) (hv t hte hlt), (hc t hte).symm⟩

end Low

/-- **The degree of a vector moved `N` times.**  For a family whose vectors are closed under
addition and a degree which is additive on them, the degree of `N • vec sω + vec s` is
`N • deg (vec sω) + deg (vec s)`. -/
theorem deg_nsmul_add {L V D : Type*} [AddMonoid V] [AddMonoid D] (vec : L → V)
    (hsum : ∀ s s', ∃ s'', vec s'' = vec s + vec s') (deg : V → D)
    (hdeg : ∀ s s', deg (vec s + vec s') = deg (vec s) + deg (vec s')) (sω s : L) (N : ℕ) :
    deg (N • vec sω + vec s) = N • deg (vec sω) + deg (vec s) := by
  suffices h : ∃ p, vec p = N • vec sω + vec s ∧
      deg (vec p) = N • deg (vec sω) + deg (vec s) by
    obtain ⟨p, hp, hdp⟩ := h
    rw [← hp, hdp]
  induction N with
  | zero => exact ⟨s, by rw [zero_nsmul, zero_add], by rw [zero_nsmul, zero_add]⟩
  | succ N ih =>
    obtain ⟨p, hp, hdp⟩ := ih
    obtain ⟨p', hp'⟩ := hsum sω p
    refine ⟨p', by rw [hp', hp, succ_nsmul', add_assoc], ?_⟩
    rw [hp', hdeg, hdp, succ_nsmul', add_assoc]

end Skein.GradedDomain
