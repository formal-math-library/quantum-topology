import Canon.RepresentationTheory.FiniteGroup.RepresentationType
import Mathlib.RingTheory.AdjoinRoot

/-!
# Ranks that tell strings from bands

For a module over `k[Cₚ × Cₚ]` the ranks of `a - 1` and `b - 1` depend only on its isomorphism
class. On `E_{f,n}`, with `f` irreducible and not associated to `X`, both are half the dimension.
On `E_{0,n}` and `E_{∞,n}`, whose diagrams are open zigzags, one of them is smaller, and the modules
`M_{2n+1}`, `W_{2n+1}` have odd dimension. So none of these is isomorphic to a module `E_{f,n}`.
-/

open Polynomial Representation

noncomputable section

universe u

namespace ComplementaryLemmas.StringModule

section General

variable {k G V W : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- The rank of `g - 1` is the same on isomorphic representations. -/
theorem finrank_range_sub_one_eq (e : ρ.Equiv σ) (g : G) :
    Module.finrank k (LinearMap.range (ρ g - 1)) =
      Module.finrank k (LinearMap.range (σ g - 1)) := by
  have h : (LinearMap.range (ρ g - 1)).map (e.toLinearEquiv : V →ₗ[k] W) =
      LinearMap.range (σ g - 1) := by
    have hc : (e.toLinearEquiv : V →ₗ[k] W) ∘ₗ (ρ g - 1) =
        (σ g - 1) ∘ₗ (e.toLinearEquiv : V →ₗ[k] W) := by
      have h0 := e.isIntertwining' g
      rw [LinearMap.comp_sub, LinearMap.sub_comp]
      exact congrArg₂ _ h0 rfl
    rw [← LinearMap.range_comp, hc, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [← h]
  exact (e.toLinearEquiv.submoduleMap _).finrank_eq

end General

section TopSocle

variable (k : Type u) [Field k] (p : ℕ) [CharP k p] {T S : Type u} [AddCommGroup T] [Module k T]
  [AddCommGroup S] [Module k S] (α β : T →ₗ[k] S)

/-- The rank of the map `u ↦ (0, γ u)` on `T × S` is that of `γ`. -/
theorem finrank_range_inr_comp_fst (γ : T →ₗ[k] S) :
    Module.finrank k (LinearMap.range (LinearMap.inr k T S ∘ₗ γ ∘ₗ LinearMap.fst k T S)) =
      Module.finrank k (LinearMap.range γ) := by
  rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top γ
    (LinearMap.range_eq_top.2 LinearMap.fst_surjective)]
  exact (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq.symm

/-- On the module with top `T` and socle `S` given by `α` and `β`, `a - 1` has the rank of `α`. -/
theorem finrank_range_ofTopSocle_a :
    Module.finrank k (LinearMap.range (ofTopSocle k p α β (Multiplicative.ofAdd (1, 0)) - 1)) =
      Module.finrank k (LinearMap.range α) := by
  rw [← finrank_range_inr_comp_fst k α, show ofTopSocle k p α β (Multiplicative.ofAdd (1, 0)) - 1 =
      LinearMap.inr k T S ∘ₗ α ∘ₗ LinearMap.fst k T S from
    LinearMap.ext fun x => by simp [ofTopSocle]]

/-- On the module with top `T` and socle `S` given by `α` and `β`, `b - 1` has the rank of `β`. -/
theorem finrank_range_ofTopSocle_b :
    Module.finrank k (LinearMap.range (ofTopSocle k p α β (Multiplicative.ofAdd (0, 1)) - 1)) =
      Module.finrank k (LinearMap.range β) := by
  rw [← finrank_range_inr_comp_fst k β, show ofTopSocle k p α β (Multiplicative.ofAdd (0, 1)) - 1 =
      LinearMap.inr k T S ∘ₗ β ∘ₗ LinearMap.fst k T S from
    LinearMap.ext fun x => by simp [ofTopSocle]]

end TopSocle

section Polynomial

variable {k : Type u} [Field k] {f : k[X]}

/-- `k[X]/(fⁿ)` is finite-dimensional for `f ≠ 0`. -/
theorem finite_quotient_pow (hf : f ≠ 0) (n : ℕ) :
    Module.Finite k (k[X] ⧸ Ideal.span {f ^ n}) :=
  (AdjoinRoot.powerBasis (pow_ne_zero n hf)).finite

/-- For `f` irreducible and not associated to `X`, `X` is a unit of `k[X]/(fⁿ)`. -/
theorem isUnit_mk_X (hf : Irreducible f) (hX : ¬ Associated f X) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f ^ n}) X) := by
  have hc : IsCoprime (X : k[X]) (f ^ n) :=
    (((irreducible_X.coprime_iff_not_dvd).2 fun h =>
      hX ((irreducible_X.dvd_irreducible_iff_associated hf).1 h).symm)).pow_right
  obtain ⟨a, b, hab⟩ := hc
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ a) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨-b, by linear_combination hab⟩

/-- `X` is not a unit of `k[X]/(Xⁿ)` for `n ≥ 1`. -/
theorem not_isUnit_mk_X {n : ℕ} (hn : 0 < n) :
    ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ n}) X) := by
  intro h
  have h0 : IsUnit (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ n}) X ^ n) := h.pow n
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    isUnit_zero_iff, ← map_zero (Ideal.Quotient.mk _), ← map_one (Ideal.Quotient.mk _),
    Ideal.Quotient.eq, Ideal.mem_span_singleton, zero_sub, dvd_neg, ← isUnit_iff_dvd_one,
    isUnit_pow_iff hn.ne'] at h0
  exact not_isUnit_X h0

/-- Multiplication by `x` on a finite-dimensional commutative algebra has full rank exactly when
`x` is a unit. -/
theorem finrank_range_mulLeft_eq_iff {A : Type*} [CommRing A] [Algebra k A] [Module.Finite k A]
    (x : A) : Module.finrank k (LinearMap.range (LinearMap.mulLeft k x)) = Module.finrank k A ↔
      IsUnit x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq h) 1
    exact IsUnit.of_mul_eq_one y hy
  · have hs : Function.Surjective (LinearMap.mulLeft k x) := fun y =>
      ⟨(h.unit⁻¹ : Aˣ) * y, by
        rw [LinearMap.mulLeft_apply, ← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
    rw [LinearMap.range_eq_top.2 hs, finrank_top]

end Polynomial

section Band

variable {k : Type u} [Field k] {p : ℕ} [CharP k p] {V : Type u} [AddCommGroup V] [Module k V]
  {ρ : Representation k (Multiplicative (ZMod p × ZMod p)) V} {f : k[X]} {n : ℕ}

/-- On a module isomorphic to `E_{f,n}`, `f` irreducible and not associated to `X`, both `a - 1`
and `b - 1` have half the dimension as rank: the diagram is a closed loop. -/
theorem two_mul_finrank_range_sub_one (hf : Irreducible f) (hX : ¬ Associated f X)
    (e : ρ.Equiv (bandModule k p f n)) :
    2 * Module.finrank k (LinearMap.range (ρ (Multiplicative.ofAdd (1, 0)) - 1)) =
        Module.finrank k V ∧
      2 * Module.finrank k (LinearMap.range (ρ (Multiplicative.ofAdd (0, 1)) - 1)) =
        Module.finrank k V := by
  have := finite_quotient_pow hf.ne_zero n
  rw [finrank_range_sub_one_eq e, finrank_range_sub_one_eq e, e.toLinearEquiv.finrank_eq,
    bandModule, finrank_range_ofTopSocle_a, finrank_range_ofTopSocle_b, Module.finrank_prod,
    (finrank_range_mulLeft_eq_iff _).2 (isUnit_mk_X hf hX n), LinearMap.range_id, finrank_top]
  omega

/-- On a module isomorphic to `E_{0,n}`, `n ≥ 1`, the rank of `b - 1` is less than half the
dimension: the diagram is an open zigzag. -/
theorem two_mul_finrank_range_sub_one_lt (hn : 0 < n) (e : ρ.Equiv (bandModule k p X n)) :
    2 * Module.finrank k (LinearMap.range (ρ (Multiplicative.ofAdd (0, 1)) - 1)) <
      Module.finrank k V := by
  have := finite_quotient_pow (k := k) X_ne_zero n
  have h := lt_of_le_of_ne (Submodule.finrank_le (LinearMap.range (LinearMap.mulLeft k
    (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ n}) X))))
      fun h => not_isUnit_mk_X hn ((finrank_range_mulLeft_eq_iff _).1 h)
  rw [finrank_range_sub_one_eq e, e.toLinearEquiv.finrank_eq, bandModule,
    finrank_range_ofTopSocle_b, Module.finrank_prod]
  omega

/-- On a module isomorphic to `E_{∞,n}`, `n ≥ 1`, the rank of `a - 1` is less than half the
dimension: the diagram is an open zigzag. -/
theorem two_mul_finrank_range_sub_one_lt_infty (hn : 0 < n)
    (e : ρ.Equiv (bandModuleInfty k p n)) :
    2 * Module.finrank k (LinearMap.range (ρ (Multiplicative.ofAdd (1, 0)) - 1)) <
      Module.finrank k V := by
  have := finite_quotient_pow (k := k) X_ne_zero n
  have h := lt_of_le_of_ne (Submodule.finrank_le (LinearMap.range (LinearMap.mulLeft k
    (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ n}) X))))
      fun h => not_isUnit_mk_X hn ((finrank_range_mulLeft_eq_iff _).1 h)
  rw [finrank_range_sub_one_eq e, e.toLinearEquiv.finrank_eq, bandModuleInfty,
    finrank_range_ofTopSocle_a, Module.finrank_prod]
  omega

/-- No module is both `E_{f,m}`, `f` irreducible and not associated to `X`, and one of `E_{0,n}`,
`E_{∞,n}` with `n ≥ 1`. -/
theorem isEmpty_equiv_bandModule (hf : Irreducible f) (hX : ¬ Associated f X) {m : ℕ}
    (e : ρ.Equiv (bandModule k p f m)) (hn : 0 < n) :
    IsEmpty (ρ.Equiv (bandModule k p X n)) ∧ IsEmpty (ρ.Equiv (bandModuleInfty k p n)) := by
  obtain ⟨ha, hb⟩ := two_mul_finrank_range_sub_one hf hX e
  exact ⟨⟨fun e' => (two_mul_finrank_range_sub_one_lt hn e').ne hb⟩,
    ⟨fun e' => (two_mul_finrank_range_sub_one_lt_infty hn e').ne ha⟩⟩

end Band

end ComplementaryLemmas.StringModule
