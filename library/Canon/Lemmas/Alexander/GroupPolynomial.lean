import Canon.Lemmas.Alexander.Module
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Alexander polynomials of groups

The predicate `Alexander.IsAlexanderPolynomial C Δ` on a space `C` only depends on the fundamental
group of `C`. This file isolates the condition on the group,
`Alexander.IsAlexanderPolynomialOfGroup G Δ`, and proves its first properties: invariance under
isomorphisms of groups and under `T ↦ T⁻¹`, the value on the infinite cyclic group (the units),
the absence of Alexander polynomials for trivial groups, and uniqueness up to units and
`T ↦ T⁻¹`.
-/

open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- The Laurent polynomial `Δ` is an Alexander polynomial of the group `G`: some surjective
homomorphism `φ` from `G` onto the infinite cyclic group has the commutator subgroup of `G` as
its kernel, and `Δ` is an order of the Alexander module of `(G, φ)`. A space has the Alexander
polynomials of its fundamental group. -/
def IsAlexanderPolynomialOfGroup (G : Type*) [Group G] (Δ : ℤ[T;T⁻¹]) : Prop :=
  ∃ (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ),
    φ.ker = commutator G ∧ _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ

/-- A space has the Alexander polynomials of its fundamental group at some base point. -/
theorem isAlexanderPolynomial_iff_exists (C : Type*) [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial C Δ ↔
      PathConnectedSpace C ∧ ∃ x : C, IsAlexanderPolynomialOfGroup (FundamentalGroup C x) Δ :=
  Iff.rfl

/-- An isomorphism of groups carries the commutator subgroup to the commutator subgroup. -/
theorem map_commutator_mulEquiv {H : Type*} [Group H] (e : G ≃* H) :
    (commutator G).map e.toMonoidHom = commutator H := by
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top.mpr e.surjective]
  rfl

/-- Isomorphic groups have the same Alexander polynomials. -/
theorem IsAlexanderPolynomialOfGroup.congr {H : Type*} [Group H] (e : G ≃* H) {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialOfGroup G Δ) : IsAlexanderPolynomialOfGroup H Δ := by
  obtain ⟨φ, hφ, hker, hΔ⟩ := h
  have hψ : Function.Surjective (φ.comp e.symm.toMonoidHom) := hφ.comp e.symm.surjective
  refine ⟨φ.comp e.symm.toMonoidHom, hψ, ?_, ?_⟩
  · rw [← map_commutator_mulEquiv e, ← hker]
    ext x
    simp [MonoidHom.mem_ker]
  · refine (isOrder_congr φ hφ _ hψ e ?_ Δ).1 hΔ
    ext x
    simp

/-- The Alexander polynomials of a group are stable under the involution `T ↦ T⁻¹`. -/
theorem IsAlexanderPolynomialOfGroup.invert {Δ : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialOfGroup G Δ) :
    IsAlexanderPolynomialOfGroup G (LaurentPolynomial.invert Δ) := by
  obtain ⟨φ, hφ, hker, hΔ⟩ := h
  refine ⟨φ⁻¹, surjective_inv hφ, (ker_inv φ).trans hker, ?_⟩
  refine (isOrder_inv_iff φ hφ (surjective_inv hφ) (LaurentPolynomial.invert Δ)).1 ?_
  rwa [involutive_invert Δ]

/-- A group isomorphic to the infinite cyclic group has the units of `ℤ[T;T⁻¹]` as its Alexander
polynomials. -/
theorem isAlexanderPolynomialOfGroup_iff_isUnit_of_mulEquiv (e : G ≃* Multiplicative ℤ)
    (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomialOfGroup G Δ ↔ IsUnit Δ := by
  have hcomm : commutator G = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
    intro g
    rw [Subgroup.mem_center_iff]
    intro h
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have hsub : ∀ (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ),
      φ.ker = commutator G → Subsingleton (Alexander.Module φ hφ) := by
    intro φ hφ hker
    have h1 : Subsingleton φ.ker := by
      rw [hker, hcomm]
      infer_instance
    refine ⟨fun x y => ?_⟩
    induction x using Module.induction_on with
    | h k =>
      induction y using Module.induction_on with
      | h l => rw [Subsingleton.elim k l]
  constructor
  · rintro ⟨φ, hφ, hker, hΔ⟩
    have := hsub φ hφ hker
    exact hΔ.isUnit_of_subsingleton
  · intro hΔ
    have hker : e.toMonoidHom.ker = commutator G := by
      rw [hcomm]
      exact (MonoidHom.ker_eq_bot_iff _).2 e.injective
    have := hsub e.toMonoidHom e.surjective hker
    exact ⟨e.toMonoidHom, e.surjective, hker,
      (_root_.Module.isOrder_iff_isUnit_of_subsingleton).2 hΔ⟩

/-- A group without a surjection onto the infinite cyclic group, for instance a trivial group,
has no Alexander polynomial. -/
theorem not_isAlexanderPolynomialOfGroup_of_subsingleton [Subsingleton G] (Δ : ℤ[T;T⁻¹]) :
    ¬ IsAlexanderPolynomialOfGroup G Δ := by
  rintro ⟨φ, hφ, -, -⟩
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
  rw [Subsingleton.elim g 1, map_one] at hg
  exact absurd (congrArg Multiplicative.toAdd hg) (by decide)

/-- Two surjections of a group onto the infinite cyclic group with the same kernel are equal or
inverse to each other. -/
theorem eq_or_eq_inv_of_ker_eq {φ ψ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hψ : Function.Surjective ψ) (h : φ.ker = ψ.ker) : ψ = φ ∨ ψ = φ⁻¹ := by
  have key : ∀ {α β : G →* Multiplicative ℤ}, Function.Surjective α → α.ker = β.ker →
      ∃ m : ℤ, ∀ x, β x = α x ^ m := by
    intro α β hα hk
    obtain ⟨g, hg⟩ := hα (Multiplicative.ofAdd 1)
    refine ⟨(β g).toAdd, fun x => ?_⟩
    have hx : x * g ^ (-(α x).toAdd) ∈ α.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, hg, ← ofAdd_zsmul, smul_eq_mul, mul_one,
        ofAdd_neg, ofAdd_toAdd, mul_inv_cancel]
    rw [hk, MonoidHom.mem_ker, map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg]
      at hx
    rw [hx]
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  obtain ⟨m, hm⟩ := key hφ h
  obtain ⟨m', hm'⟩ := key hψ h.symm
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd 1)
  have h1 : m * m' = 1 := by
    have := hm' g
    rw [hm g, hg, ← zpow_mul] at this
    have h2 := congrArg Multiplicative.toAdd this
    simpa using h2.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · left
    ext x
    rw [hm x, zpow_one]
  · right
    ext x
    rw [hm x, zpow_neg_one, MonoidHom.inv_apply]

/-- Two orders of one module over a domain are associated. -/
theorem associated_of_isOrder {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [_root_.Module R M] {d d' : R} (h : _root_.Module.IsOrderB R M d)
    (h' : _root_.Module.IsOrderB R M d') : Associated d d' :=
  associated_of_dvd_dvd (h'.2 d h.1) (h.2 d' h'.1)

/-- Two Alexander polynomials of a group agree up to a unit of `ℤ[T;T⁻¹]`, possibly after the
substitution `T ↦ T⁻¹` in one of them. -/
theorem IsAlexanderPolynomialOfGroup.associated_or {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsAlexanderPolynomialOfGroup G Δ) (h' : IsAlexanderPolynomialOfGroup G Δ') :
    Associated Δ Δ' ∨ Associated Δ (LaurentPolynomial.invert Δ') := by
  obtain ⟨φ, hφ, hker, hΔ⟩ := h
  obtain ⟨ψ, hψ, hker', hΔ'⟩ := h'
  rcases eq_or_eq_inv_of_ker_eq hφ hψ (hker.trans hker'.symm) with rfl | rfl
  · exact Or.inl (associated_of_isOrder hΔ hΔ')
  · exact Or.inr (associated_of_isOrder hΔ ((isOrder_inv_iff φ hφ hψ Δ').2 hΔ'))

end Alexander
