/-
Functions on a group that are compatible with a homomorphism from the automorphisms of the complex
numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.Shimura.EquivariantFunctions

/-!
# Invariant functions on a group

Let the automorphisms of the complex numbers act on a group `T` by translations, through a
homomorphism. The functions from `T` to the complex numbers that are compatible with these actions
and invariant under a subgroup `W` form a finite field extension of the field of fixed numbers if
the automorphisms reach all cosets of `W`, through their action on the roots of unity of some order.

* `ComplementaryLemmas.EquivariantFunctions.invariants`: the ring of these functions.
* `ComplementaryLemmas.EquivariantFunctions.IsCyclotomic`: the condition.
* `ComplementaryLemmas.EquivariantFunctions.IsCyclotomic.isField`,
  `ComplementaryLemmas.EquivariantFunctions.IsCyclotomic.finite`: they form a finite field extension.
* `ComplementaryLemmas.EquivariantFunctions.IsCyclotomic.exists_eval`: its embeddings are the cosets.
-/

namespace ComplementaryLemmas.EquivariantFunctions

variable {T : Type*} [Group T] (χ : (ℂ ≃ₐ[ℚ] ℂ) →* T) (W : Subgroup T)

/-- The functions from a group to the complex numbers that are invariant under a subgroup and
compatible with a homomorphism from the automorphisms of the complex numbers to the group. -/
def invariants : Subalgebra base (T → ℂ) where
  carrier := {f | (∀ σ t, f (χ σ * t) = σ (f t)) ∧ ∀ t, ∀ w ∈ W, f (t * w) = f t}
  mul_mem' hf hg := ⟨fun σ t => by simp [hf.1, hg.1],
    fun t w hw => congrArg₂ (· * ·) (hf.2 t w hw) (hg.2 t w hw)⟩
  add_mem' hf hg := ⟨fun σ t => by simp [hf.1, hg.1],
    fun t w hw => congrArg₂ (· + ·) (hf.2 t w hw) (hg.2 t w hw)⟩
  algebraMap_mem' x := ⟨fun σ _ => (x.2 σ).symm, fun _ _ _ => rfl⟩

variable {χ W}

/-- The invariant functions on a group are the functions on its quotient. -/
noncomputable def quotientEquiv :
    functions ((MulAction.toPermHom T (T ⧸ W)).comp χ) ≃ₐ[base] invariants χ W where
  toFun f := ⟨fun t => f.1 t, fun σ t => f.2 σ t, fun t w hw =>
    congrArg f.1 (QuotientGroup.mk_mul_of_mem t hw)⟩
  invFun f := ⟨fun s => Quotient.liftOn' s f.1 fun a b hab => by
      rw [← f.2.2 a _ (QuotientGroup.leftRel_apply.1 hab), mul_inv_cancel_left],
    fun σ s => by
      induction s using QuotientGroup.induction_on
      exact f.2.1 σ _⟩
  left_inv f := Subtype.ext (funext fun s => by
    induction s using QuotientGroup.induction_on
    rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable (χ W) in
/-- The automorphisms of the complex numbers reach all cosets of the subgroup, through their action
on the roots of unity of some order. -/
structure IsCyclotomic : Prop where
  /-- The automorphisms reach all cosets. -/
  exists_mem (t : T) : ∃ σ, t⁻¹ * χ σ ∈ W
  /-- The coset of an automorphism depends only on its action on some roots of unity. -/
  exists_order : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ ζ : ℂ, ζ ^ N = 1 → σ ζ = ζ) → χ σ ∈ W

namespace IsCyclotomic

variable (hW : IsCyclotomic χ W)
include hW

/-- The automorphisms permute the cosets transitively. -/
theorem transitive (s t : T ⧸ W) : ∃ σ, (MulAction.toPermHom T (T ⧸ W)).comp χ σ s = t := by
  have h (u : T ⧸ W) : ∃ σ, (χ σ : T ⧸ W) = u := by
    induction u using QuotientGroup.induction_on with | H u =>
    obtain ⟨σ, hσ⟩ := hW.exists_mem u
    exact ⟨σ, (QuotientGroup.eq.2 hσ).symm⟩
  obtain ⟨σ, rfl⟩ := h s
  obtain ⟨τ, rfl⟩ := h t
  refine ⟨τ * σ⁻¹, congrArg QuotientGroup.mk ?_⟩
  change χ (τ * σ⁻¹) * χ σ = χ τ
  rw [← map_mul, inv_mul_cancel_right]

/-- The invariant functions form a field. -/
theorem isField : IsField (invariants χ W) :=
  quotientEquiv.symm.toMulEquiv.isField (EquivariantFunctions.isField hW.transitive)

/-- There are finitely many cosets. -/
theorem finite_quotient : Finite (T ⧸ W) := by
  obtain ⟨N, hN, hNW⟩ := hW.exists_order
  have : NeZero N := ⟨hN⟩
  choose σ hσ using fun u : T ⧸ W => hW.exists_mem u.out
  refine Finite.of_injective
    (fun u (ζ : rootsOfUnity N ℂ) => restrictRootsOfUnity (σ u) N ζ) fun u v huv => ?_
  have h1 : χ ((σ u)⁻¹ * σ v) ∈ W := hNW _ fun ζ hζ => by
    have h2 := congrArg Units.val (congrArg Subtype.val
      (congrFun huv (rootsOfUnity.mkOfPowEq ζ hζ)))
    rw [restrictRootsOfUnity_coe_apply, restrictRootsOfUnity_coe_apply,
      rootsOfUnity.coe_mkOfPowEq] at h2
    rw [AlgEquiv.mul_apply]
    exact (congrArg _ h2.symm).trans ((σ u).symm_apply_apply ζ)
  rw [map_mul, map_inv, ← QuotientGroup.eq] at h1
  rw [← u.out_eq', ← v.out_eq']
  exact (QuotientGroup.eq.2 (hσ u)).trans (h1.trans (QuotientGroup.eq.2 (hσ v)).symm)

/-- The invariant functions form a finite extension of the fixed numbers. -/
theorem finite : Module.Finite base (invariants χ W) := by
  have := hW.finite_quotient
  cases nonempty_fintype (T ⧸ W)
  have := (EquivariantFunctions.finite hW.transitive).1
  exact Module.Finite.equiv (quotientEquiv (χ := χ) (W := W)).toLinearEquiv

variable [W.Normal]

/-- Automorphisms with trivial action on some roots of unity act trivially on the cosets. -/
theorem exists_forall_eq_one : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
    (∀ ζ : ℂ, ζ ^ N = 1 → σ ζ = ζ) → (MulAction.toPermHom T (T ⧸ W)).comp χ σ = 1 := by
  obtain ⟨N, hN, h⟩ := hW.exists_order
  refine ⟨N, hN, fun σ hσ => Equiv.ext fun t => ?_⟩
  induction t using QuotientGroup.induction_on with | H t =>
  refine QuotientGroup.eq.2 (?_ : (χ σ * t)⁻¹ * t ∈ W)
  have h1 := ‹W.Normal›.conj_mem _ (inv_mem (h σ hσ)) t⁻¹
  rwa [inv_inv, ← mul_inv_rev] at h1

/-- Every homomorphism from the invariant functions to the complex numbers is the evaluation at a
point. -/
theorem exists_eval (φ : invariants χ W →ₐ[base] ℂ) : ∃ t, ∀ f, φ f = f.1 t := by
  have := hW.finite_quotient
  obtain ⟨N, hN, h⟩ := hW.exists_forall_eq_one
  obtain ⟨t, ht⟩ := (bijective_eval hW.transitive hN h).2 (φ.comp quotientEquiv.toAlgHom)
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective t
  refine ⟨t, fun f => ?_⟩
  have h1 := DFunLike.congr_fun ht (quotientEquiv.symm f)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- The invariant functions separate the cosets. -/
theorem mem_of_forall_eq {s t : T} (h : ∀ f ∈ invariants χ W, f s = f t) : s⁻¹ * t ∈ W := by
  obtain ⟨N, hN, hN1⟩ := hW.exists_forall_eq_one
  rw [← QuotientGroup.eq]
  by_contra hst
  obtain ⟨f, hf⟩ := exists_apply_ne hW.transitive hN hN1 hst
  exact hf (h _ (quotientEquiv f).2)

end IsCyclotomic

end ComplementaryLemmas.EquivariantFunctions
