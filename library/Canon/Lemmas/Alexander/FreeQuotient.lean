/-
The Alexander module of a group that maps onto a free group of rank two.
-/
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Alexander.LinkAbelianization

/-!
# Groups with a free quotient of rank two have Alexander polynomial zero

Let `G` be a group that maps onto the free group on two generators `a`, `b`, and whose
abelianisation is `ℤ²`.  Then the Alexander module of `G` is not a torsion module: the Fox
derivative with respect to `a` is a linear map from the module to the group ring `ℤ[ℤ²]`, and it
takes the value `1 - t_b` on the class of a commutator of lifts of `a` and `b`.  Hence `0` is the
only order of the module.  This applies to the group of the unlink of two components, which is
free of rank two.

## Main results

* `Alexander.twoMagnus`: the Magnus homomorphism of the free group on two generators, which
  encodes the Fox derivative with respect to the first generator.
* `Alexander.isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup`: for a group that maps onto
  the free group on two generators, and any surjection onto `ℤ²` whose kernel is the commutator
  subgroup, the orders of the Alexander module are the element `0` alone.
-/

open SemidirectProduct Multiplicative
open scoped commutatorElement

namespace Alexander

/-- The abelianisation of the free group on two generators onto `ℤ²`: the generators go to the
two basis vectors. -/
def twoHom : FreeGroup (Fin 2) →* Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift ![ofAdd (Pi.single 0 1), ofAdd (Pi.single 1 1)]

/-- The abelianisation of the free group on two generators onto `ℤ²` is surjective. -/
theorem twoHom_surjective : Function.Surjective twoHom := by
  intro v
  refine ⟨FreeGroup.of 0 ^ (v.toAdd 0) * FreeGroup.of 1 ^ (v.toAdd 1), ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> simp [twoHom]

/-- The Magnus homomorphism from the free group on two generators `a`, `b` to the semidirect
product of the group ring `ℤ[ℤ²]` and `ℤ²`, which lifts the abelianisation: the crossed
homomorphism with values `1` and `0` on `a` and `b`, the Fox derivative with respect to `a`. -/
noncomputable def twoMagnus : FreeGroup (Fin 2) →*
    Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[singleAut (Fin 2 → ℤ)
      (AddMonoidAlgebra ℤ (Fin 2 → ℤ))] Multiplicative (Fin 2 → ℤ) :=
  FreeGroup.lift ![⟨ofAdd (1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)), ofAdd (Pi.single 0 1)⟩,
    ⟨1, ofAdd (Pi.single 1 1)⟩]

/-- The Magnus homomorphism lies over the abelianisation. -/
theorem twoMagnus_right (w : FreeGroup (Fin 2)) : (twoMagnus w).right = twoHom w := by
  have h : (rightHom : Multiplicative (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) ⋊[singleAut (Fin 2 → ℤ)
      (AddMonoidAlgebra ℤ (Fin 2 → ℤ))] Multiplicative (Fin 2 → ℤ) →*
      Multiplicative (Fin 2 → ℤ)).comp twoMagnus = twoHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    fin_cases i <;> simp [twoMagnus, twoHom]
  exact DFunLike.congr_fun h w

/-- The Fox derivative with respect to `a` of the commutator of the two free generators `a`, `b`
is `1 - t_b`. -/
theorem twoMagnus_commutator_left :
    ((twoMagnus ⁅(FreeGroup.of 0 : FreeGroup (Fin 2)), FreeGroup.of 1⁆).left).toAdd =
      1 - AddMonoidAlgebra.single (Pi.single 1 1) (1 : ℤ) := by
  have ha : twoMagnus (FreeGroup.of 0) =
      ⟨ofAdd (1 : AddMonoidAlgebra ℤ (Fin 2 → ℤ)), ofAdd (Pi.single 0 1)⟩ := by
    simp [twoMagnus]
  have hb : twoMagnus (FreeGroup.of 1) = ⟨1, ofAdd (Pi.single 1 1)⟩ := by
    simp [twoMagnus]
  rw [map_commutatorElement, ha, hb, commutatorElement_def]
  simp only [mul_left, mul_right, inv_left, inv_right, singleAut_apply, toAdd_ofAdd, toAdd_mul,
    toAdd_inv, toAdd_one, smul_zero, add_zero, smul_neg]
  rw [← mul_smul, AddMonoidAlgebra.single_mul_single, add_neg_cancel_comm, mul_one, neg_zero,
    add_zero, smul_eq_mul, mul_one, sub_eq_add_neg]

/-- **A group that maps onto a free group of rank two has Alexander polynomial zero.**  Let `G`
be a group with a surjective homomorphism onto the free group on two generators, and `ψ` a
surjective homomorphism of `G` onto `ℤ²` whose kernel is the commutator subgroup.  Then `0` is
the only order of the Alexander module of `(G, ψ)`: the Fox derivative is a linear map from the
module to the group ring that does not vanish, so the module is not a torsion module. -/
theorem isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup {G : Type*} [Group G]
    (ρ : G →* FreeGroup (Fin 2)) (hρ : Function.Surjective ρ)
    (ψ : G →* Multiplicative (Fin 2 → ℤ)) (hψ : Function.Surjective ψ)
    (hker : ψ.ker = commutator G) (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (MultiModule ψ hψ) Δ ↔ Δ = 0 := by
  have hψ' : Function.Surjective (twoHom.comp ρ) := twoHom_surjective.comp hρ
  have hker' : (twoHom.comp ρ).ker = commutator G :=
    Abelianization.ker_eq_commutator_of_surjective
      (MulEquiv.toAdditiveLeft ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψ))) _ hψ'
  obtain ⟨α, hα⟩ := exists_addEquiv_of_ker_eq ψ (twoHom.comp ρ) hψ hψ' (hker.trans hker'.symm)
  rw [← isOrder_multiModule_congr ψ hψ (twoHom.comp ρ) hψ' (MulEquiv.refl G) α hα Δ]
  have key : ∀ d : AddMonoidAlgebra ℤ (Fin 2 → ℤ),
      _root_.Module.IsOrderB (AddMonoidAlgebra ℤ (Fin 2 → ℤ))
        (MultiModule (twoHom.comp ρ) hψ') d → d = 0 := by
    intro d hd
    by_contra h0
    obtain ⟨a, ha, hann⟩ := hd.exists_ne_zero_forall_smul_eq_zero h0
    obtain ⟨x, hx⟩ := hρ (FreeGroup.of 0)
    obtain ⟨y, hy⟩ := hρ (FreeGroup.of 1)
    have hk : ⁅x, y⁆ ∈ (twoHom.comp ρ).ker := by
      rw [hker']
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h1 := congrArg (MultiModule.ofSemidirect (twoHom.comp ρ) hψ'
      (AddMonoidAlgebra ℤ (Fin 2 → ℤ)) (twoMagnus.comp ρ) fun g => twoMagnus_right (ρ g))
      (hann (MultiModule.mk (twoHom.comp ρ) hψ' ⟨⁅x, y⁆, hk⟩))
    rw [map_smul, map_zero, MultiModule.ofSemidirect_mk] at h1
    have h2 : (((twoMagnus.comp ρ) ⁅x, y⁆).left).toAdd =
        1 - AddMonoidAlgebra.single (Pi.single 1 1) (1 : ℤ) := by
      rw [MonoidHom.comp_apply, map_commutatorElement, hx, hy, twoMagnus_commutator_left]
    rw [Subgroup.coe_mk, h2, smul_eq_mul, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact ha h1
    · rw [sub_eq_zero, AddMonoidAlgebra.one_def] at h1
      have h3 := congrFun (AddMonoidAlgebra.single_left_injective (one_ne_zero (α := ℤ)) h1) 1
      simp at h3
  have := AddMonoidAlgebra.isGCDMonoid_int_pi 2
  obtain ⟨d₀, hd₀⟩ := _root_.Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin 2 → ℤ))
    (M := MultiModule (twoHom.comp ρ) hψ')
  have h0 := key d₀ hd₀
  subst h0
  constructor
  · intro h
    exact (map_eq_zero_iff _ (AddMonoidAlgebra.mapDomainRingEquiv ℤ α).injective).1 (key _ h)
  · rintro rfl
    rw [map_zero]
    exact hd₀

end Alexander
