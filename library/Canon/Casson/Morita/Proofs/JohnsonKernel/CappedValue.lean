/-
The value of what dies in the quotient of the capped surface.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.Assembly
import Canon.Casson.Morita.Proofs.JohnsonKernel.EdgeLifts
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerValue
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliValues

/-!
# What dies in the quotient has value zero

The twists of blocks are trivial modulo the third term.  The bracket of the two pushes of a handle
has as value minus the class of `a 0` and the two classes of that handle, so the product over the
handles has value zero by the relation of the handles, and with it every automorphism inner modulo
the surface word.  So the value is defined on the quotient.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.johnsonValue_eq_one_of_cappedQuotient`
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Aut Vec blockTwist classMatrix)

variable {g n : ℕ}

variable (g) in
/-- The elements that keep the classes and have value zero. -/
def valueKernel : Subgroup (wordStabilizer g) :=
  (johnsonValue (g := g)).ker.map (homologyHom g).ker.subtype

/-- Membership. -/
theorem mem_valueKernel {θ : wordStabilizer g} :
    θ ∈ valueKernel g ↔ ∃ h : θ ∈ (homologyHom g).ker, johnsonValue ⟨θ, h⟩ = 1 :=
  ⟨fun ⟨⟨_, h⟩, h1, rfl⟩ => ⟨h, h1⟩, fun ⟨h, h1⟩ => ⟨⟨θ, h⟩, h1, rfl⟩⟩

instance : (valueKernel g).Normal := by
  refine ⟨fun θ hθ φ => ?_⟩
  obtain ⟨h, h1⟩ := mem_valueKernel.1 hθ
  have h' := (inferInstance : (homologyHom g).ker.Normal).conj_mem θ h φ
  exact mem_valueKernel.2 ⟨h', (johnsonValue_conj φ ⟨θ, h⟩ h').trans (by rw [h1]; simp)⟩

/-- The twists of blocks. -/
theorem blockTwist_mem_valueKernel {p l : ℕ} (hpl : p + l ≤ g) :
    blockTwist p l hpl ∈ valueKernel g :=
  mem_valueKernel.2 ⟨mem_ker_of_classMatrix
    (MoritaCore.crossed_of_mem_secondTrivial (MoritaCore.blockTwist_mem_secondTrivial hpl)).1,
    johnsonValue_blockTwist hpl _⟩

/-- The value of the bracket of the pushes of the first handle behind. -/
theorem johnsonValue_pushBracket_zero :
    ∃ hk : pushBracket (pushB (n := n) 0)⁻¹ (pushA (n := n) 0)⁻¹ ∈ (homologyHom (n + 2)).ker,
      johnsonValue ⟨_, hk⟩ = Multiplicative.ofAdd
        (-tripleClass (Pi.single (.inl 0) 1) (Pi.single (.inl 1) 1) (Pi.single (.inr 1) 1)) := by
  obtain ⟨hk, hv⟩ := johnsonValue_window_handlePush (n := n) (by omega)
  obtain ⟨a0, -, -, -, -, -, hA, hB⟩ := front_values (n := n)
  set E := pushBracket (pushB (n := n) 0)⁻¹ (pushA (n := n) 0)⁻¹ with hEdef
  set β := front n (blockTwist 1 1 le_rfl) with hβdef
  have hβ : β ∈ valueKernel (n + 2) := by
    rw [hβdef, front, window_blockTwist]
    exact blockTwist_mem_valueKernel _
  have hC : Commute (alpha 0) (pushCommutator (n := n) ((0 : Fin (n + 1)) : ℕ)) :=
    commute_alpha_of_mem_pushGroup (by
      obtain ⟨hA, hB⟩ := (alpha_push_mem_pushGroup (n := n)).2 0 (Nat.zero_le n)
      exact mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA)
  have e : front n (handlePush 1 * alpha 0) = alpha 0 * β * (alpha 0)⁻¹ * E := by
    have h : handlePush 1 * alpha 0 = alpha 0 * blockTwist 1 1 le_rfl *
        ((handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0) * alpha 0 := by
      rw [handlePushA_commutator]; group
    have hCe : front n ((handlePushB 0)⁻¹ * (handlePushA 0)⁻¹ * handlePushB 0 * handlePushA 0) =
        pushCommutator (n := n) ((0 : Fin (n + 1)) : ℕ) := by
      simp only [map_mul, map_inv, hA, hB]
      simp [pushCommutator, push, mul_assoc]
    rw [h, hEdef, pushBracket_inv_inv, map_mul, map_mul, map_mul, a0, ← hβdef, hCe, pow_two,
      hC.symm.left_comm (alpha 0)]
    group
  have hEk : E ∈ (homologyHom (n + 2)).ker :=
    MonoidHom.mem_ker.2 (homologyHom_pushBracket (inv_mem (pushGen_mem (.inr 0)))
      (inv_mem (pushGen_mem (.inl 0))))
  obtain ⟨hc, hc1⟩ := mem_valueKernel.1
    ((inferInstance : (valueKernel (n + 2)).Normal).conj_mem β hβ (alpha 0))
  refine ⟨hEk, ?_⟩
  rw [← hv, show (⟨_, hk⟩ : (homologyHom (n + 2)).ker) = ⟨_, hc⟩ * ⟨E, hEk⟩ from Subtype.ext e,
    map_mul, hc1, one_mul]

/-- **The value of the bracket of the pushes of a handle.** -/
theorem johnsonValue_pushBracket_handle (k : Fin (n + 1)) :
    ∃ hk : pushBracket (pushB (n := n) k)⁻¹ (pushA (n := n) k)⁻¹ ∈ (homologyHom (n + 2)).ker,
      johnsonValue ⟨_, hk⟩ = Multiplicative.ofAdd (-tripleClass (Pi.single (.inl 0) 1)
        (Pi.single (.inl k.succ) 1) (Pi.single (.inr k.succ) 1)) := by
  induction k using Fin.induction with
  | zero => rw [Fin.succ_zero_eq_one]; exact johnsonValue_pushBracket_zero
  | succ k ih =>
    obtain ⟨hk, hv⟩ := ih
    have e : pushBracket (pushB (n := n) k.succ)⁻¹ (pushA (n := n) k.succ)⁻¹ =
        tail (n + 1) (exchange k) * pushBracket (pushB (n := n) k.castSucc)⁻¹
          (pushA (n := n) k.castSucc)⁻¹ * (tail (n + 1) (exchange k))⁻¹ := by
      rw [conj_tail_pushBracket (exchange k) (u := (pushB (n := n) k.castSucc)⁻¹)
        (v := (pushA (n := n) k.castSucc)⁻¹) (inv_mem (pushGen_mem (.inr k.castSucc)))
        (inv_mem (pushGen_mem (.inl k.castSucc))), pushA_succ, pushB_succ, tail_exchange]
      group
    have hk' := (inferInstance : (homologyHom (n + 2)).ker.Normal).conj_mem _ hk
      (tail (n + 1) (exchange k))
    have hmem : pushBracket (pushB (n := n) k.succ)⁻¹ (pushA (n := n) k.succ)⁻¹ ∈
        (homologyHom (n + 2)).ker := by rw [e]; exact hk'
    refine ⟨hmem, ?_⟩
    rw [show (⟨_, hmem⟩ : (homologyHom (n + 2)).ker) = ⟨_, hk'⟩ from Subtype.ext e,
      johnsonValue_conj (tail (n + 1) (exchange k)) ⟨_, hk⟩ hk', hv]
    have h0 := homologyHom_tail (exchange k) 1 0 (0 : Vec (n + 1))
    have h1 : ∀ a : Fin (n + 1) ⊕ Fin (n + 1),
        Pi.single (behind (n + 1) a) (1 : ℤ) = withHandle 0 0 (Pi.single a 1) := fun a => by
      funext b
      rcases a with a | a <;> rcases b with b | b <;> induction b using Fin.cases <;>
        simp [behind, withHandle, Pi.single_apply, (Fin.succ_ne_zero _).symm]
    have h00 : Pi.single (.inl 0) (1 : ℤ) = withHandle 1 0 (0 : Vec (n + 1)) := by
      funext b
      rcases b with b | b <;> induction b using Fin.cases <;>
        simp [withHandle, Fin.succ_ne_zero]
    simp only [toAdd_ofAdd, map_neg, classAct_tripleClass, ← homologyHom_apply]
    rw [show (Sum.inl k.castSucc.succ : Fin (n + 2) ⊕ Fin (n + 2)) =
        behind (n + 1) (.inl k.castSucc) from rfl,
      show (Sum.inr k.castSucc.succ : Fin (n + 2) ⊕ Fin (n + 2)) =
        behind (n + 1) (.inr k.castSucc) from rfl, h1, h1, h00, h0, map_zero, homologyHom_tail,
      homologyHom_tail, (homologyHom_exchange_single k).1, (homologyHom_exchange_single k).2,
      ← h1, ← h1]
    rfl

/-- **The product of the brackets of the handles has value zero.** -/
theorem handleBrackets_prod_mem_valueKernel : (handleBrackets n).prod ∈ valueKernel (n + 2) := by
  choose hk hv using johnsonValue_pushBracket_handle (n := n)
  set L : List (homologyHom (n + 2)).ker := List.ofFn fun k => ⟨_, hk k⟩
  refine mem_valueKernel.2 ⟨Subgroup.list_prod_mem _ fun x hx => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    exact hk k
  · have e : ((L.prod : (homologyHom (n + 2)).ker) : wordStabilizer (n + 2)) =
        (handleBrackets n).prod := by
      rw [Subgroup.val_list_prod]
      simp [L, handleBrackets, List.map_ofFn, Function.comp_def]
    rw [show (⟨(handleBrackets n).prod, e ▸ L.prod.2⟩ : (homologyHom (n + 2)).ker) = L.prod from
        Subtype.ext e.symm, map_list_prod,
      List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply]
    rw [Finset.prod_congr rfl fun k _ => hv k, ← ofAdd_sum,
      Finset.sum_neg_distrib]
    refine congrArg Multiplicative.ofAdd (neg_eq_zero.2 ?_)
    have h := sum_tripleClass (Pi.single (.inl (0 : Fin (n + 2))) (1 : ℤ))
    rw [Fin.sum_univ_succ, tripleClass_rotate, tripleClass_self, zero_add] at h
    exact (Finset.sum_congr rfl fun k _ => (tripleClass_rotate ..).symm).trans h

/-- **The value is defined on the quotient.** -/
theorem johnsonValue_eq_one_of_cappedQuotient {θ : wordStabilizer (n + 2)}
    (hθ : cappedQuotient (n + 2) θ = 1) (h : θ ∈ (homologyHom (n + 2)).ker) :
    johnsonValue ⟨θ, h⟩ = 1 := by
  have hle : cappedKernel (n + 2) ≤ valueKernel (n + 2) := by
    refine sup_le (Subgroup.normalClosure_le_normal ?_) fun φ ⟨_, hw⟩ =>
      mem_of_realises_of_brackets _ (fun _ _ hph => blockTwist_mem_valueKernel hph)
        handleBrackets_prod_mem_valueKernel hw
    rintro _ ⟨p, l, hpl, rfl⟩
    exact blockTwist_mem_valueKernel hpl
  obtain ⟨_, h1⟩ := mem_valueKernel.1 (hle ((QuotientGroup.eq_one_iff θ).1 hθ))
  exact h1

end FiniteTypeFoundations.JohnsonKernel

end
