/-
Normal subgroups holding the automorphisms inner modulo the surface word.
-/
import Canon.Casson.Morita.Proofs.Core.Homomorphisms
import Canon.Casson.Morita.Proofs.JohnsonKernel.InnerKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.PushBracket

/-!
# The inner automorphisms and the brackets of the pushes

Where the twists of blocks die, the push of a loop over all handles is the product over the
handles of the brackets of the two pushes of each.  So a normal subgroup with the twists of blocks
and that product holds every automorphism inner modulo the surface word.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.map_handlePush_mul_alpha`: the push as a product of
  brackets.
* `FiniteTypeFoundations.JohnsonKernel.mem_of_realises_of_brackets`: the inner automorphisms.
-/

noncomputable section

open scoped commutatorElement

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer genA)
open MoritaCore (blockTwist Aut)

variable {n : ℕ}

/-- The class of the inverse of a push. -/
theorem pushVec_inv {u : wordStabilizer (n + 2)} (hu : u ∈ pushGroup n) :
    pushVec u⁻¹ = -pushVec u :=
  congrArg Multiplicative.toAdd (map_inv (pushVecHom n) ⟨u, hu⟩)

variable (n) in
/-- The brackets of the two pushes of each handle. -/
def handleBrackets : List (wordStabilizer (n + 2)) :=
  List.ofFn fun k : Fin (n + 1) => pushBracket (pushB (n := n) k)⁻¹ (pushA (n := n) k)⁻¹

/-- The commutator of the pushes of a handle is the bracket with two twists fewer. -/
theorem pushBracket_inv_inv (k : Fin (n + 1)) :
    pushBracket (pushB (n := n) k)⁻¹ (pushA (n := n) k)⁻¹ =
      pushCommutator (n := n) k * (alpha 0) ^ 2 := by
  have hi : ∀ a : Fin (n + 1) ⊕ Fin (n + 1), pushVec (pushGen a)⁻¹ = -Pi.single a 1 := fun a => by
    rw [pushVec_inv (pushGen_mem a), pushVec_pushGen]
  have hA := hi (.inl k)
  have hB := hi (.inr k)
  simp only [pushGen, Sum.elim_inl, Sum.elim_inr] at hA hB
  rw [pushBracket, hA, hB]
  simp [pushCommutator, pushA, pushB, commutatorElement_def, mul_assoc, zpow_ofNat]

/-- **The push over all handles is the product of the brackets**, where the twists of blocks
die. -/
theorem map_handlePush_mul_alpha {G : Type*} [Group G] (π : wordStabilizer (n + 2) →* G)
    (hπ : ∀ p h hph, π (blockTwist p h hph) = 1) :
    π (handlePush (n + 1) * alpha 0) = π (handleBrackets n).prod := by
  set x : wordStabilizer (n + 2) := alpha 0
  set C := fun k : Fin (n + 1) => pushCommutator (n := n) k
  have hC : ∀ k, C k ∈ pushGroup n := fun k => by
    obtain ⟨hA, hB⟩ := (alpha_push_mem_pushGroup (n := n)).2 k (Nat.le_of_lt_succ k.2)
    exact mul_mem (mul_mem (mul_mem (inv_mem hB) (inv_mem hA)) hB) hA
  have key : ∀ (m : ℕ) (f : Fin m → wordStabilizer (n + 2)), (∀ k, f k ∈ pushGroup n) →
      (List.ofFn fun k => f k * x ^ 2).prod = x ^ (2 * m) * (List.ofFn f).prod := by
    intro m
    induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf
      have hc : Commute x (f 0) := commute_alpha_of_mem_pushGroup (hf 0)
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih _ fun k => hf k.succ,
        show 2 * (m + 1) = 2 + 2 * m by ring, ← mul_assoc, ← mul_assoc, mul_assoc (f 0),
        ← pow_add, ← (hc.pow_left _).eq]
  have hp : (List.ofFn C).prod ∈ pushGroup n := Subgroup.list_prod_mem _ fun a ha => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hC k
  rw [handleBrackets, show (fun k : Fin (n + 1) => pushBracket (pushB (n := n) k)⁻¹
      (pushA (n := n) k)⁻¹) = fun k => C k * x ^ 2 from funext pushBracket_inv_inv,
    key _ C hC, map_mul, map_handlePush_eq n π hπ, ← map_pow, ← map_mul, ← map_mul,
    mul_assoc, ← (commute_alpha_of_mem_pushGroup hp).eq, ← mul_assoc, ← pow_succ]
  rfl

/-- **The inner automorphisms** are in a normal subgroup with the twists of blocks and the product
of the brackets. -/
theorem mem_of_realises_of_brackets (S : Subgroup (wordStabilizer (n + 2))) [S.Normal]
    (hb : ∀ p h hph, blockTwist p h hph ∈ S) (hE : (handleBrackets n).prod ∈ S)
    {θ : wordStabilizer (n + 2)} {w : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2))}
    (hw : Realises θ w) : θ ∈ S := by
  have hP : handlePush (n + 1) * alpha 0 ∈ S := by
    have h := map_handlePush_mul_alpha (QuotientGroup.mk' S)
      fun p h hph => (QuotientGroup.eq_one_iff _).2 (hb p h hph)
    exact (QuotientGroup.eq_one_iff _).1 (h.trans ((QuotientGroup.eq_one_iff _).2 hE))
  have ha : genA 0 ∈ realisedWords S := by
    simpa using inv_mem (show (genA 0)⁻¹ ∈ realisedWords S from
      ⟨_, hP, realises_handlePush (n + 1)⟩)
  obtain ⟨α, hα, hαw⟩ : w ∈ realisedWords S := realisedWords_eq_top ha ▸ trivial
  have htriv : ∀ z, ((α⁻¹ * θ : wordStabilizer (n + 2)) : Aut (n + 2)) z * z⁻¹ ∈
      wordClosure (n + 2) := fun z => by
    have h := mk_apply_congr α⁻¹ ((realises_iff.1 hw z).trans (realises_iff.1 hαw z).symm)
    rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one,
      Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    exact h
  obtain ⟨j, hj⟩ := mem_zpowers_relatorConj_of_trivial (by omega) _ htriv
  have hj' : α⁻¹ * θ ∈ S := hj ▸ zpow_mem (MoritaCore.blockTwist_self (n + 2) ▸ hb _ _ _) j
  simpa using mul_mem hα hj'

end FiniteTypeFoundations.JohnsonKernel

end
