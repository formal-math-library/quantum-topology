/-
Differential modules as A-infinity modules.
-/
import Canon.BorderedFloer.AInfinityModule.Witnesses.Boundary

/-!
# Differential modules

A differential module over a differential algebra, with a basis adapted to the idempotents, is an
A∞ module without higher operations.

## Main definitions

* `BorderedFloer.AInfinityModuleTest.ofDGModule`: the A∞ module.
-/

open FurtherNotions

namespace BorderedFloer.AInfinityModuleTest

variable {A : Type*} [Ring A] [Algebra (ZMod 2) A] {I : Type*} [Fintype I] [DecidableEq I]
  {D : GroundedDGA A I} {G : Type}

/-- The operations of a differential module: the differential and the action. -/
def dgOp (m₁ : G → G →₀ ZMod 2) (ρ : A → G → G →₀ ZMod 2) : List A → G → G →₀ ZMod 2
  | [] => m₁
  | [a] => ρ a
  | _ => 0

/-- A differential module in the usual sense, with a basis adapted to the idempotents, is an A∞
module without higher operations. -/
noncomputable def ofDGModule (idem : G → I) (m₁ : G → G →₀ ZMod 2) (ρ : A → G → G →₀ ZMod 2)
    (hadd : ∀ a b, ρ (a + b) = ρ a + ρ b) (hone : ρ 1 = rowOne)
    (hmul : ∀ a b, ρ (a * b) = rowMul (ρ a) (ρ b)) (hι : ∀ i, ρ (D.ι i) = rowIdem idem i)
    (hsq : rowMul m₁ m₁ = 0) (hleib : ∀ a, ρ (D.d a) = rowMul m₁ (ρ a) + rowMul (ρ a) m₁) :
    AInfinityModule D where
  Gen := G
  idem := idem
  op := dgOp m₁ ρ
  balanced :=
    { add := fun pre a b post => by
        rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rcases post with _ | ⟨q, post⟩ <;>
          simp [dgOp, hadd]
      middle := fun pre a i b post => by rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> rfl
      head := fun i a post x y => by
        rcases post with _ | ⟨q, post⟩
        · simp [dgOp, hmul, hι, rowIdem_rowMul_apply]
        · simp [dgOp]
      tail := fun pre a i x y => by
        rcases pre with _ | ⟨p, _ | ⟨p', pre⟩⟩ <;> simp [dgOp, hmul, hι, rowMul_rowIdem_apply]
      nil := idem_eq_of_comm fun i => by
        have h₀ : ρ 0 = 0 := by simpa using hadd 0 0
        have e := hleib (D.ι i)
        rw [D.d_ι, h₀, hι, ← ZModModule.sub_eq_add, eq_comm, sub_eq_zero] at e
        exact e.symm }
  op_one x := congrFun hone x
  op_one_mem as h _ := by
    rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> first | rfl | simp at h
  relation as := by
    rcases as with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simpa [splitSum_nil, algebraTerms_nil, dgOp] using hsq
    · rw [algebraTerms_singleton, splitSum_cons, splitSum_nil]
      simp [dgOp, hleib, AInfinityModule.matrix_add_self]
    · rw [algebraTerms_cons, splitSum_cons, splitSum_cons]
      cases t with
      | nil =>
        simp [dgOp, splitSum_nil, algebraTerms_singleton, hmul, AInfinityModule.matrix_add_self]
      | cons c t =>
        have e : ∀ l ≠ [], dgOp m₁ ρ (a :: l) = 0 := fun l hl => by
          obtain ⟨e, l, rfl⟩ := List.exists_cons_of_ne_nil hl
          rfl
        rw [algebraTerms_eq_zero D e]
        simp [dgOp, splitSum_eq_sum]

end BorderedFloer.AInfinityModuleTest
