import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Stabilisation

/-!
# Stabilisation and pure braids

The permutation of a braid to which a straight last strand has been added, and the fact that
this operation takes pure braids to pure braids.
-/

namespace Braid

namespace BraidGroup

/-- The permutation of a braid to which a straight last strand has been added moves the first
`n` points as the permutation of the original braid does. -/
theorem toPerm_inclSucc_castSucc (n : ℕ) (β : BraidGroup n) (k : Fin n) :
    toPerm (n + 1) (inclSucc n β) k.castSucc = (toPerm n β k).castSucc := by
  have hβ : β ∈ Subgroup.closure (Set.range (σ (n := n))) := by
    rw [closure_range_σ]; trivial
  induction hβ using Subgroup.closure_induction generalizing k with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [inclSucc_σ, toPerm_σ, toPerm_σ, adjSwap, adjSwap]
    simp only [Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> simp_all
  | one => simp
  | mul x y _ _ hx hy => simp [map_mul, Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, hx, ← Equiv.Perm.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Equiv.Perm.one_apply]

/-- The permutation of a braid to which a straight last strand has been added fixes the last
point. -/
theorem toPerm_inclSucc_last (n : ℕ) (β : BraidGroup n) :
    toPerm (n + 1) (inclSucc n β) (Fin.last n) = Fin.last n := by
  by_contra h
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 h
  have h1 := toPerm_inclSucc_castSucc n β ((toPerm n β)⁻¹ k)
  have h2 : toPerm n β ((toPerm n β)⁻¹ k) = k := by simp
  rw [h2, hk] at h1
  exact (Fin.castSucc_lt_last _).ne ((toPerm (n + 1) (inclSucc n β)).injective h1)

end BraidGroup

namespace PureBraidGroup

open BraidGroup

/-- Adding a straight last strand to a pure braid gives a pure braid. -/
theorem inclSucc_mem {n : ℕ} {β : BraidGroup n} (h : β ∈ PureBraidGroup n) :
    inclSucc n β ∈ PureBraidGroup (n + 1) := by
  rw [mem_iff] at h ⊢
  ext x
  induction x using Fin.lastCases with
  | last => rw [toPerm_inclSucc_last]; rfl
  | cast k => rw [toPerm_inclSucc_castSucc, h]; rfl

/-- A braid is pure as soon as the braid obtained by adding a straight last strand is pure. -/
theorem mem_of_inclSucc_mem {n : ℕ} {β : BraidGroup n}
    (h : inclSucc n β ∈ PureBraidGroup (n + 1)) : β ∈ PureBraidGroup n := by
  rw [mem_iff] at h ⊢
  ext k
  have h1 := toPerm_inclSucc_castSucc n β k
  rw [h] at h1
  exact congrArg Fin.val (Fin.castSucc_injective n h1).symm

end PureBraidGroup

end Braid
