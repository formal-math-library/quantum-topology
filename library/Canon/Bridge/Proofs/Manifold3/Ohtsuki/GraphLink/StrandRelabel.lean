/-
The alternating class over forgotten strands with the strands numbered anew.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.EdgeFlips
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.MarkedForm

/-!
# Strands numbered anew

Forgetting strands of a pure braid gives the closure of the kept ones, so the alternating class
over all forgotten strands does not change under conjugation by a braid.

## Main results

* `Canon.BraidGroup.closureClass_forgetStrands_eq_keepClass`,
  `Canon.BraidGroup.fullAlternation_conj`.
-/

noncomputable section

open Function

namespace Canon.BraidGroup

variable {n : ℕ}

/-- With strands framed `±1` forgotten, the closure is that of the kept strands. -/
theorem closureClass_forgetStrands_eq_keepClass (U : Finset (Fin n)) (g : pureBraidGroup n)
    {φ : Fin n → ℤ} (hφ : ∀ p ∈ U, φ p = 1 ∨ φ p = -1) :
    closureClass (forgetStrands U g : BraidGroup n) φ =
      keepClass (g : BraidGroup n) φ fun p => decide (p ∉ U) := by
  have h := keepClass_eq_closureClass (t := n) (K := 1) (one_mem _) (forgetStrands U g) φ U
    fun p hp => ⟨p.2, forgetStrand_forgetStrands_of_mem hp g, hφ p hp⟩
  rw [one_mul] at h
  rw [← h, keepClass, keepClass, keepBraid_forgetStrands _ (fun p hp => by simp [hp]) g]

/-- **The alternating class does not depend on the numbering of the strands.** -/
theorem fullAlternation_conj (u : BraidGroup n) (β : pureBraidGroup n) :
    fullAlternation (conjPureHom u β) = fullAlternation β := by
  simp only [fullAlternation, forgetSum, map_sum, map_smul, classMap_of, Finset.powerset_univ]
  refine Fintype.sum_equiv (Equiv.finsetCongr (toPerm u)⁻¹) _ _ fun U => ?_
  rw [Equiv.finsetCongr_apply, Finset.card_map]
  congr 1
  rw [closureClass_forgetStrands_eq_keepClass _ _ fun _ _ => .inl rfl,
    closureClass_forgetStrands_eq_keepClass _ _ fun _ _ => .inl rfl,
    ← keepClass_conj _ u _ (s := fun p => decide (p ∉ U)) fun p => by
      rw [show toPerm ((conjPureHom u β : pureBraidGroup n) : BraidGroup n) = 1 from
        (conjPureHom u β).2, Equiv.Perm.one_apply]]
  congr 1
  · rw [coe_conjPure]; group
  · funext p
    simp [Equiv.Perm.inv_def]

end Canon.BraidGroup

end
