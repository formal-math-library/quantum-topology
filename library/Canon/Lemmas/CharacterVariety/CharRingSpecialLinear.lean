import Canon.Lemmas.CharacterVariety.CharRing
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The universal `SL₂` character ring and conjugation by `SL₂`

Over an algebraically closed field every invertible matrix is proportional to one of determinant
one, and proportional matrices conjugate alike.  So the universal character ring has the elements
that conjugation by `SL₂(k)` fixes.

## Main result

* `CharacterVariety.CharRing.mem_iff_forall_specialLinearGroup`
-/

open Matrix

namespace CharacterVariety

/-- **The universal character ring has the invariants of `SL₂(k)`**, over an algebraically closed
field `k`. -/
theorem CharRing.mem_iff_forall_specialLinearGroup {k : Type*} [Field k] [IsAlgClosed k]
    {Γ : Type*} [Group Γ] {x : RepRing k Γ} :
    x ∈ CharRing k Γ ↔ ∀ P : SpecialLinearGroup (Fin 2) k,
      RepRing.conjHom k Γ (P : GL (Fin 2) k) x = x := by
  refine ⟨fun h P => h P, fun h P => ?_⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_eq_mul_self P.1.det
  have hP : P.1.det ≠ 0 := (P.isUnit.map detMonoidHom).ne_zero
  have hc0 : c ≠ 0 := fun h0 => hP (by rw [hc, h0, mul_zero])
  let Q : SpecialLinearGroup (Fin 2) k := ⟨c⁻¹ • P.1, by
    rw [det_smul, Fintype.card_fin, hc]
    field_simp⟩
  rw [RepRing.conjHom_eq_of_smul k Γ P Q c (smul_inv_smul₀ hc0 P.1).symm]
  exact h Q

end CharacterVariety
