import Canon.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Dehornoy.PropertyA

/-!
# Tests of Artin's endomorphisms

Their values, the braid relation, commutation at a distance, agreement with the action on the
free group on countably many letters, and that they are not trivial.
-/

noncomputable section

namespace Braid.ArtinEndomorphismSanity

open Function

open FreeGroup

theorem values_first :
    artinEndomorphism (n := 3) 0 (of 0) = of 0 * of 1 * (of 0)⁻¹ ∧
      artinEndomorphism (n := 3) 0 (of 1) = of 0 ∧
      artinEndomorphism (n := 3) 0 (of 2) = of 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [artinEndomorphism, artinHom, artinFun]

theorem values_second :
    artinEndomorphism (n := 3) 1 (of 0) = of 0 ∧
      artinEndomorphism (n := 3) 1 (of 1) = of 1 * of 2 * (of 1)⁻¹ ∧
      artinEndomorphism (n := 3) 1 (of 2) = of 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [artinEndomorphism, artinHom, artinFun]

theorem bijective {n : ℕ} (i : Fin (n - 1)) : Bijective (artinEndomorphism i) :=
  (artinEquiv _ _ (by simp [Fin.ext_iff])).bijective

theorem braid_relation :
    ((artinEndomorphism (n := 3) 0).comp (artinEndomorphism 1)).comp (artinEndomorphism 0) =
      ((artinEndomorphism (n := 3) 1).comp (artinEndomorphism 0)).comp (artinEndomorphism 1) := by
  refine ext_hom _ _ fun x => ?_
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) x with rfl | rfl | rfl <;> simp [artinEndomorphism, artinHom, artinFun, mul_assoc]

theorem commute_far :
    (artinEndomorphism (n := 4) 0).comp (artinEndomorphism 2) =
      (artinEndomorphism (n := 4) 2).comp (artinEndomorphism 0) := by
  refine ext_hom _ _ fun x => ?_
  rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) x with
    rfl | rfl | rfl | rfl <;> simp [artinEndomorphism, artinHom, artinFun]

/-- The product of all generators is fixed. -/
theorem product_fixed :
    artinEndomorphism (n := 3) 0 (of 0 * of 1 * of 2) = of 0 * of 1 * of 2 ∧
      artinEndomorphism (n := 3) 1 (of 0 * of 1 * of 2) = of 0 * of 1 * of 2 := by
  refine ⟨?_, ?_⟩ <;> simp [artinEndomorphism, artinHom, artinFun, mul_assoc]

theorem map_comp_artinEndomorphism {n : ℕ} (i : Fin (n - 1)) :
    (FreeGroup.map Fin.val).comp (artinEndomorphism i) =
      (artinAut i.val : MulAut (FreeGroup ℕ)).toMonoidHom.comp (FreeGroup.map Fin.val) := by
  refine ext_hom _ _ fun x => ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map.of, artinAut_apply,
    artinEndomorphism, artinHom, lift_apply_of, artinFun, Fin.ext_iff]
  split_ifs <;> simp

theorem ne_id {n : ℕ} (i : Fin (n - 1)) :
    artinEndomorphism i ≠ MonoidHom.id (FreeGroup (Fin n)) := fun h => by
  have h' := DFunLike.congr_fun h (of ⟨i + 1, by omega⟩)
  simp [artinEndomorphism, artinHom, artinFun, Fin.ext_iff] at h'
  simpa [Fin.ext_iff] using of_injective h'

end Braid.ArtinEndomorphismSanity

end
