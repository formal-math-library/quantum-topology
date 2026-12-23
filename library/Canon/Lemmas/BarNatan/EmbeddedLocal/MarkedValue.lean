/-
An integer for each cobordism without closed components, from marks on its boundary.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Independent

/-!
# The value of a marked cobordism

Some of the ports of the cobordisms between two smoothings are marked.  There is an additive
function on the morphisms of `Cob³/l` with the value one at a cobordism without closed components,
if each of its components has a mark, and with the value zero if it has a disk without a mark.

## Main results

* `BarNatan.Cob3l.exists_markedValue`: this function.
* `BarNatan.Cob3l.zsmul_homMk_eq_zero_iff`: such cobordisms are not torsion elements.
-/

open CategoryTheory Finset Published3

namespace BarNatan.Cob3l

open Cobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- The value of a marked cobordism. -/
theorem exists_markedValue (S : Finset (Port O O')) :
    ∃ φ : (Cob3l.of O ⟶ Cob3l.of O') →+ ℤ, ∀ C : Cobordism O O', C.closed = 0 →
      ((∀ x, ∃ y ∈ S, C.rel.r x y) → φ (Cob3l.homMk C) = 1) ∧
        ∀ x, C.genus x = 0 → (∀ y ∈ S, ¬ C.rel.r x y) → φ (Cob3l.homMk C) = 0 := by
  obtain ⟨φ, hφ⟩ := (isLocal_closedValue (1 : ℤ) 0 S).exists_addMonoidHom
  refine ⟨φ, fun C hC => ⟨fun h => ?_, fun x hx h => ?_⟩⟩
  · rw [hφ, closedValue_eq_prod 1 0 S hC]
    refine prod_eq_one fun K hK => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hK
    obtain ⟨y, hy, hxy⟩ := h x
    have hpos : 0 < #{z ∈ S | C.cls z = C.cls x} :=
      card_pos.2 ⟨y, mem_filter.2 ⟨hy, (C.cls_eq_of_rel hxy).symm⟩⟩
    rw [← Nat.sub_add_cancel hpos, componentValue_succ, one_pow]
  · rw [hφ, closedValue_eq_prod 1 0 S hC]
    refine prod_eq_zero (mem_image_of_mem C.cls (mem_univ x)) ?_
    have h0 : #{y ∈ S | C.cls y = C.cls x} = 0 := card_eq_zero.2 <| filter_eq_empty_iff.2
      fun y hy hyx => h y hy ((mem_cls C).1 ((cls_eq_iff_mem C).1 hyx))
    rw [C.sup_genus_cls, hx, h0, componentValue_zero_zero_zero]

/-- A cobordism without closed components is not a torsion element. -/
theorem zsmul_homMk_eq_zero_iff {C : Cobordism O O'} (hC : C.closed = 0) (n : ℤ) :
    n • Cob3l.homMk C = 0 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  obtain ⟨φ, hφ⟩ := exists_markedValue (univ : Finset (Port O O'))
  have h1 := congrArg φ h
  rwa [map_zsmul, map_zero, (hφ C hC).1 fun x => ⟨x, mem_univ x, C.rel.refl x⟩, smul_eq_mul,
    mul_one] at h1

end BarNatan.Cob3l
