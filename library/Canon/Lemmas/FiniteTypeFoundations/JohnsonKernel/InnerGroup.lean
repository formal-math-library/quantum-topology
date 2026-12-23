/-
The automorphisms fixing the surface word that are inner modulo the word.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerWords

/-!
# The automorphisms inner modulo the surface word

The elements of the stabiliser of the surface word that are a conjugation modulo the normal
closure of the word form a normal subgroup: the kernel of capping the surface by a disc.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.innerGroup`: the subgroup.
-/

open QuotientGroup (mk)

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Aut)

variable {g : ℕ}

/-- A product of two automorphisms realises the product of their words. -/
theorem Realises.mul {α β : wordStabilizer g} {v w : FreeGroup (Fin g ⊕ Fin g)}
    (hv : Realises α v) (hw : Realises β w) : Realises (α * β) (v * w) := by
  refine realises_iff.2 fun z => ?_
  rw [Subgroup.coe_mul, MulAut.mul_apply,
    mk_apply_congr α (x := (β : Aut g) z) (y := w * z * w⁻¹) (realises_iff.1 hw z),
    realises_iff.1 hv]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, mul_assoc]

/-- The inverse realises the inverse word. -/
theorem Realises.inv {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : Realises α w) : Realises α⁻¹ w⁻¹ := by
  refine realises_iff.2 fun z => ?_
  have h := realises_iff.1 hw ((α : Aut g)⁻¹ z)
  rw [MulAut.apply_inv_self] at h
  rw [InvMemClass.coe_inv, h, QuotientGroup.mk_inv]
  group

/-- A conjugate realises the image of the word. -/
theorem Realises.conj {α : wordStabilizer g} {w : FreeGroup (Fin g ⊕ Fin g)}
    (hw : Realises α w) (β : wordStabilizer g) :
    Realises (β * α * β⁻¹) ((β : Aut g) w) := by
  refine realises_iff.2 fun z => ?_
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
  rw [mk_apply_congr β (y := w * (β : Aut g)⁻¹ z * w⁻¹) (realises_iff.1 hw _), map_mul, map_mul,
    map_inv, MulAut.apply_inv_self]
  rfl

variable (g) in
/-- **The automorphisms inner modulo the surface word.** -/
def innerGroup : Subgroup (wordStabilizer g) where
  carrier := {α | ∃ w, Realises α w}
  one_mem' := ⟨1, realises_iff.2 fun z => by simp⟩
  mul_mem' := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v * w, hv.mul hw⟩
  inv_mem' := fun ⟨w, hw⟩ => ⟨w⁻¹, hw.inv⟩

/-- Membership. -/
theorem mem_innerGroup {α : wordStabilizer g} : α ∈ innerGroup g ↔ ∃ w, Realises α w := Iff.rfl

instance : (innerGroup g).Normal := ⟨fun _ ⟨_, hw⟩ β => ⟨_, hw.conj β⟩⟩

end FiniteTypeFoundations.JohnsonKernel
