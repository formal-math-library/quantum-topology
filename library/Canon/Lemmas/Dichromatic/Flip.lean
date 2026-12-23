/-
Turning a closed braid over: the word with every index reflected.
-/
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Dichromatic.CutTrace

/-!
# The trace of a closed braid and of the braid turned over

Conjugation by the Garside element reflects the indices of the letters and reverses the slots, so
the trace of a braid preceded by a tensor product of endomorphisms is the trace of the reflected
braid preceded by the reversed tensor product.

## Main results

* `ReshetikhinTuraev.ribbonTrace_tensorPowMap_flip`.
-/

universe v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid

variable {n : ℕ}

/-- The braid word with every index `i` replaced by `n - 2 - i`. -/
def flipWord (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  w.map fun a => (a.1.rev, a.2)

/-- The reflected word is the conjugate by the Garside element. -/
theorem mk_flipWord (w : List (Fin (n - 1) × Bool)) :
    BraidGroup.mk n (FreeGroup.mk (flipWord w)) =
      (garside n)⁻¹ * BraidGroup.mk n (FreeGroup.mk w) * garside n := by
  induction w with
  | nil => simp [flipWord, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    rw [show flipWord ((i, s) :: w) = (i.rev, s) :: flipWord w from rfl,
      show FreeGroup.mk ((i.rev, s) :: flipWord w) =
        FreeGroup.mk [(i.rev, s)] * FreeGroup.mk (flipWord w) from rfl,
      show FreeGroup.mk ((i, s) :: w) = FreeGroup.mk [(i, s)] * FreeGroup.mk w from rfl,
      map_mul, map_mul, ih]
    have h : BraidGroup.mk n (FreeGroup.mk [(i.rev, s)]) =
        (garside n)⁻¹ * BraidGroup.mk n (FreeGroup.mk [(i, s)]) * garside n := by
      cases s
      · rw [show FreeGroup.mk [(i.rev, false)] = (FreeGroup.of i.rev)⁻¹ from rfl,
          show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv,
          BraidGroup.mk_of, BraidGroup.mk_of, ← garside_inv_mul_σ_mul_garside i]
        group
      · exact (garside_inv_mul_σ_mul_garside i).symm
    rw [h]
    group

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The trace of a braid preceded by a tensor product is the trace of the reflected braid
preceded by the reversed tensor product. -/
theorem ribbonTrace_tensorPowMap_flip (θ : 𝟭 C ≅ 𝟭 C) {Z : C} (f : Fin n → (Z ⟶ Z))
    (w : List (Fin (n - 1) × Bool)) :
    ribbonTrace θ (braidClosureValue.tensorPowMap n f ≫
        (rep Z n (BraidGroup.mk n (FreeGroup.mk w))).hom) =
      ribbonTrace θ (braidClosureValue.tensorPowMap n (f ∘ Fin.rev) ≫
        (rep Z n (BraidGroup.mk n (FreeGroup.mk (flipWord w)))).hom) := by
  have hw : BraidGroup.mk n (FreeGroup.mk w) =
      garside n * BraidGroup.mk n (FreeGroup.mk (flipWord w)) * (garside n)⁻¹ := by
    rw [mk_flipWord]
    group
  have hrev : f ∘ ⇑(BraidGroup.toPerm n (garside n)⁻¹)⁻¹ = f ∘ Fin.rev := by
    rw [map_inv, inv_inv, toPerm_garside]
    rfl
  have h := tensorPowMap_comp_rep (garside n)⁻¹ f
  rw [hrev] at h
  rw [hw, map_mul, map_mul]
  change ribbonTrace θ (_ ≫ (rep Z n (garside n)⁻¹).hom ≫
    (rep Z n (BraidGroup.mk n (FreeGroup.mk (flipWord w)))).hom ≫ (rep Z n (garside n)).hom) = _
  rw [reassoc_of% h, map_inv]
  change ribbonTrace θ ((rep Z n (garside n)).inv ≫ _) = _
  rw [ribbonTrace_comm]
  simp only [Category.assoc]
  have k1 : (rep Z n (garside n)).hom ≫ (rep Z n (garside n)).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [k1, Category.comp_id]

end ReshetikhinTuraev
