/-
Deleted clasps under a plat of leaves.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Plat
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.TwoLeaves

/-!
# Deleted clasps under a plat of leaves

When what is under the braid of a plat of leaves deletes the clasps of two families of places, the
plat does not see twists which join the families, whatever its caps.

## Main results

* `FiniteTypeFoundations.LinkedRings.slotEq_plug_leafPlat_of_deletes`.
-/

open CategoryTheory MonoidalCategory Braid

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) {Z T : C}

/-- What is under the braid of a plat of leaves in the slots of a braid. -/
def plugBelow {L : List C} {n : ℕ} (e : ↥(PureBraidGroup n)) (ι : Z ⟶ prodList L) :
    Z ⟶ prodList (L ++ legsList s s' n) :=
  (ρ_ Z).inv ≫ Z ◁ clasped η ev n (braidMap (List.replicate n s) List.length_replicate e) ≫
    (ι ⊗ₘ (legsIso s s' n).inv) ≫ (appendIso L (legsList s s' n)).hom

theorem plug_leafPlat_eq {L : List C} {n N : ℕ} (e : ↥(PureBraidGroup n))
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (x : ↥(PureBraidGroup N))
    (τ : prodList L ⟶ T) (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) :
    plug η ev e (leafPlat hN ι x τ κ) = plugBelow η ev e ι ≫ braidMap (L ++ legsList s s' n) hN x ≫
      (appendIso L (legsList s s' n)).inv ≫
        (τ ⊗ₘ ((legsIso s s' n).hom ≫ capsList κ)) ≫ (ρ_ T).hom := by
  simp only [plug, leafPlat, plugBelow, Category.assoc]

/-- **A plat of leaves does not see the deleted clasps.** -/
theorem slotEq_plug_leafPlat_of_deletes {L : List C} {n N : ℕ} (e : ↥(PureBraidGroup n))
    (hN : (L ++ legsList s s' n).length = N) (ι : Z ⟶ prodList L) (τ : prodList L ⟶ T)
    (κ : Fin n → (s ⊗ s' ⟶ 𝟙_ C)) {R : Fin N → Fin N → Prop}
    (h : ∀ a b : Fin N, R a b → ∀ x y : ↥(PureBraidGroup N),
      (x : BraidGroup N) = PureBraidGroup.A a b → y ∈ Subgroup.normalClosure {x} →
        SlotEq Ψ (plugBelow η ev e ι ≫ braidMap (L ++ legsList s s' n) hN y)
          (plugBelow η ev e ι))
    {x y : ↥(PureBraidGroup N)} (hxy : x⁻¹ * y ∈ Subgroup.normalClosure
      {z : ↥(PureBraidGroup N) | ∃ a b, R a b ∧ (z : BraidGroup N) = PureBraidGroup.A a b}) :
    SlotEq Ψ (plug η ev e (leafPlat hN ι x τ κ)) (plug η ev e (leafPlat hN ι y τ κ)) := by
  let F : ↥(PureBraidGroup N) → (Z ⟶ T) := fun u => plug η ev e (leafPlat hN ι u τ κ)
  let Good : Subgroup ↥(PureBraidGroup N) :=
    { carrier := {z | ∀ u, SlotEq Ψ (F (u * z)) (F u)}
      one_mem' := fun u => .of_eq (by rw [mul_one])
      mul_mem' := fun {a b} ha hb u => by
        rw [← mul_assoc]; exact (hb (u * a)).trans (ha u)
      inv_mem' := fun {a} ha u => by
        simpa using (ha (u * a⁻¹)).symm }
  have hle : Subgroup.normalClosure {z : ↥(PureBraidGroup N) |
      ∃ a b, R a b ∧ (z : BraidGroup N) = PureBraidGroup.A a b} ≤ Good := by
    refine (Subgroup.closure_le _).2 fun z hz u => ?_
    obtain ⟨z₀, ⟨a, b, hab, hz₀⟩, hz'⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    have hmem : z ∈ Subgroup.normalClosure {z₀} := Subgroup.conjugatesOfSet_subset_normalClosure
      (Group.mem_conjugatesOfSet_iff.2 ⟨z₀, rfl, hz'⟩)
    have hd := h a b hab z₀ z hz₀ hmem
    simp only [F, plug_leafPlat_eq, braidMap_mul]
    refine (SlotEq.of_eq ?_).trans (hd.comp_right _)
    simp only [Category.assoc]
  have hF := hle hxy x
  rw [mul_inv_cancel_left] at hF
  exact hF.symm

end FiniteTypeFoundations.LinkedRings

end
