import Canon.Lemmas.ComplementaryLemmas.HomotopyColimit.Polynomial
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Final

/-!
# Shapes of colimits missing in the derived category of a polynomial ring

The derived category of modules over `k[X]` has no colimits of the shapes `ℕ`, `ℚ_{>0}` and
`(ℚ_{>0})ᵒᵈ`, in which the source takes the colimits of its functors with partially compact
support.
-/

open CategoryTheory Limits Polynomial

universe u v w

namespace ComplementaryLemmas.Telescope

/-- A category with colimits over the positive rationals has colimits of sequences. -/
theorem hasColimitsOfShape_nat_of_rat {C : Type u} [Category.{v} C]
    [HasColimitsOfShape (Set.Ioi (0 : ℚ)) C] : HasColimitsOfShape ℕ C := by
  let l : Set.Ioi (0 : ℚ) → ℕ := fun a ↦ ⌈(a : ℚ)⌉₊ - 1
  let r : ℕ → Set.Ioi (0 : ℚ) := fun n ↦ ⟨n + 1, Set.mem_Ioi.2 n.cast_add_one_pos⟩
  have hlr : GaloisConnection l r := fun a n ↦ by
    change ⌈(a : ℚ)⌉₊ - 1 ≤ n ↔ (a : ℚ) ≤ n + 1
    rw [Nat.sub_le_iff_le_add, Nat.ceil_le, Nat.cast_add, Nat.cast_one]
  have hr : hlr.monotone_u.functor.Final :=
    have := hlr.adjunction.isRightAdjoint
    Functor.final_of_isRightAdjoint _
  refine ⟨fun F ↦ ?_⟩
  have e : hlr.monotone_u.functor ⋙ hlr.monotone_l.functor ≅ 𝟭 ℕ :=
    NatIso.ofComponents (fun n ↦ eqToIso (by
      change ⌈((n : ℚ) + 1)⌉₊ - 1 = n
      rw [← Nat.cast_add_one, Nat.ceil_natCast, Nat.add_sub_cancel])) fun _ ↦ Subsingleton.elim _ _
  have : HasColimit (hlr.monotone_u.functor ⋙ hlr.monotone_l.functor ⋙ F) := inferInstance
  exact hasColimit_of_iso (F := hlr.monotone_u.functor ⋙ hlr.monotone_l.functor ⋙ F)
    ((Functor.leftUnitor F).symm ≪≫ Functor.isoWhiskerRight e.symm F ≪≫ Functor.associator _ _ _)

/-- The positive rationals are isomorphic to their opposite order, by inversion. -/
def ratInvIso : Set.Ioi (0 : ℚ) ≃o (Set.Ioi (0 : ℚ))ᵒᵈ where
  toFun a := OrderDual.toDual ⟨(a : ℚ)⁻¹, Set.mem_Ioi.2 (inv_pos.2 a.2)⟩
  invFun a := ⟨(OrderDual.ofDual a).1⁻¹, Set.mem_Ioi.2 (inv_pos.2 (OrderDual.ofDual a).2)⟩
  left_inv a := Subtype.ext (inv_inv _)
  right_inv a := Subtype.ext (inv_inv _)
  map_rel_iff' {a b} := by
    change (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ ↔ (a : ℚ) ≤ b
    exact inv_le_inv₀ b.2 a.2

section Polynomial

variable (k : Type u) [Field k] [HasDerivedCategory (ModuleCat.{u} k[X])]

/-- The derived category of modules over `k[X]` has no colimits of sequences. -/
theorem not_hasColimitsOfShape_nat :
    ¬ HasColimitsOfShape ℕ (DerivedCategory (ModuleCat.{u} k[X])) := fun _ ↦
  not_hasColimit_mul (X_ne_zero (R := k)) (fun a ha ↦ by
    by_contra h
    obtain ⟨b, hb⟩ := ha (a.natDegree + 1)
    have hb0 : b ≠ 0 := by rintro rfl; exact h (by rw [hb, mul_zero])
    have := congrArg natDegree hb
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hb0, natDegree_X_pow] at this
    omega) inferInstance

/-- The derived category of modules over `k[X]` has no colimits over the positive rationals. -/
theorem not_hasColimitsOfShape_rat :
    ¬ HasColimitsOfShape (Set.Ioi (0 : ℚ)) (DerivedCategory (ModuleCat.{u} k[X])) := fun _ ↦
  not_hasColimitsOfShape_nat k hasColimitsOfShape_nat_of_rat

/-- The derived category of modules over `k[X]` has no colimits over the positive rationals in
the opposite order. -/
theorem not_hasColimitsOfShape_ratDual :
    ¬ HasColimitsOfShape (Set.Ioi (0 : ℚ))ᵒᵈ (DerivedCategory (ModuleCat.{u} k[X])) := fun _ ↦
  not_hasColimitsOfShape_rat k (hasColimitsOfShape_of_equivalence ratInvIso.symm.equivalence)

end Polynomial

end ComplementaryLemmas.Telescope
