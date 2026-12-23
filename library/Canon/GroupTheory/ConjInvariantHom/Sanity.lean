import Canon.GroupTheory.ConjInvariantHom
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Tests for conjugation-invariant homomorphisms

The description for a normal subgroup, the whole group, restrictions of homomorphisms of the
ambient group, and a homomorphism of a normal subgroup that conjugation reverses.
-/

namespace Subgroup.ConjInvariantHomSanity

variable {G : Type*} [Group G] {A : Type*} [CommGroup A]

/-- For a normal subgroup the condition is invariance under the conjugation action. -/
theorem mem_iff {K : Subgroup G} [hK : K.Normal] (f : K →* A) :
    f ∈ K.conjInvariantHoms A ↔
      ∀ (φ : G) (a : K), f ⟨φ * a * φ⁻¹, hK.conj_mem a a.2 φ⟩ = f a :=
  ⟨fun h φ a => h φ a _ rfl, fun h φ a b hb =>
    (congrArg f (Subtype.ext hb : b = ⟨φ * a * φ⁻¹, hK.conj_mem a a.2 φ⟩)).trans (h φ a)⟩

/-- Restrictions of homomorphisms of the whole group are invariant. -/
theorem comp_subtype_mem (K : Subgroup G) (F : G →* A) :
    F.comp K.subtype ∈ K.conjInvariantHoms A := fun φ a b h => by
  simp [h]

/-- For the whole group every homomorphism is invariant. -/
theorem conjInvariantHoms_top : (⊤ : Subgroup G).conjInvariantHoms A = ⊤ := by
  refine eq_top_iff.2 fun f _ φ a b h => ?_
  have hb : b = ⟨φ, mem_top _⟩ * a * (⟨φ, mem_top _⟩ : (⊤ : Subgroup G))⁻¹ := Subtype.ext h
  rw [hb, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The automorphism of `ℤ` that changes the sign, as an action of the group of order two. -/
def signAction : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u := AddEquiv.toMultiplicative
    { toFun := fun n => (u : ℤ) * n
      invFun := fun n => (u : ℤ) * n
      left_inv := fun n => by
        simp only
        rw [← mul_assoc, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, one_mul]
      right_inv := fun n => by
        simp only
        rw [← mul_assoc, ← Units.val_mul, ← sq, Int.units_sq, Units.val_one, one_mul]
      map_add' := mul_add _ }
  map_one' := MulEquiv.ext fun n => one_mul (Multiplicative.toAdd n)
  map_mul' u v := MulEquiv.ext fun n => mul_assoc (u : ℤ) v (Multiplicative.toAdd n)

/-- Invariance is a condition: in the infinite dihedral group the identification of the
translations with `ℤ` is reversed by a reflection. -/
theorem exists_not_mem :
    ∃ (G : Type) (_ : Group G) (K : Subgroup G) (f : K →* Multiplicative ℤ),
      f ∉ K.conjInvariantHoms (Multiplicative ℤ) := by
  refine ⟨SemidirectProduct (Multiplicative ℤ) ℤˣ signAction, inferInstance,
    (SemidirectProduct.inl : Multiplicative ℤ →*
      SemidirectProduct (Multiplicative ℤ) ℤˣ signAction).range, ?_⟩
  let i := MonoidHom.ofInjective
    (SemidirectProduct.inl_injective (φ := signAction))
  refine ⟨i.symm.toMonoidHom, fun h => ?_⟩
  have h1 := h (SemidirectProduct.inr (-1)) (i (Multiplicative.ofAdd 1))
    (i (signAction (-1) (Multiplicative.ofAdd 1))) (SemidirectProduct.inl_aut _ _)
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end Subgroup.ConjInvariantHomSanity
