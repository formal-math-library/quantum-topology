/-
Tests for the groups involved in a group.
-/
import Canon.GroupTheory.Involved
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Group.IsInvolved`

* A quotient of `G`, a subgroup of finite index, and a subgroup of a finite group are involved;
  a quotient of an involved group is involved; what is involved in a subgroup of finite index
  is involved in the whole group.
* The alternating group on three letters is involved in the symmetric group on three letters
  but is not a quotient of it, so passing to a proper subgroup matters.
* A group of order two is not involved in a group of order three or in the rationals, and the
  symmetric group on three letters is not involved in the integers.
-/

namespace Group.InvolvedSanity

open Function

variable {F G : Type*} [Group F] [Group G]

/-- A quotient of the whole group is involved in it. -/
theorem isInvolved_of_surjective {f : G →* F} (hf : Surjective f) : IsInvolved F G :=
  ⟨⊤, inferInstance, f.comp (⊤ : Subgroup G).subtype, fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, trivial⟩, rfl⟩⟩

/-- Every group is involved in itself. -/
theorem isInvolved_self : IsInvolved G G :=
  isInvolved_of_surjective (f := MonoidHom.id G) surjective_id

/-- A subgroup of finite index is involved. -/
theorem isInvolved_subgroup (H : Subgroup G) [H.FiniteIndex] : IsInvolved H G :=
  ⟨H, inferInstance, MonoidHom.id H, surjective_id⟩

/-- Every subgroup of a finite group is involved in it. -/
theorem isInvolved_subgroup_of_finite [Finite G] (H : Subgroup G) : IsInvolved H G :=
  ⟨H, inferInstance, MonoidHom.id H, surjective_id⟩

/-- The trivial group is involved in every group. -/
theorem isInvolved_of_subsingleton [Subsingleton F] : IsInvolved F G :=
  isInvolved_of_surjective (f := 1) fun _ => ⟨1, Subsingleton.elim _ _⟩

/-- A quotient of an involved group is involved. -/
theorem isInvolved_quotient {F' : Type*} [Group F'] {q : F →* F'} (hq : Surjective q)
    (h : IsInvolved F G) : IsInvolved F' G := by
  obtain ⟨H, hH, f, hf⟩ := h
  exact ⟨H, hH, q.comp f, hq.comp hf⟩

/-- What is involved in a subgroup of finite index is involved in the whole group. -/
theorem isInvolved_of_isInvolved_subgroup {K : Subgroup G} [K.FiniteIndex]
    (h : IsInvolved F K) : IsInvolved F G := by
  obtain ⟨H, hH, f, hf⟩ := h
  refine ⟨H.map K.subtype, ⟨?_⟩, f.comp (H.equivMapOfInjective _ K.subtype_injective).symm,
    hf.comp (MulEquiv.surjective _)⟩
  rw [Subgroup.index_map_subtype]
  exact mul_ne_zero hH.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

/-- An involved group of a finite group is finite and its order divides that of the group. -/
theorem card_dvd_card [Finite G] (h : IsInvolved F G) : Nat.card F ∣ Nat.card G := by
  obtain ⟨H, -, f, hf⟩ := h
  exact (Subgroup.card_dvd_of_surjective f hf).trans (Subgroup.card_subgroup_dvd_card H)

/-- Only commutative groups are involved in a commutative group. -/
theorem mul_comm_of_isInvolved (hG : ∀ a b : G, a * b = b * a) (h : IsInvolved F G) (x y : F) :
    x * y = y * x := by
  obtain ⟨H, -, f, hf⟩ := h
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  rw [← map_mul, ← map_mul]
  exact congrArg f (Subtype.ext (hG a b))

/-- Every finite cyclic group is involved in the integers. -/
theorem isInvolved_zmod_int (n : ℕ) :
    IsInvolved (Multiplicative (ZMod n)) (Multiplicative ℤ) :=
  isInvolved_of_surjective (f := (Int.castAddHom (ZMod n)).toMultiplicative)
    (ZMod.intCast_surjective (n := n))

/-- The symmetric group on three letters is not involved in the integers. -/
theorem not_isInvolved_perm_int : ¬ IsInvolved (Equiv.Perm (Fin 3)) (Multiplicative ℤ) :=
  fun h => absurd (mul_comm_of_isInvolved mul_comm h (Equiv.swap 0 1) (Equiv.swap 1 2))
    (by decide)

/-- A group of order two is not involved in a group of order three. -/
theorem not_isInvolved_two_three :
    ¬ IsInvolved (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) := fun h => by
  have h2 := card_dvd_card h
  simp at h2

/-- The alternating group on three letters is involved in the symmetric group on three
letters. -/
theorem isInvolved_alternating_perm :
    IsInvolved (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3)) :=
  isInvolved_subgroup_of_finite _

/-- The alternating group on three letters is not a quotient of the symmetric group: a map to
it kills every transposition, and these generate. -/
theorem not_surjective_perm_alternating
    (f : Equiv.Perm (Fin 3) →* alternatingGroup (Fin 3)) : ¬ Surjective f := by
  intro hf
  have hsq : ∀ u : alternatingGroup (Fin 3), u ^ 2 = 1 → u = 1 := by decide
  have hswap : ∀ a b : Fin 3, a ≠ b → f (Equiv.swap a b) = 1 := fun a b _ =>
    hsq _ (by rw [sq, ← map_mul, Equiv.swap_mul_self, map_one])
  have hone : ∀ σ : Equiv.Perm (Fin 3), f σ = 1 := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact map_one f
    | swap_mul σ a b hab ih => rw [map_mul, hswap a b hab, ih, one_mul]
  obtain ⟨σ, hσ⟩ := hf ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.Perm.mem_alternatingGroup.2 (by simp [map_mul])⟩
  rw [hone σ] at hσ
  exact absurd hσ (by decide)

/-- A group of order two is not involved in the rationals, although it is a quotient of the
subgroup of integers: the only subgroup of finite index of the rationals is the whole group. -/
theorem not_isInvolved_two_rat :
    ¬ IsInvolved (Multiplicative (ZMod 2)) (Multiplicative ℚ) := by
  rintro ⟨H, hH, f, hf⟩
  have htop : ∀ a : Multiplicative ℚ, a ∈ H := by
    intro a
    have hn : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hH.index_ne_zero
    have hmem := H.pow_index_mem (Multiplicative.ofAdd (a.toAdd / H.index))
    rwa [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn, ofAdd_toAdd] at hmem
  obtain ⟨x, hx⟩ := hf (Multiplicative.ofAdd 1)
  let y : H := ⟨Multiplicative.ofAdd (x.1.toAdd / 2), htop _⟩
  have hy : y * y = x := by
    apply Subtype.ext
    change Multiplicative.ofAdd (x.1.toAdd / 2 + x.1.toAdd / 2) = x.1
    rw [add_halves, ofAdd_toAdd]
  have hsq : ∀ u : Multiplicative (ZMod 2), u * u ≠ Multiplicative.ofAdd 1 := by decide
  exact hsq (f y) (by rw [← map_mul, hy, hx])

end Group.InvolvedSanity
