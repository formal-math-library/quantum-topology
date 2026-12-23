/-
Tests for primitive elements of free groups.
-/
import Canon.GroupTheory.Primitive
import Canon.GroupTheory.PrimitiveElement
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring

/-!
# Tests for `IsFreeGroup.IsPrimitiveElement`

* members of bases, their inverses and conjugates, and a product of two generators are primitive;
* invariance under isomorphisms;
* a primitive element is sent to a generator by some homomorphism to the integers, so the
  identity, proper powers and commutators are not primitive, and a primitive element is not a
  proper power;
* in the infinite cyclic group the primitive elements are the two generators;
* finite groups and commutative groups without a homomorphism onto the integers have none.
-/

namespace IsFreeGroup.IsPrimitiveElementSanity

open Multiplicative

universe u

variable {G H : Type u} [Group G] [Group H]

/-- A member of a free basis is primitive. -/
theorem isPrimitiveElement_basis {ι : Type u} (b : FreeGroupBasis ι G) (i : ι) :
    IsPrimitiveElement (b i) :=
  ⟨ι, b, i, rfl⟩

/-- A generator of a free group is primitive. -/
theorem isPrimitiveElement_of {ι : Type u} (i : ι) : IsPrimitiveElement (FreeGroup.of i) :=
  ⟨ι, FreeGroupBasis.ofFreeGroup ι, i, rfl⟩

/-- Isomorphisms carry primitive elements to primitive elements. -/
theorem isPrimitiveElement_map (e : G ≃* H) {g : G} (h : IsPrimitiveElement g) :
    IsPrimitiveElement (e g) := by
  obtain ⟨ι, b, i, rfl⟩ := h
  exact ⟨ι, b.map e, i, rfl⟩

/-- An element is primitive exactly when its image under an isomorphism is. -/
theorem isPrimitiveElement_map_iff (e : G ≃* H) (g : G) :
    IsPrimitiveElement (e g) ↔ IsPrimitiveElement g :=
  ⟨fun h => by simpa using isPrimitiveElement_map e.symm h, isPrimitiveElement_map e⟩

/-- Conjugates of primitive elements are primitive. -/
theorem isPrimitiveElement_conj (x : G) {g : G} (h : IsPrimitiveElement g) :
    IsPrimitiveElement (x * g * x⁻¹) :=
  isPrimitiveElement_map (MulAut.conj x) h

/-- The automorphism of a free group that inverts one generator. -/
def flipEquiv {ι : Type u} [DecidableEq ι] (i : ι) : FreeGroup ι ≃* FreeGroup ι :=
  let f := FreeGroup.lift fun j => if j = i then (FreeGroup.of j)⁻¹ else FreeGroup.of j
  have hf : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
    by_cases hj : j = i <;> simp [f, hj]
  MonoidHom.toMulEquiv f f hf hf

/-- The inverse of a primitive element is primitive. -/
theorem isPrimitiveElement_inv {g : G} (h : IsPrimitiveElement g) : IsPrimitiveElement g⁻¹ := by
  classical
  obtain ⟨ι, b, i, rfl⟩ := h
  refine ⟨ι, (FreeGroupBasis.ofFreeGroup ι).map ((flipEquiv i).trans b.repr.symm), i, ?_⟩
  change b.repr.symm (flipEquiv i (FreeGroup.of i)) = (b i)⁻¹
  simp [flipEquiv]
  rfl

/-- In the free group on `a` and `b` the product `a * b` is primitive. -/
theorem isPrimitiveElement_of_mul_of :
    IsPrimitiveElement (FreeGroup.of true * FreeGroup.of false) := by
  let f : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun x =>
    bif x then FreeGroup.of true * FreeGroup.of false else FreeGroup.of false
  let g : FreeGroup Bool →* FreeGroup Bool := FreeGroup.lift fun x =>
    bif x then FreeGroup.of true * (FreeGroup.of false)⁻¹ else FreeGroup.of false
  have h₁ : g.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [f, g]
  have h₂ : f.comp g = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [f, g]
  simpa [f] using isPrimitiveElement_map (MonoidHom.toMulEquiv f g h₁ h₂)
    (isPrimitiveElement_of true)

/-- Some homomorphism to the integers sends a primitive element to one. -/
theorem exists_hom_eq_one {g : G} (h : IsPrimitiveElement g) :
    ∃ φ : G →* Multiplicative ℤ, φ g = ofAdd 1 := by
  obtain ⟨ι, b, i, rfl⟩ := h
  exact ⟨b.lift fun _ => ofAdd 1, by simp⟩

/-- The identity is not primitive. -/
theorem not_isPrimitiveElement_one : ¬ IsPrimitiveElement (1 : G) := fun h => by
  obtain ⟨φ, hφ⟩ := exists_hom_eq_one h
  rw [map_one] at hφ
  exact absurd (congrArg toAdd hφ) (by simp)

/-- A commutator is not primitive. -/
theorem not_isPrimitiveElement_commutator (x y : G) :
    ¬ IsPrimitiveElement (x * y * x⁻¹ * y⁻¹) := fun h => by
  obtain ⟨φ, hφ⟩ := exists_hom_eq_one h
  have h1 := congrArg toAdd hφ
  simp at h1

/-- A primitive element is not a proper power. -/
theorem isPrimitive_of_isPrimitiveElement {g : G} (h : IsPrimitiveElement g) :
    Group.IsPrimitive g := by
  intro x n hn
  obtain ⟨φ, hφ⟩ := exists_hom_eq_one h
  have h1 : n * toAdd (φ x) = 1 := by
    have h2 := congrArg toAdd hφ
    rw [← hn, map_zpow, toAdd_zpow] at h2
    simpa [mul_comm] using h2
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1

/-- The square of an element is not primitive. -/
theorem not_isPrimitiveElement_sq (x : G) : ¬ IsPrimitiveElement (x ^ 2) := fun h => by
  rcases isPrimitive_of_isPrimitiveElement h x 2 (by simp [zpow_ofNat]) with h1 | h1 <;> omega

/-- In the infinite cyclic group the primitive elements are the two generators. -/
theorem isPrimitiveElement_ofAdd_iff (n : ℤ) :
    IsPrimitiveElement (ofAdd n : Multiplicative ℤ) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    exact isPrimitive_of_isPrimitiveElement h (ofAdd 1) n
      (by rw [← ofAdd_zsmul]; simp)
  · have h1 : IsPrimitiveElement (ofAdd (1 : ℤ) : Multiplicative ℤ) :=
      ⟨Unit, (FreeGroupBasis.ofFreeGroup Unit).map FreeGroup.mulEquivIntOfUnique, (), by
        rfl⟩
    rintro (rfl | rfl)
    · exact h1
    · exact isPrimitiveElement_inv h1

/-- A finite group has no primitive element. -/
theorem not_isPrimitiveElement_of_finite [Finite G] (g : G) : ¬ IsPrimitiveElement g := fun h => by
  obtain ⟨φ, hφ⟩ := exists_hom_eq_one h
  have h1 := congrArg toAdd (congrArg φ (pow_orderOf_eq_one g))
  rw [map_pow, map_one, hφ] at h1
  simp at h1
  exact h1 (isOfFinOrder_of_finite g)

end IsFreeGroup.IsPrimitiveElementSanity
