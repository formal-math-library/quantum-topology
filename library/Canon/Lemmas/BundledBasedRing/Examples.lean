/-
Based rings as objects: the involution is determined, every ring with a based basis gives one,
and the first examples.
-/
import Canon.Lemmas.ZPlusRing.Basic
import Canon.Lemmas.ZPlusRing.Examples
import Canon.RingTheory.BundledBasedRing
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Examples of bundled based rings

Lemmas and examples for `BundledBasedRing` of `Canon.RingTheory.BundledBasedRing`.

* `BundledBasedRing.star_eq_of_tau`: the involution of a based ring is the only map `s` of the
  index set with `τ (b (s j) * b j) = 1` for all `j`.
* `BundledBasedRing.ofIsBasedRing b h`: the based ring made of a ring with a `ℤ`-basis `b` for
  which `IsBasedRing b` holds; its involution is the one that exists.
* `BundledBasedRing.int`: the integers with the basis `1`.
* `BundledBasedRing.groupRing G`: the group ring `ℤG` of a group `G` with the basis of group
  elements and the involution `g ↦ g⁻¹`.
-/

universe u

namespace BundledBasedRing

open Module

/-- The involution of a based ring is determined by its basis: a map `s` of the index set with
`τ (b (s j) * b j) = 1` for every `j` is the involution. -/
theorem star_eq_of_tau (R : BundledBasedRing.{u}) (s : R.Index → R.Index)
    (h : ∀ j, ZPlusRingB.tau R.basis (R.basis (s j) * R.basis j) = 1) : s = R.star :=
  ZPlusRingB.star_unique h R.tau_mul_of_ne

/-- The based ring made of a ring `A` with a `ℤ`-basis `b` that satisfies `IsBasedRing b`. The
involution is the one whose existence `IsBasedRing b` asserts; by
`BundledBasedRing.star_eq_of_tau` it is the only possible one. -/
noncomputable def ofIsBasedRing {A ι : Type u} [Ring A] (b : Basis ι ℤ A) (h : IsBasedRing b) :
    BundledBasedRing.{u} where
  carrier := A
  Index := ι
  basis := b
  isBasedRing := h
  star := h.2.choose
  star_involutive := h.2.choose_spec.1
  star_mul := h.2.choose_spec.2.1
  tau_star_mul := h.2.choose_spec.2.2.1
  tau_mul_of_ne := h.2.choose_spec.2.2.2

/-- The involution of `BundledBasedRing.ofIsBasedRing b h` is any map `s` of the index set with
`τ (b (s j) * b j) = 1` for every `j`. -/
theorem ofIsBasedRing_star {A ι : Type u} [Ring A] (b : Basis ι ℤ A) (h : IsBasedRing b)
    (s : ι → ι) (hs : ∀ j, ZPlusRingB.tau b (b (s j) * b j) = 1) :
    (ofIsBasedRing b h).star = s :=
  (star_eq_of_tau (ofIsBasedRing b h) s hs).symm

/-- The ring with its distinguished basis underlying a bundled based ring is a based ring of
finite rank, a multifusion ring, exactly when its index set is finite. -/
theorem isMultifusionRing_iff (R : BundledBasedRing.{u}) :
    IsMultifusionRing R.basis ↔ Finite R.Index :=
  ⟨fun h => h.2, fun h => ⟨R.isBasedRing, h⟩⟩

section Int

/-- In the ring of integers with the basis `1`, the map `τ` is the identity. -/
theorem tau_singleton (n : ℤ) : ZPlusRingB.tau (Basis.singleton Unit ℤ) n = n := by
  have h1 : ZPlusRingB.unitIndices (Basis.singleton Unit ℤ) = Set.univ := by
    ext i
    simp [ZPlusRingB.unitIndices]
  rw [ZPlusRingB.tau_apply, h1, Basis.constr_apply_fintype]
  simp

/-- The additive map of the integers that fixes the basis element `1` reverses products. -/
theorem constr_singleton_mul (x y : ℤ) :
    (Basis.singleton Unit ℤ).constr ℤ (fun i : Unit => Basis.singleton Unit ℤ (id i)) (x * y) =
      (Basis.singleton Unit ℤ).constr ℤ (fun i : Unit => Basis.singleton Unit ℤ (id i)) y *
        (Basis.singleton Unit ℤ).constr ℤ (fun i : Unit => Basis.singleton Unit ℤ (id i)) x := by
  have h : (Basis.singleton Unit ℤ).constr ℤ
      (fun i : Unit => Basis.singleton Unit ℤ (id i)) = LinearMap.id :=
    (Basis.singleton Unit ℤ).ext fun i => by simp
  rw [h]
  exact mul_comm x y

/-- In the ring of integers with the basis `1`, `τ (1 * 1) = 1`. -/
theorem tau_singleton_mul_self (j : Unit) :
    ZPlusRingB.tau (Basis.singleton Unit ℤ)
      (Basis.singleton Unit ℤ (id j) * Basis.singleton Unit ℤ j) = 1 := by
  rw [tau_singleton]
  simp

/-- The integers with the basis `1` as a based ring; the involution is the identity. -/
noncomputable def int : BundledBasedRing.{0} where
  carrier := ℤ
  Index := Unit
  basis := Basis.singleton Unit ℤ
  isBasedRing :=
    ⟨⟨fun i j k => by simp, fun i => by simp⟩, id, fun _ => rfl, constr_singleton_mul,
      tau_singleton_mul_self, fun i j hij => absurd (Subsingleton.elim i (id j)) hij⟩
  star := id
  star_involutive _ := rfl
  star_mul := constr_singleton_mul
  tau_star_mul := tau_singleton_mul_self
  tau_mul_of_ne i j hij := absurd (Subsingleton.elim i (id j)) hij

/-- The set of members of the basis of the based ring of integers is `{1}`. -/
theorem range_basis_int : Set.range int.basis = ({1} : Set ℤ) := by
  ext n
  constructor
  · rintro ⟨i, rfl⟩
    exact Basis.singleton_apply Unit ℤ i
  · rintro rfl
    exact ⟨(), Basis.singleton_apply Unit ℤ ()⟩

end Int

section GroupRing

variable (G : Type u) [Group G]

/-- In a group ring with the basis of group elements the map `τ` is the coefficient of the
identity element. -/
theorem tau_monoidAlgebra_basis (x : MonoidAlgebra ℤ G) :
    ZPlusRingB.tau (MonoidAlgebra.basis G ℤ) x = x.coeff 1 :=
  MonoidAlgebra.basis_constr_indicator_apply x

/-- In a group ring `τ (g⁻¹ * g) = 1`. -/
theorem tau_monoidAlgebra_basis_inv_mul (g : G) :
    ZPlusRingB.tau (MonoidAlgebra.basis G ℤ)
      (MonoidAlgebra.basis G ℤ g⁻¹ * MonoidAlgebra.basis G ℤ g) = 1 := by
  classical
  rw [tau_monoidAlgebra_basis, MonoidAlgebra.coeff_basis_mul_basis_one, if_pos rfl]

/-- In a group ring `τ (g * h) = 0` for `g ≠ h⁻¹`. -/
theorem tau_monoidAlgebra_basis_mul_of_ne (g h : G) (hne : g ≠ h⁻¹) :
    ZPlusRingB.tau (MonoidAlgebra.basis G ℤ)
      (MonoidAlgebra.basis G ℤ g * MonoidAlgebra.basis G ℤ h) = 0 := by
  classical
  rw [tau_monoidAlgebra_basis, MonoidAlgebra.coeff_basis_mul_basis_one, if_neg hne]

/-- The group ring `ℤG` of a group `G` as a based ring: the basis consists of the group
elements and the involution is `g ↦ g⁻¹`. The group need not be finite. -/
noncomputable def groupRing : BundledBasedRing.{u} where
  carrier := MonoidAlgebra ℤ G
  Index := G
  basis := MonoidAlgebra.basis G ℤ
  isBasedRing := by
    classical
    exact ⟨⟨fun g h k => MonoidAlgebra.basis_repr_mul_nonneg g h k,
      fun g => MonoidAlgebra.basis_repr_one_nonneg g⟩, fun g => g⁻¹, inv_inv,
      MonoidAlgebra.basis_constr_inv_mul, tau_monoidAlgebra_basis_inv_mul G,
      tau_monoidAlgebra_basis_mul_of_ne G⟩
  star := fun g => g⁻¹
  star_involutive := inv_inv
  star_mul := MonoidAlgebra.basis_constr_inv_mul
  tau_star_mul := tau_monoidAlgebra_basis_inv_mul G
  tau_mul_of_ne := tau_monoidAlgebra_basis_mul_of_ne G

/-- The set of members of the basis of the based group ring is the set of group elements. -/
theorem range_basis_groupRing :
    Set.range (groupRing G).basis = Set.range (MonoidAlgebra.of ℤ G) := by
  have h : ∀ g : G, MonoidAlgebra.basis G ℤ g = MonoidAlgebra.of ℤ G g := fun g => by
    rw [MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]
  exact congrArg Set.range (funext h)

end GroupRing

end BundledBasedRing
