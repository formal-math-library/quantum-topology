import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Tactic.Ring

/-!
# Framed implementation of automorphisms

A group of operators `G` contains the images `Φ w` of the elements of a group `Π`, a central
correction `t` and the lifts `L a` of automorphisms `a` of a module.  An automorphism `ρ` of `Π`
is implemented by `a` with the framing `N` when conjugation by `L a` carries `Φ w` to `Φ (ρ w)`
times `t ^ (N w - N (ρ w))`.  The implemented automorphisms form a group.

## Main definitions

* `DefectTQFT.Implements Φ t N L ρ a`: `a` implements `ρ`.
* `DefectTQFT.implementedAut`: the group of implemented automorphisms.

## Main results

* `DefectTQFT.Implements.of_generators`: for a framing that changes by a homomorphism the
  generators of a free group suffice.
-/

namespace DefectTQFT

variable {F G A : Type*} [Group F] [Group G] [Group A] {Φ : F →* G} {t : G} {N : F → ℤ}
  {L : A →* G}

/-- `a` implements `ρ` with the framing `N`. -/
def Implements (Φ : F →* G) (t : G) (N : F → ℤ) (L : A →* G) (ρ : MulAut F) (a : A) : Prop :=
  ∀ w, L a * Φ w * (L a)⁻¹ = t ^ (N w - N (ρ w)) * Φ (ρ w)

/-- The unit implements the identity. -/
theorem implements_one : Implements Φ t N L 1 1 := fun w => by simp

/-- A product implements the composite. -/
theorem Implements.mul {ρ σ : MulAut F} {a b : A} (ha : Implements Φ t N L ρ a)
    (hb : Implements Φ t N L σ b) (hc : ∀ a, Commute (L a) t) :
    Implements Φ t N L (ρ * σ) (a * b) := fun w => by
  have h := ha (σ w)
  rw [MulAut.mul_apply, map_mul, mul_inv_rev,
    show L a * L b * Φ w * ((L b)⁻¹ * (L a)⁻¹) = L a * (L b * Φ w * (L b)⁻¹) * (L a)⁻¹ by
      simp [mul_assoc],
    hb w, ← mul_assoc (L a), ((hc a).zpow_right _).eq, mul_assoc (t ^ _) (L a),
    mul_assoc (t ^ _), h, ← mul_assoc, ← zpow_add]
  congr 2
  ring

/-- The inverse implements the inverse. -/
theorem Implements.inv {ρ : MulAut F} {a : A} (ha : Implements Φ t N L ρ a)
    (hc : ∀ a, Commute (L a) t) : Implements Φ t N L ρ⁻¹ a⁻¹ := fun w => by
  have h := ha (ρ⁻¹ w)
  rw [MulAut.apply_inv_self] at h
  rw [map_inv, inv_inv]
  calc (L a)⁻¹ * Φ w * L a =
      (L a)⁻¹ * (t ^ (N w - N (ρ⁻¹ w)) * (L a * Φ (ρ⁻¹ w) * (L a)⁻¹)) * L a := by
        rw [h, ← mul_assoc (t ^ _), ← zpow_add, sub_add_sub_cancel, sub_self, zpow_zero, one_mul]
    _ = (L a)⁻¹ * t ^ (N w - N (ρ⁻¹ w)) * L a * Φ (ρ⁻¹ w) := by
        simp [mul_assoc]
    _ = _ := by
        rw [((hc a).zpow_right _).inv_left.eq, mul_assoc (t ^ _), inv_mul_cancel, mul_one]

/-- The group of the automorphisms that are implemented. -/
def implementedAut (Φ : F →* G) (t : G) (N : F → ℤ) (L : A →* G) (hc : ∀ a, Commute (L a) t) :
    Subgroup (MulAut F) where
  carrier := {ρ | ∃ a, Implements Φ t N L ρ a}
  one_mem' := ⟨1, implements_one⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, ha.mul hb hc⟩
  inv_mem' := fun ⟨a, ha⟩ => ⟨a⁻¹, ha.inv hc⟩

/-- For a framing that vanishes on the generators and changes by a homomorphism, implementation
on the generators of a free group suffices. -/
theorem Implements.of_generators {ι : Type*} {Φ : FreeGroup ι →* G} {N : FreeGroup ι → ℤ}
    {ρ : MulAut (FreeGroup ι)} {a : A} (hN : ∀ i, N (.of i) = 0)
    (hadd : ∀ u v, N (ρ (u * v)) - N (u * v) = (N (ρ u) - N u) + (N (ρ v) - N v))
    (ht : ∀ w, Commute t (Φ w))
    (h : ∀ i, L a * Φ (.of i) * (L a)⁻¹ = t ^ (-N (ρ (.of i))) * Φ (ρ (.of i))) :
    Implements Φ t N L ρ a := by
  let f : FreeGroup ι →* G :=
    { toFun := fun w => L a * Φ w * (L a)⁻¹
      map_one' := by simp
      map_mul' := fun u v => by simp [mul_assoc] }
  let f' : FreeGroup ι →* G :=
    { toFun := fun w => t ^ (N w - N (ρ w)) * Φ (ρ w)
      map_one' := by
        have := hadd 1 1
        simp only [mul_one, map_one] at this ⊢
        rw [show N (1 : FreeGroup ι) - N 1 = 0 from sub_self _, zpow_zero]
      map_mul' := fun u v => by
        have := hadd u v
        rw [show N (u * v) - N (ρ (u * v)) = (N u - N (ρ u)) + (N v - N (ρ v)) by omega,
          zpow_add, _root_.map_mul, _root_.map_mul, mul_assoc, ← mul_assoc _ (Φ (ρ u)),
          ((ht (ρ u)).zpow_left _).eq]
        simp [mul_assoc] }
  have : f = f' := FreeGroup.ext_hom f f' fun i => by
    simp only [f, f', MonoidHom.coe_mk, OneHom.coe_mk, h i, hN i, zero_sub]
  exact fun w => DFunLike.congr_fun this w

end DefectTQFT
