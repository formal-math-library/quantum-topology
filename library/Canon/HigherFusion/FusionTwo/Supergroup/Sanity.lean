import Canon.HigherFusion.FusionTwo.Supergroup
import Canon.RingTheory.Frobenius.Super
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Tests for finite supergroups

Fermion parity alone is fermionic and the point is not; `(ℤ/4, 2)` is a fermionic supergroup with
cyclic group; a transposition is the `ε` of no supergroup structure on the symmetric group on
three letters; isomorphisms must carry `ε` to `ε`.
-/

namespace HigherFusion.FiniteSupergroup

/-- The inverse of an isomorphism of finite supergroups. -/
def Iso.symm {S T : FiniteSupergroup.{0}} (e : Iso S T) : Iso T S :=
  ⟨e.1.symm, (MulEquiv.symm_apply_eq e.1).2 e.2.symm⟩

/-- Fermion parity alone has emergent fermions. -/
theorem isFermionic_fermionParity : fermionParity.IsFermionic :=
  show (-1 : ℤˣ) ≠ 1 by decide

/-- The supergroup with one element has no fermions. -/
theorem not_isFermionic_point : ¬ point.IsFermionic :=
  fun h => h rfl

/-- The cyclic group of order four with its element of order two. -/
def cyclicFour : FiniteSupergroup.{0} where
  carrier := Multiplicative (ZMod 4)
  parity := Multiplicative.ofAdd 2
  parity_mem_center := Subgroup.mem_center_iff.2 fun g => mul_comm g _
  parity_mul_self := rfl

/-- The supergroup `(ℤ/4, 2)` is fermionic. -/
theorem isFermionic_cyclicFour : cyclicFour.IsFermionic :=
  fun h => absurd (show (2 : ZMod 4) = 0 from congrArg Multiplicative.toAdd h) (by decide)

/-- The quaternion group with `ε = -1`. -/
def quaternionEight : FiniteSupergroup.{0} where
  carrier := QuaternionGroup 2
  parity := QuaternionGroup.a 2
  parity_mem_center := Subgroup.mem_center_iff.2 (by decide)
  parity_mul_self := rfl

/-- The quaternion group is a fermionic supergroup that is not abelian. -/
theorem isFermionic_quaternionEight :
    quaternionEight.IsFermionic ∧
      QuaternionGroup.a (1 : ZMod (2 * 2)) * QuaternionGroup.xa 0 ≠
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 :=
  ⟨show (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 by decide, by decide⟩

/-- A fermionic element has order two. -/
theorem orderOf_parity (S : FiniteSupergroup.{0}) (h : S.IsFermionic) :
    orderOf S.parity = 2 :=
  orderOf_eq_prime ((pow_two _).trans S.parity_mul_self) h

/-- A transposition squares to the unit and is not central, so no supergroup on the symmetric
group on three letters has it as `ε`. -/
theorem swap_not_mem_center :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 1 = 1 ∧
      Equiv.swap (0 : Fin 3) 1 ∉ Subgroup.center (Equiv.Perm (Fin 3)) := by
  refine ⟨Equiv.swap_mul_self _ _, fun h => ?_⟩
  have := Subgroup.mem_center_iff.1 h (Equiv.swap (1 : Fin 3) 2)
  exact absurd this (by decide)

/-- The `ε` of a supergroup commutes with every element. -/
theorem parity_comm (S : FiniteSupergroup.{0}) (g : S.carrier) : g * S.parity = S.parity * g :=
  Subgroup.mem_center_iff.1 S.parity_mem_center g

/-- Every element of a finite supergroup has finite order. -/
theorem isOfFinOrder (S : FiniteSupergroup.{0}) (g : S.carrier) : IsOfFinOrder g :=
  isOfFinOrder_of_finite g

/-- An isomorphism keeps the property of being fermionic. -/
theorem isFermionic_iff_of_iso {S T : FiniteSupergroup.{0}} (e : Iso S T) :
    S.IsFermionic ↔ T.IsFermionic := by
  constructor
  · intro h hT
    exact h (e.1.injective (e.2.trans (hT.trans (map_one e.1).symm)))
  · intro h hS
    exact h (e.2.symm.trans ((congrArg e.1 hS).trans (map_one e.1)))

/-- The group `ℤ/2` with `ε` trivial is not isomorphic to fermion parity alone: an isomorphism of
groups alone is not enough. -/
theorem isEmpty_iso_trivialParity :
    IsEmpty (Iso fermionParity
      { carrier := ℤˣ, parity := 1, parity_mem_center := Subgroup.one_mem _,
        parity_mul_self := one_mul 1 }) :=
  ⟨fun e => (isFermionic_iff_of_iso e).1 isFermionic_fermionParity rfl⟩

/-- An isomorphism as a homomorphism has the same values, and the inverse inverts it. -/
theorem iso_symm_apply {S T : FiniteSupergroup.{0}} (e : Iso S T) (g : S.carrier) :
    e.toHom.1 g = e.1 g ∧ (Iso.symm e).1 (e.1 g) = g :=
  ⟨rfl, e.1.symm_apply_apply g⟩

/-- Inversion is an isomorphism of `(ℤ/4, 2)` with itself that is not the identity, and every
supergroup has the identity. -/
theorem exists_iso_cyclicFour_ne_refl :
    (∃ (e : Iso cyclicFour cyclicFour) (g : cyclicFour.carrier), e.1 g ≠ g) ∧
      ∀ S : FiniteSupergroup.{0}, Nonempty (Iso S S) :=
  ⟨⟨⟨MulEquiv.inv (Multiplicative (ZMod 4)),
      (by decide : (Multiplicative.ofAdd (2 : ZMod 4))⁻¹ = Multiplicative.ofAdd (2 : ZMod 4))⟩, Multiplicative.ofAdd (1 : ZMod 4),
    (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 4))⟩,
    fun _ => ⟨⟨MulEquiv.refl _, rfl⟩⟩⟩

/-- The homomorphism from fermion parity alone sends `-1` to `ε`, and the one to the point
exists for every supergroup. -/
theorem ofFermionParity_neg_one (S : FiniteSupergroup.{0}) :
    S.parityHom (-1) = S.parity ∧ S.parityHom 1 = 1 ∧ Nonempty (Hom S point) :=
  ⟨S.ofFermionParity.2, map_one _, ⟨S.toPoint⟩⟩

/-- The supergroups of the superalgebra library are the same pairs. -/
def toFrobenius (S : FiniteSupergroup.{0}) : _root_.FiniteSupergroup.{0} where
  carrier := S.carrier
  parity := S.parity
  parity_mem_center := S.parity_mem_center
  parity_sq := (pow_two _).trans S.parity_mul_self

/-- A supergroup of the superalgebra library as one of ours. -/
def ofFrobenius (T : _root_.FiniteSupergroup.{0}) : FiniteSupergroup.{0} where
  carrier := T.carrier
  parity := T.parity
  parity_mem_center := T.parity_mem_center
  parity_mul_self := (pow_two _).symm.trans T.parity_sq

/-- Passing to the other form and back changes nothing. -/
theorem ofFrobenius_toFrobenius (S : FiniteSupergroup.{0}) (T : _root_.FiniteSupergroup.{0}) :
    ofFrobenius (toFrobenius S) = S ∧ toFrobenius (ofFrobenius T) = T :=
  ⟨rfl, rfl⟩

end HigherFusion.FiniteSupergroup
