/-
The central extension of an abelian group by a bilinear cocycle, and functions on free groups.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

/-!
# Functions on a free group with a bilinear coboundary

A bilinear map `B : M →ₗ M →ₗ N` gives a central extension of `M` by `N`.  So a free group carries
a unique function `f` to `N` with `f (x y) = f x + f y + B [x] [y]` that vanishes on the
generators, `[x] ∈ M` being the class of `x` under given values at the generators.

## Main results

* `FiniteTypeFoundations.MoritaCore.quadraticLift`: the function.
* `FiniteTypeFoundations.MoritaCore.quadraticLift_mul`: its coboundary is `B`.
-/

open scoped commutatorElement

namespace FiniteTypeFoundations.MoritaCore

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The central extension of `M` by `N` with the bilinear cocycle `B`. -/
@[ext]
structure BilinearExtension (B : M →ₗ[ℤ] M →ₗ[ℤ] N) where
  /-- The class. -/
  base : M
  /-- The central coordinate. -/
  centre : N

namespace BilinearExtension

variable {B : M →ₗ[ℤ] M →ₗ[ℤ] N}

instance : Mul (BilinearExtension B) :=
  ⟨fun p q => ⟨p.base + q.base, p.centre + q.centre + B p.base q.base⟩⟩

instance : One (BilinearExtension B) := ⟨⟨0, 0⟩⟩

instance : Inv (BilinearExtension B) :=
  ⟨fun p => ⟨-p.base, -p.centre + B p.base p.base⟩⟩

/-- The class of a product. -/
@[simp] theorem mul_base (p q : BilinearExtension B) : (p * q).base = p.base + q.base := rfl

/-- The central coordinate of a product. -/
@[simp] theorem mul_centre (p q : BilinearExtension B) :
    (p * q).centre = p.centre + q.centre + B p.base q.base := rfl

/-- The class of the unit. -/
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl

/-- The central coordinate of the unit. -/
@[simp] theorem one_centre : (1 : BilinearExtension B).centre = 0 := rfl

/-- The class of an inverse. -/
@[simp] theorem inv_base (p : BilinearExtension B) : p⁻¹.base = -p.base := rfl

/-- The central coordinate of an inverse. -/
@[simp] theorem inv_centre (p : BilinearExtension B) :
    p⁻¹.centre = -p.centre + B p.base p.base := rfl

instance : Group (BilinearExtension B) where
  mul_assoc p q r := by
    ext <;> simp only [mul_base, mul_centre, map_add, LinearMap.add_apply] <;> abel
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext <;> simp only [mul_base, mul_centre, inv_base, inv_centre, one_base, one_centre, map_neg,
      LinearMap.neg_apply] <;> abel

/-- The central coordinate of a commutator. -/
theorem commutator_centre (p q : BilinearExtension B) :
    (⁅p, q⁆ : BilinearExtension B).centre = B p.base q.base - B q.base p.base := by
  simp only [commutatorElement_def, mul_base, mul_centre, inv_base, inv_centre, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply]
  abel

end BilinearExtension

open BilinearExtension

variable {α : Type*} (v : α → M) (B : M →ₗ[ℤ] M →ₗ[ℤ] N)

/-- The class of a word under the values `v` at the generators. -/
def freeClass (x : FreeGroup α) : M :=
  Multiplicative.toAdd (FreeGroup.lift (fun a => Multiplicative.ofAdd (v a)) x)

/-- The class of a generator. -/
@[simp] theorem freeClass_of (a : α) : freeClass v (FreeGroup.of a) = v a := by simp [freeClass]

/-- The class is additive. -/
@[simp] theorem freeClass_mul (x y : FreeGroup α) :
    freeClass v (x * y) = freeClass v x + freeClass v y := by simp [freeClass]

/-- The class of an inverse. -/
@[simp] theorem freeClass_inv (x : FreeGroup α) : freeClass v x⁻¹ = -freeClass v x := by
  simp [freeClass]

/-- The class of the unit. -/
@[simp] theorem freeClass_one : freeClass v (1 : FreeGroup α) = 0 := by simp [freeClass]

/-- The class of a commutator. -/
@[simp] theorem freeClass_commutator (x y : FreeGroup α) : freeClass v ⁅x, y⁆ = 0 := by
  simp [commutatorElement_def]

/-- The lift of a word to the extension with central coordinate zero at the generators. -/
def extensionLift : FreeGroup α →* BilinearExtension B :=
  FreeGroup.lift fun a => ⟨v a, 0⟩

/-- The lift lies over the class. -/
theorem extensionLift_base (x : FreeGroup α) : (extensionLift v B x).base = freeClass v x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | of a => simp [extensionLift]
  | inv_of a h => rw [map_inv, inv_base, h, freeClass_inv]
  | mul x y hx hy => rw [map_mul, mul_base, hx, hy, freeClass_mul]

/-- The function on the free group whose coboundary is `B` and that vanishes on the generators. -/
def quadraticLift (x : FreeGroup α) : N := (extensionLift v B x).centre

/-- It vanishes on the generators. -/
@[simp] theorem quadraticLift_of (a : α) : quadraticLift v B (FreeGroup.of a) = 0 := by
  simp [quadraticLift, extensionLift]

/-- It vanishes at the unit. -/
@[simp] theorem quadraticLift_one : quadraticLift v B (1 : FreeGroup α) = 0 := by
  simp [quadraticLift]

/-- **The coboundary.** -/
theorem quadraticLift_mul (x y : FreeGroup α) : quadraticLift v B (x * y) =
    quadraticLift v B x + quadraticLift v B y + B (freeClass v x) (freeClass v y) := by
  simp [quadraticLift, extensionLift_base]

/-- The value at an inverse. -/
theorem quadraticLift_inv (x : FreeGroup α) :
    quadraticLift v B x⁻¹ = -quadraticLift v B x + B (freeClass v x) (freeClass v x) := by
  simp [quadraticLift, extensionLift_base]

/-- The value at a commutator. -/
theorem quadraticLift_commutator (x y : FreeGroup α) : quadraticLift v B ⁅x, y⁆ =
    B (freeClass v x) (freeClass v y) - B (freeClass v y) (freeClass v x) := by
  simp [quadraticLift, map_commutatorElement, commutator_centre, extensionLift_base]

/-- The value at a product of commutators. -/
theorem quadraticLift_prod_commutator {n : ℕ} (y z : Fin n → FreeGroup α) :
    quadraticLift v B (List.ofFn fun i => ⁅y i, z i⁆).prod =
      ∑ i, (B (freeClass v (y i)) (freeClass v (z i)) -
        B (freeClass v (z i)) (freeClass v (y i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, quadraticLift_mul, quadraticLift_commutator, ih,
      Fin.sum_univ_succ, freeClass_commutator]
    simp

end FiniteTypeFoundations.MoritaCore
