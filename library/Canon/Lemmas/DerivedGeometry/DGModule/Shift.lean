import Canon.Lemmas.DerivedGeometry.DGModule.Cells

/-!
# Shifts of semifree modules

The shift by `n` raises every degree by `n`.  Its differential is `(-1)ⁿ d`, with the scalars
acting through the `n`-th power of the involution `a ↦ (-1)^{|a|} a`.

## Main definitions

* `DerivedGeometry.SemifreeModule.shift M n`, with `suspend` identifying it with `M`.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

namespace Twist

variable {A : DGAlgCat.{u} k}

/-- Twice the same sign operator is the identity. -/
theorem twistPow_twistPow_self (n : ℤ) (a : A.carrier) :
    twistPow A n (twistPow A n a) = a := by
  rw [twistPow_twistPow, twistPow, if_pos ⟨n, rfl⟩, AddMonoidHom.id_apply]

theorem twist_twistPow (n : ℤ) (a : A.carrier) :
    twist A (twistPow A n a) = twistPow A n (twist A a) := by
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m a =>
    rw [twistPow_apply n a.2, map_zsmul, twist_apply a.2, map_zsmul, twistPow_apply n a.2,
      smul_comm]

end Twist

open Twist

namespace SemifreeModule

variable {A : DGAlgCat.{u} k} (M : SemifreeModule A) (n : ℤ)

/-- The additive bijection `x ↦ x[n]` on combinations of the generators. -/
noncomputable def suspend : (M.basis →₀ A.carrier) →+ (M.basis →₀ A.carrier) :=
  Finsupp.mapRange.addMonoidHom (twistPow A n)

theorem suspend_single (i : M.basis) (a : A.carrier) :
    M.suspend n (Finsupp.single i a) = Finsupp.single i (twistPow A n a) := by
  simp [suspend]

theorem suspend_smul (a : A.carrier) (x : M.basis →₀ A.carrier) :
    M.suspend n (a • x) = twistPow A n a • M.suspend n x := by
  ext i
  simp [suspend, twistPow_mul]

theorem suspend_suspend (x : M.basis →₀ A.carrier) : M.suspend n (M.suspend n x) = x := by
  ext i
  simp [suspend, twistPow_twistPow_self]

/-- The differential of a generator of the shift. -/
noncomputable def shiftDifferential (i : M.basis) : M.basis →₀ A.carrier :=
  (n.negOnePow : ℤ) • M.suspend n (M.differential i)

theorem extendD_suspend (x : M.basis →₀ A.carrier) :
    extendD A (M.shiftDifferential n) (M.suspend n x) =
      (n.negOnePow : ℤ) • M.suspend n (extendD A M.differential x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | single i a =>
    rw [suspend_single, extendD_single, extendD_single, map_add, suspend_single, suspend_smul,
      smul_add, twist_twistPow, d_twistPow, Finsupp.smul_single, shiftDifferential, smul_comm]

/-- The shift of a semifree module. -/
noncomputable def shift : SemifreeModule A where
  basis := M.basis
  degree i := M.degree i + n
  rank := M.rank
  differential := M.shiftDifferential n
  differential_mem i j := by
    rw [shiftDifferential, Finsupp.smul_apply, suspend, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_apply]
    convert zsmul_mem (twistPow_mem n (M.differential_mem i j)) (n.negOnePow : ℤ) using 2
    ring
  rank_lt i j h := M.rank_lt i j fun h' => h (by
    rw [shiftDifferential, Finsupp.smul_apply, suspend, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_apply, h', map_zero, smul_zero])
  differential_sq i := by
    rw [shiftDifferential, map_zsmul, extendD_suspend, M.differential_sq]
    simp

theorem suspend_mem {m : ℤ} {x : M.basis →₀ A.carrier} (hx : x ∈ M.degSubgroup m) :
    M.suspend n x ∈ (M.shift n).degSubgroup (m + n) := fun (i : M.basis) => by
  show (M.suspend n x) i ∈ A.deg (m + n - (M.degree i + n))
  rw [show m + n - (M.degree i + n) = m - M.degree i by ring]
  simpa [suspend] using twistPow_mem n (hx i)

end SemifreeModule

end DerivedGeometry
