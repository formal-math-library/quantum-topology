/-
The plane with two weights over the quantum group of the weight lattice of rank zero.
-/
import Canon.Lemmas.Crystal.TorusPlane
import Canon.Lemmas.Crystal.WeightLatticeExamples
import Canon.QuantumGroup.IntegrableModule

/-!
# The plane with two weights, for a weight lattice

For the Cartan datum without indices the group `ℤ` is a weight lattice, and the torus of its
quantum group consists of the `q ^ h`, `h` in `Hom (ℤ, ℤ)`.  On the plane `ℚ(q)²` let `q ^ h`
multiply the two coordinates by `1` and `q ^ (h 1)`: the two coordinate lines are the weight
spaces of the weights `0` and `1`.

## Main definitions and results

* `QuantumGroup.TorusPlane.weightLattice`: the weight lattice `ℤ` of rank zero.
* `QuantumGroup.TorusPlane.eq_zero_or_eq_zero_of_mem_torusWeightSpace`: a weight vector of the
  plane for this torus lies on a coordinate line.
-/

namespace QuantumGroup

namespace TorusPlane

/-- The weight lattice `ℤ` of the Cartan datum without indices. -/
noncomputable abbrev weightLattice : WeightLattice (CartanDatum.typeA 0) ℤ :=
  WeightLattice.ofIsEmpty (CartanDatum.typeA 0) ℤ

/-- The character `q ^ h ↦ q ^ (j * h 1)` of the torus on the `j`-th coordinate line. -/
noncomputable def torusCharacter (j : Fin 2) :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum →ₐ[RatFunc ℚ] RatFunc ℚ :=
  Uq.ofCharacter (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) weightLattice.torusDatum
    (fun μ => ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (((j : ℕ) : ℤ) * μ 1) :
      (RatFunc ℚ)ˣ) : RatFunc ℚ))
    (by rw [AddMonoidHom.zero_apply, mul_zero, zpow_zero, Units.val_one])
    (fun μ ν => by rw [← Units.val_mul, ← zpow_add, AddMonoidHom.add_apply, mul_add])
    (fun i => i.elim0)

/-- The representation on the plane of the quantum group of the weight lattice of rank zero. -/
noncomputable def torusRep :
    Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin 2 → RatFunc ℚ) :=
  (Algebra.lmul (RatFunc ℚ) (Fin 2 → RatFunc ℚ)).comp (AlgHom.pi torusCharacter)

/-- The action on the plane of the quantum group of the weight lattice of rank zero. -/
noncomputable instance :
    Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum) TorusPlane :=
  Module.compHom (Fin 2 → RatFunc ℚ) torusRep.toRingHom

/-- This action is compatible with the scalars. -/
instance :
    IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        weightLattice.torusDatum) TorusPlane :=
  ⟨fun a u (x : Fin 2 → RatFunc ℚ) => by
    change torusRep (a • u) x = a • torusRep u x
    rw [map_smul]
    rfl⟩

/-- `q ^ h` multiplies the `j`-th coordinate by `q ^ (j * h 1)`. -/
theorem torusK_smul_apply (μ : ℤ →+ ℤ) (x : TorusPlane) (j : Fin 2) :
    (Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        weightLattice.torusDatum μ • x) j =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (((j : ℕ) : ℤ) * μ 1) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) * x j := by
  change torusCharacter j _ * x j = _
  rw [torusCharacter, Uq.ofCharacter_K]

/-- The vectors on the first coordinate line have weight `0`. -/
theorem vec_mem_torusWeightSpace_zero (a : RatFunc ℚ) :
    vec a 0 ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum TorusPlane 0 := by
  intro μ
  refine ext ?_ ?_
  · rw [torusK_smul_apply, smul_apply', vec_apply_zero, AddMonoidHom.zero_apply, Fin.val_zero,
      Nat.cast_zero, zero_mul]
  · rw [torusK_smul_apply, smul_apply', vec_apply_one, mul_zero, mul_zero]

/-- The vectors on the second coordinate line have the weight `h ↦ h 1`. -/
theorem vec_mem_torusWeightSpace_one (b : RatFunc ℚ) :
    vec 0 b ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum TorusPlane (AddMonoidHom.eval 1) := by
  intro μ
  refine ext ?_ ?_
  · rw [torusK_smul_apply, smul_apply', vec_apply_zero, mul_zero, mul_zero]
  · rw [torusK_smul_apply, smul_apply', vec_apply_one, AddMonoidHom.eval_apply_apply,
      Fin.val_one, Nat.cast_one, one_mul]

/-- A weight vector of the plane for this torus lies on a coordinate line. -/
theorem eq_zero_or_eq_zero_of_mem_torusWeightSpace {wt : (ℤ →+ ℤ) →+ ℤ} {x : TorusPlane}
    (hx : x ∈ weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      weightLattice.torusDatum TorusPlane wt) : x 0 = 0 ∨ x 1 = 0 := by
  by_contra hne
  rw [not_or] at hne
  have h0 := congrFun (hx (AddMonoidHom.id ℤ)) 0
  have h1 := congrFun (hx (AddMonoidHom.id ℤ)) 1
  rw [torusK_smul_apply, smul_apply', Fin.val_zero, Nat.cast_zero, zero_mul, zpow_zero,
    Units.val_one] at h0
  rw [torusK_smul_apply, smul_apply', Fin.val_one, Nat.cast_one, one_mul, AddMonoidHom.id_apply,
    zpow_one, Units.val_mk0] at h1
  have e0 := mul_right_cancel₀ hne.1 h0
  have e1 := mul_right_cancel₀ hne.2 h1
  have e3 := congrArg RatFunc.intDegree (e1.trans e0.symm)
  rw [RatFunc.intDegree_X, RatFunc.intDegree_one] at e3
  exact one_ne_zero e3

end TorusPlane

end QuantumGroup
