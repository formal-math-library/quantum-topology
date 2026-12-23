import Canon.DrinfeldCategory.Associator
import Canon.Lemmas.DrinfeldCategory.AssociatorKZ
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.DrinfeldCategory.Standard

/-!
# The first coefficients of the constraint of a Drinfeld associator

For an invertible invariant series `Φ` the associativity constraint of topologically free
modules is the reassociation followed by the action of `Φ`.  When `Φ` is a Drinfeld associator of
`(g, t)` this action is `1 + ħ² [T₁₂, T₂₃] / 24` modulo `ħ³`, for the constant terms `T₁₂` and
`T₂₃` of the actions of `t₁₂` and `t₂₃`.  For the Casimir tensor of the trace form of `GL n ℂ` on
column vectors these are exchanges of factors, so that no series without a term in `ħ²`, in
particular not `1`, is a Drinfeld associator there.
-/

universe u

open scoped TensorProduct Matrix.Norms.L2Operator

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

section Coefficients

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
  (X Y Z : TopologicallyFreeLieModule k g)

/-- For an invertible invariant series the coefficient of `ħ ^ N` of the associativity constraint
is the reassociation followed by the coefficient of the action of the series. -/
theorem associator_hom_val_apply_of_isUnit (h₁ : IsUnit Φ)
    (h₂ : ∀ d, PowerSeries.coeff d Φ ∈ invariants k g 3) (N : ℕ)
    (z : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    (associator Φ X Y Z).hom.1 N z =
      PowerSeries.coeff N (actSeries₃ X Y Z Φ) (TensorProduct.assoc k X.V Y.V Z.V z) := by
  change assocSeries Φ X Y Z N z = _
  rw [assocSeries, assocUnit_of_isUnit h₁ h₂, FormalHom.comp_const]
  rfl

/-- A series with constant term `1` acts by a series with constant term `1`. -/
theorem coeff_zero_actSeries₃_of_coeff_zero (h₀ : PowerSeries.coeff 0 Φ = 1) :
    PowerSeries.coeff 0 (actSeries₃ X Y Z Φ) = 1 := by
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    h₀, map_one, PowerSeries.coeff_zero_one]

/-- A series that is `1` modulo `ħ²` acts by a series without a term in `ħ`. -/
theorem coeff_one_actSeries₃_of_coeff (h₀ : PowerSeries.coeff 0 Φ = 1)
    (h₁ : PowerSeries.coeff 1 Φ = 0) : PowerSeries.coeff 1 (actSeries₃ X Y Z Φ) = 0 := by
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁, map_one, map_zero]
  simp

/-- For a series that is `1` modulo `ħ²` the coefficient of `ħ²` of its action is the constant
term of the action of its coefficient of `ħ²`. -/
theorem coeff_two_actSeries₃_of_coeff (h₀ : PowerSeries.coeff 0 Φ = 1)
    (h₁ : PowerSeries.coeff 1 Φ = 0) : PowerSeries.coeff 2 (actSeries₃ X Y Z Φ) =
      PowerSeries.constantCoeff (act₃ X Y Z (PowerSeries.coeff 2 Φ)) := by
  rw [actSeries₃, PowerSeries.coeff_extend, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h₀, h₁, map_one, map_zero]
  simp

end Coefficients

section DrinfeldAssociator

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {t : g ⊗[k] g} {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
  (X Y Z : TopologicallyFreeLieModule k g)

/-- The coefficient of `ħ²` of the action of a Drinfeld associator of `(g, t)` is
`[T₁₂, T₂₃] / 24`. -/
theorem coeff_two_actSeries₃_of_isDrinfeldAssociator
    (h : LieAlgebra.IsDrinfeldAssociator k g t Φ) :
    PowerSeries.coeff 2 (actSeries₃ X Y Z Φ) = algebraMap ℚ k (1 / 24) •
      (PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 0 1 t)) *
          PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 1 2 t)) -
        PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 1 2 t)) *
          PowerSeries.constantCoeff (act₃ X Y Z (legPair k g 3 0 1 t))) := by
  rw [coeff_two_actSeries₃_of_coeff X Y Z h.coeff_zero h.coeff_one, h.coeff_two, map_smul,
    map_sub, map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul]

/-- The associativity constraint of a Drinfeld associator has the coefficient of `ħ ^ N` of the
action of the associator, after the reassociation. -/
theorem associator_hom_val_apply_of_isDrinfeldAssociator
    (h : LieAlgebra.IsDrinfeldAssociator k g t Φ) (N : ℕ) (z : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    (associator Φ X Y Z).hom.1 N z =
      PowerSeries.coeff N (actSeries₃ X Y Z Φ) (TensorProduct.assoc k X.V Y.V Z.V z) := by
  refine associator_hom_val_apply_of_isUnit X Y Z ?_ h.invariant N z
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h.coeff_zero]
  exact isUnit_one

end DrinfeldAssociator

end TopologicallyFreeLieModule

namespace LieAlgebra

/-- The series `1` is a Drinfeld associator of the tensor `0`. -/
theorem isDrinfeldAssociator_one_of_eq_zero {k : Type} [CommRing k] [Algebra ℚ k] {g : Type}
    [LieRing g] [LieAlgebra k g] :
    IsDrinfeldAssociator k g 0
      (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
  refine ⟨⟨map_zero _, fun x => lie_zero x⟩, fun n => ?_, by simp, by simp, by simp, by simp,
    let ⟨M, B, hM, hB⟩ := TopologicallyFreeLieModule.exists_braidedCategory_one_zero (k := k)
      (g := g)
    ⟨M, B, TopologicallyFreeLieModule.IsDrinfeldMonoidal.of_struct isUnit_one
      TopologicallyFreeLieModule.coeff_one_mem_invariants (by simp) (by simp) hM, hB⟩⟩
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

/-- The Knizhnik–Zamolodchikov series of a symmetric invariant tensor of a complex Lie algebra is
one of its Drinfeld associators. -/
theorem isDrinfeldAssociator_kzAssociator_of_isSymmInvariantTensor {g : Type} [LieRing g]
    [LieAlgebra ℂ g] {t : g ⊗[ℂ] g} (ht : IsSymmInvariantTensor ℂ t) :
    IsDrinfeldAssociator ℂ g t (kzAssociator g t) :=
  (isAlgAssociator_kzSeries ℂ g ht).isDrinfeldAssociator ht (coeff_one_kzSeries ℂ g t)
    (coeff_two_kzSeries ℂ g t)

end LieAlgebra

namespace LinearAlgebraicGroup

namespace IsFormalRep

open Matrix UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  (X : TopologicallyFreeLieModule ℂ (lieAlgebra G)) (e : X.V ≃ₗ[ℂ] (n → ℂ))

/-- For the tensor `c t`, `t` the Casimir tensor of the trace form of `GL n ℂ`, the commutator of
the two legs acts on the cube of the column vectors by `c²` times the difference of the two
cyclic permutations. -/
theorem constantCoeff_act₃_commutator_casimirTensor_apply (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (c : ℕ) (u v w : X.V) :
    (PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
          (legPair ℂ (lieAlgebra G) 3 0 1 (c • LieAlgebra.casimirTensor κ))) *
        PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
          (legPair ℂ (lieAlgebra G) 3 1 2 (c • LieAlgebra.casimirTensor κ))) -
      PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
          (legPair ℂ (lieAlgebra G) 3 1 2 (c • LieAlgebra.casimirTensor κ))) *
        PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
          (legPair ℂ (lieAlgebra G) 3 0 1 (c • LieAlgebra.casimirTensor κ))))
        (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      ((c : ℂ) ^ 2) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  have hP01 := constantCoeff_act₃_zero_one_casimirTensor_apply X e hG hκ hS
  have hP12 := constantCoeff_act₃_one_two_casimirTensor_apply X e hG hκ hS
  simp only [map_nsmul]
  generalize PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
    (legPair ℂ (lieAlgebra G) 3 0 1 (LieAlgebra.casimirTensor κ))) = P01 at hP01 ⊢
  generalize PowerSeries.constantCoeff (TopologicallyFreeLieModule.act₃ X X X
    (legPair ℂ (lieAlgebra G) 3 1 2 (LieAlgebra.casimirTensor κ))) = P12 at hP12 ⊢
  rw [← Nat.cast_smul_eq_nsmul ℂ c P01, ← Nat.cast_smul_eq_nsmul ℂ c P12, smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hP12, hP01, hP01, hP12, ← pow_two]

/-- The coefficient of `ħ²` of the constraint of any Drinfeld associator of `c t` on the cube of
the column vectors of `GL n ℂ` sends `(u ⊗ v) ⊗ w` to
`(c² / 24) (w ⊗ (u ⊗ v) - v ⊗ (w ⊗ u))`. -/
theorem associator_hom_val_two_apply_of_isDrinfeldAssociator (hG : G = ⊤)
    (hκ : ∀ x y : lieAlgebra G, κ x y = Matrix.trace ((x : Matrix n n ℂ) * (y : Matrix n n ℂ)))
    (hS : ∀ (A : lieAlgebra G) (v : X.V),
      e (PowerSeries.constantCoeff (X.ρ A) v) = (A : Matrix n n ℂ) *ᵥ e v)
    (c : ℕ) {Φ : PowerSeries (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ (lieAlgebra G))}
    (h : LieAlgebra.IsDrinfeldAssociator ℂ (lieAlgebra G) (c • LieAlgebra.casimirTensor κ) Φ)
    (u v w : X.V) :
    (TopologicallyFreeLieModule.associator Φ X X X).hom.1 2 ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w) =
      ((c : ℂ) ^ 2 / 24) • (w ⊗ₜ[ℂ] (u ⊗ₜ[ℂ] v) - v ⊗ₜ[ℂ] (w ⊗ₜ[ℂ] u)) := by
  refine (TopologicallyFreeLieModule.associator_hom_val_apply_of_isDrinfeldAssociator X X X h 2
    ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)).trans ?_
  rw [TensorProduct.assoc_tmul,
    TopologicallyFreeLieModule.coeff_two_actSeries₃_of_isDrinfeldAssociator X X X h,
    LinearMap.smul_apply,
    constantCoeff_act₃_commutator_casimirTensor_apply X e hG hκ hS c u v w, smul_smul]
  congr 1
  rw [map_div₀, map_one, map_ofNat]
  ring

end IsFormalRep

end LinearAlgebraicGroup
