/-
The rational plane on which a cyclic group of order four acts by quarter turns.
-/
import Canon.Lemmas.CategoryTheory.RepSeries.Plane

/-!
# The plane of quarter turns

The cyclic group `Multiplicative (ZMod 4)` of order four acts on the rational plane `ℚ²` by
letting its generator act by the quarter turn `(x, y) ↦ (-y, x)`.  This representation,
`quarterTurnRep`, is simple, because the quarter turn has no rational eigenvalue
(`simple_quarterTurnRep`).  The generator does not act on it by a scalar, so it does not act
as the identity on `quarterTurnRep ⊗ quarterTurnRepᘁ` (`quarterTurnRep_tensor_rightDual_ρ_ne_id`),
while its square acts there as the identity.

This file supplies a tensor category whose upper central
series has two proper steps, for the tests of that series.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.RepSeries

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

section QuarterTurn

/-- The quarter turn `(x, y) ↦ (-y, x)` of the rational plane. -/
def quarterTurn : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun v := ![-v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i
    · simp only [Fin.isValue, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp

/-- The value of the quarter turn at a vector. -/
theorem quarterTurn_apply (v : Fin 2 → ℚ) : quarterTurn v = ![-v 1, v 0] := rfl

/-- Two quarter turns make the half turn `v ↦ -v`. -/
theorem quarterTurn_mul_self : quarterTurn * quarterTurn = -1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [Module.End.mul_apply, quarterTurn_apply, quarterTurn_apply]
  fin_cases i <;> simp

/-- Four quarter turns make the identity. -/
theorem quarterTurn_pow_four : quarterTurn ^ 4 = 1 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, quarterTurn_mul_self]
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.neg_apply, Module.End.one_apply,
    neg_neg]

/-- The quarter turn has no rational eigenvector. -/
theorem eq_zero_of_quarterTurn_eq_smul {v : Fin 2 → ℚ} {s : ℚ} (h : quarterTurn v = s • v) :
    v = 0 := by
  rw [quarterTurn_apply] at h
  have h0 : -v 1 = s * v 0 := by simpa using congrFun h 0
  have h1 : v 0 = s * v 1 := by simpa using congrFun h 1
  have h2 : (s * s + 1) * v 1 = 0 := by linear_combination -h0 - s * h1
  have hs : s * s + 1 ≠ 0 := by nlinarith [mul_self_nonneg s]
  have hv1 : v 1 = 0 := (mul_eq_zero.1 h2).resolve_left hs
  have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
  funext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- The representation of the cyclic group of order four on the rational plane in which the
generator acts by the quarter turn. -/
def quarterTurnRho : Multiplicative (ZMod 4) →* ((Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) where
  toFun g := quarterTurn ^ (Multiplicative.toAdd g).val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ quarterTurn_pow_four).symm

/-- In the representation by quarter turns the generator acts by the quarter turn. -/
theorem quarterTurnRho_gen : quarterTurnRho (Multiplicative.ofAdd 1) = quarterTurn := by
  change quarterTurn ^ (1 : ZMod 4).val = quarterTurn
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- The plane of quarter turns as a finite-dimensional representation of the cyclic group of
order four. -/
noncomputable def quarterTurnRep : FDRep ℚ (Multiplicative (ZMod 4)) := FDRep.of quarterTurnRho

/-- The plane of quarter turns has dimension two. -/
theorem finrank_quarterTurnRep : Module.finrank ℚ quarterTurnRep.V = 2 := by
  change Module.finrank ℚ (Fin 2 → ℚ) = 2
  simp

/-- In the plane of quarter turns the generator acts by the quarter turn. -/
theorem quarterTurnRep_ρ_gen (v : Fin 2 → ℚ) :
    (Action.ρ quarterTurnRep (Multiplicative.ofAdd 1)).hom.hom v = quarterTurn v :=
  LinearMap.congr_fun quarterTurnRho_gen v

/-- The plane of quarter turns is a simple representation: a subrepresentation of dimension
one would be spanned by a rational eigenvector of the quarter turn. -/
theorem simple_quarterTurnRep : Simple quarterTurnRep :=
  simple_of_finrank_eq_two quarterTurnRep finrank_quarterTurnRep fun v hv => by
    obtain ⟨s, hs⟩ := hv (Multiplicative.ofAdd 1)
    exact eq_zero_of_quarterTurn_eq_smul ((quarterTurnRep_ρ_gen v).symm.trans hs)

/-- The generator of the cyclic group of order four does not act as the identity on
`X ⊗ Xᘁ` for the plane of quarter turns `X`: the quarter turn is not a scalar. -/
theorem quarterTurnRep_tensor_rightDual_ρ_ne_id :
    Action.ρ (quarterTurnRep ⊗ quarterTurnRepᘁ) (Multiplicative.ofAdd 1) ≠
      𝟙 (quarterTurnRep ⊗ quarterTurnRepᘁ).V := fun h => by
  obtain ⟨c, hc⟩ := exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id quarterTurnRep _ h
  have h1 := hc ![1, 0]
  rw [quarterTurnRep_ρ_gen, quarterTurn_apply] at h1
  have h0 : c * -(![(1 : ℚ), 0] 1) = 1 := congrFun h1 0
  norm_num at h0

/-- The square of the generator acts on the plane of quarter turns by the half turn, not as
the identity. -/
theorem not_trivialOn_zpowers_quarterTurnRep :
    ¬ trivialOn (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) quarterTurnRep :=
  fun h => by
    have h1 : quarterTurnRho (Multiplicative.ofAdd 2) ![1, 0] = ![1, 0] :=
      congrArg (fun t : quarterTurnRep.V ⟶ quarterTurnRep.V => t.hom.hom ![(1 : ℚ), 0])
        (h _ (Subgroup.mem_zpowers _))
    have h2 : quarterTurnRho (Multiplicative.ofAdd 2) = quarterTurn * quarterTurn := by
      change quarterTurn ^ (2 : ZMod 4).val = quarterTurn * quarterTurn
      rw [show (2 : ZMod 4).val = 2 from rfl, pow_two]
    rw [h2, Module.End.mul_apply, quarterTurn_apply, quarterTurn_apply] at h1
    have h0 := congrFun h1 0
    simp at h0
    norm_num at h0

/-- In the cyclic group of order four every square is the identity or the square of the
generator. -/
theorem mul_self_mem_zpowers_ofAdd_two (g : Multiplicative (ZMod 4)) :
    g * g ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
  have h : ∀ g : Multiplicative (ZMod 4), g * g = 1 ∨ g * g = Multiplicative.ofAdd (2 : ZMod 4) :=
    by decide
  rcases h g with h | h
  · rw [h]
    exact one_mem _
  · rw [h]
    exact Subgroup.mem_zpowers _

/-- In the cyclic group of order four the powers of the square of the generator are
involutions. -/
theorem mul_self_eq_one_of_mem_zpowers_ofAdd_two {n : Multiplicative (ZMod 4)}
    (hn : n ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) : n * n = 1 := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
  rw [← mul_zpow, show Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (2 : ZMod 4) = 1
    from rfl, one_zpow]

end QuarterTurn

end CategoryTheory.RepSeries
