import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Affine
import Canon.Lemmas.ComplementaryLemmas.HarishChandraPair.Laurent

/-!
# Modules over the pair of the Laurent series

A module `M` over `k⟦t⟧`, every vector of which is killed by a power of `t`, gives a module `M × M`
over the Harish-Chandra pair of the Laurent series and the invertible power series. A Laurent series
`x` with power series part `p` and residue `r` acts by `(v, w) ↦ (p v, p w + r v)`.

## Main definitions

* `ComplementaryLemmas.LoopModule M`, `ComplementaryLemmas.loopModule`: the module `M × M`.
* `ComplementaryLemmas.JetSum k`: the direct sum of the modules `k⟦t⟧ / tⁿ`.
-/

noncomputable section

open HopfAlgebra LieAlgebra PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable (k : Type*) [Field k]

/-- The terms of a Laurent series of degree at least `0`. -/
def LoopLie.powerPart : LoopLie k →ₗ[k] k⟦X⟧ where
  toFun x := .mk fun n ↦ coefficient k n x
  map_add' _ _ := PowerSeries.ext fun _ ↦ by simp only [coeff_mk, map_add]
  map_smul' _ _ := PowerSeries.ext fun _ ↦ by simp [coeff_mk]

variable {k} in
theorem LoopLie.powerPart_ofPowerSeries (p : k⟦X⟧) : powerPart k (ofPowerSeries k p) = p :=
  PowerSeries.ext fun n ↦ by
    change coeff n (PowerSeries.mk fun m : ℕ ↦ coefficient k m (ofPowerSeries k p)) = _
    rw [coeff_mk, coefficient_ofPowerSeries]

open LoopLie

/-- The space `M × M` over a module `M` over the power series. -/
def LoopModule (M : Type*) : Type _ := M × M

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

instance : AddCommGroup (LoopModule M) := inferInstanceAs (AddCommGroup (M × M))

instance : Module k (LoopModule M) := inferInstanceAs (Module k (M × M))

variable [Module k⟦X⟧ M] [IsScalarTower k k⟦X⟧ M]

/-- A Laurent series with power series part `p` and residue `r` acts by
`(v, w) ↦ (p v, p w + r v)`. -/
instance : LieRingModule (LoopLie k) (LoopModule M) where
  bracket x v := (powerPart k x • v.1, powerPart k x • v.2 + coefficient k (-1) x • v.1)
  add_lie x y v := by
    refine Prod.ext ?_ ?_
    · change powerPart k (x + y) • v.1 = powerPart k x • v.1 + powerPart k y • v.1
      rw [map_add, add_smul]
    · change powerPart k (x + y) • v.2 + coefficient k (-1) (x + y) • v.1 =
        powerPart k x • v.2 + coefficient k (-1) x • v.1 +
          (powerPart k y • v.2 + coefficient k (-1) y • v.1)
      rw [map_add, map_add, add_smul, add_smul]
      abel
  lie_add x v w := by
    refine Prod.ext (smul_add _ v.1 w.1) ?_
    change powerPart k x • (v.2 + w.2) + coefficient k (-1) x • (v.1 + w.1) =
      powerPart k x • v.2 + coefficient k (-1) x • v.1 +
        (powerPart k x • w.2 + coefficient k (-1) x • w.1)
    rw [smul_add, smul_add]
    abel
  leibniz_lie x y v := by
    rw [lie_eq_zero]
    refine Prod.ext ?_ ?_
    · change powerPart k x • powerPart k y • v.1 =
        powerPart k 0 • v.1 + powerPart k y • powerPart k x • v.1
      rw [map_zero, zero_smul, zero_add, smul_comm]
    · change powerPart k x • (powerPart k y • v.2 + coefficient k (-1) y • v.1) +
        coefficient k (-1) x • powerPart k y • v.1 =
          powerPart k 0 • v.2 + coefficient k (-1) 0 • v.1 +
            (powerPart k y • (powerPart k x • v.2 + coefficient k (-1) x • v.1) +
              coefficient k (-1) y • powerPart k x • v.1)
      rw [map_zero, map_zero, zero_smul, zero_smul, zero_add, zero_add, smul_add, smul_add,
        smul_comm (powerPart k x) (powerPart k y), smul_comm (powerPart k x) (coefficient k (-1) y),
        smul_comm (powerPart k y) (coefficient k (-1) x)]
      abel

/-- The value of the action. -/
theorem LoopModule.lie_eq (x : LoopLie k) (v : LoopModule M) :
    ⁅x, v⁆ = ((powerPart k x • v.1, powerPart k x • v.2 + coefficient k (-1) x • v.1) : M × M) :=
  rfl

instance : LieModule k (LoopLie k) (LoopModule M) where
  smul_lie c x v := by
    refine Prod.ext ?_ ?_
    · change powerPart k (c • x) • v.1 = c • powerPart k x • v.1
      rw [map_smul, smul_assoc]
    · change powerPart k (c • x) • v.2 + coefficient k (-1) (c • x) • v.1 =
        c • (powerPart k x • v.2 + coefficient k (-1) x • v.1)
      rw [map_smul, map_smul, smul_assoc, smul_assoc, smul_add]
  lie_smul c x v := by
    refine Prod.ext (smul_comm _ c _) ?_
    change powerPart k x • c • v.2 + coefficient k (-1) x • c • v.1 =
      c • (powerPart k x • v.2 + coefficient k (-1) x • v.1)
    rw [smul_add, smul_comm _ c, smul_comm _ c]

/-- The module `M × M` over the pair of the Laurent series, for a module `M` every vector of which
is killed by a power of `t`; the invertible power series act on both factors by multiplication. -/
def loopModule [Infinite k] (hM : ∀ v : M, ∃ n, (X ^ n : k⟦X⟧) • v = 0) :
    (loopPair k).GKModule (LoopModule M) :=
  let ρ : Representation k k⟦X⟧ˣ (LoopModule M) := (unitsSMul k k⟦X⟧ M).prod (unitsSMul k k⟦X⟧ M)
  have h₀ : (fun ξ ↦ LieModule.toEnd k (LoopLie k) (LoopModule M) ((loopPair k).lieEquiv ξ)) =
      fun ξ ↦ (Algebra.lsmul k k M (RegularFunctions.powerSeriesUnitsLieEquiv ξ)).prodMap
        (Algebra.lsmul k k M (RegularFunctions.powerSeriesUnitsLieEquiv ξ)) :=
    funext fun ξ ↦ LinearMap.ext fun v ↦ by
      have e : ((loopPair k).lieEquiv ξ : LoopLie k) =
        ofPowerSeries k (RegularFunctions.powerSeriesUnitsLieEquiv ξ) := rfl
      refine (LoopModule.lie_eq _ v).trans ?_
      rw [e, powerPart_ofPowerSeries, coefficient_ofPowerSeries_of_neg _ (by norm_num), zero_smul,
        add_zero]
      rfl
  have h := (congrArg ((loopPair k).regular.IsAlgebraic ρ) h₀).mpr
    ((isAlgebraic_powerSeriesUnits hM).prod (isAlgebraic_powerSeriesUnits hM))
  { rep := ρ
    locallyFinite := h.locallyFinite
    hasDerivative := h.hasDerivative
    rep_lie := fun u x v ↦ by
      refine Prod.ext (smul_comm (u : k⟦X⟧) (powerPart k x) v.1) ?_
      change (u : k⟦X⟧) • (powerPart k x • v.2 + coefficient k (-1) x • v.1) =
        powerPart k x • (u : k⟦X⟧) • v.2 + coefficient k (-1) x • (u : k⟦X⟧) • v.1
      rw [smul_add, smul_comm (u : k⟦X⟧), smul_comm (u : k⟦X⟧)] }

variable (k) in
/-- The direct sum of the modules `k⟦t⟧ / tⁿ`. -/
abbrev JetSum : Type _ := Π₀ n : ℕ, k⟦X⟧ ⧸ Ideal.span {(X ^ n : k⟦X⟧)}

/-- Every vector of the direct sum is killed by a power of `t`. -/
theorem JetSum.exists_pow_smul_eq_zero (v : JetSum k) : ∃ n, (X ^ n : k⟦X⟧) • v = 0 := by
  classical
  refine ⟨v.support.sup id, DFinsupp.ext fun m ↦ ?_⟩
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hm : m ∈ v.support
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (v m)
    rw [← hp]
    change Ideal.Quotient.mk _ (X ^ _ * p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Finset.le_sup (f := id) hm)) _
  · rw [DFinsupp.notMem_support_iff.1 hm, smul_zero]

/-- No power of `t` kills the whole direct sum. -/
theorem JetSum.exists_pow_smul_ne_zero (n : ℕ) : ∃ v : JetSum k, (X ^ n : k⟦X⟧) • v ≠ 0 := by
  classical
  refine ⟨DFinsupp.single (n + 1) 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (n + 1)
  rw [DFinsupp.smul_apply, DFinsupp.single_eq_same, DFinsupp.zero_apply] at h1
  change Ideal.Quotient.mk _ (X ^ n * 1) = 0 at h1
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  exact one_ne_zero ((coeff_X_pow_self n).symm.trans (h1 n n.lt_succ_self))

end ComplementaryLemmas
