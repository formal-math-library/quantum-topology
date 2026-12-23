/-
The currents of a smooth module of a multiple of a given level.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Critical

/-!
# Smooth modules of a multiple of the critical level

A smooth module of level `c Φ` carries currents of level `c` for the form `Φ`.  For the critical
form this gives the Segal–Sugawara operators of all multiples of the critical level, with one
Casimir element.

## Main definitions

* `ComplementaryLemmas.Sugawara.levelCurrents`: these currents.

## Main results

* `ComplementaryLemmas.Sugawara.orderedPair_eq_ite`: in normal order the larger index is to the right.
* `ComplementaryLemmas.Sugawara.sum_lie_lie_kacMoodyForm`: the Casimir element of the critical form.
-/

universe u v w

open LieAlgebra FormalAffineKacMoody Module

noncomputable section

namespace ComplementaryLemmas.Sugawara

section Form

variable (k : Type u) [Field k] [CharZero k] (g : Type v) [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g]

/-- The critical form is invariant. -/
theorem kacMoodyForm_lieInvariant : (kacMoodyForm k g).lieInvariant g := fun x y z ↦ by
  simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
    LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg]

/-- The critical form is symmetric. -/
theorem kacMoodyForm_isSymm : (kacMoodyForm k g).IsSymm :=
  ⟨fun x y ↦ by
    simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
      LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

variable {k g} in
/-- The Casimir element of the critical form acts on the Lie algebra by `-2`. -/
theorem sum_lie_lie_kacMoodyForm [IsKilling k g] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k g) (y : g) :
    ∑ i, ⁅b i, ⁅(kacMoodyForm k g).dualBasis kacMoodyForm_nondegenerate b i, y⁆⁆ =
      (2 * (-1 : k)) • y :=
  LinearMap.BilinForm.sum_lie_lie_dualBasis_eq _ (kacMoodyForm_lieInvariant k g) b killingForm_eq y

end Form

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- In normal order the mode of larger index stands to the right. -/
theorem orderedPair_eq_ite {M : Type*} [AddCommGroup M] [Module k M] {κ : LinearMap.BilinForm k g}
    {ℓ : k} (J : Currents κ ℓ M) {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate)
    (hs : κ.IsSymm) (b : Basis ι k g) (n r : ℤ) : J.orderedPair hκ b n r =
      if r ≤ n - r then ∑ i, J.mode r (b i) * J.mode (n - r) (κ.dualBasis hκ b i)
      else ∑ i, J.mode (n - r) (κ.dualBasis hκ b i) * J.mode r (b i) := by
  rw [Currents.orderedPair]
  split_ifs with h
  · rw [Currents.orderConstant, if_neg (by omega), zero_smul, sub_zero, Currents.pairMode]
  · have hB := LinearMap.BilinForm.sum_apply_dualBasis_comm hκ hs b (J.mulModes (n - r) r)
    simp only [Currents.mulModes, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at hB
    rw [J.pairMode_comm hκ b hs, ← hB, Currents.pairMode, Currents.orderConstant]
    have hif : (if n = 0 ∧ 0 < r then (r : k) * (ℓ * Fintype.card ι) else 0) =
        if r + (n - r) = 0 then (r : k) * (ℓ * Fintype.card ι) else 0 :=
      if_congr (by omega) rfl rfl
    rw [hif, add_sub_cancel_right]

variable {κ Φ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {c : k}
  {M : Type w} [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- The currents of a smooth module of level `κ = c Φ`, as currents of level `c` for `Φ`. -/
def levelCurrents (hc : κ = c • Φ) (hM : IsSmooth k g κ hκ hκs M) : Currents Φ c M where
  mode := (currents hM).mode
  commutator m n x y := by
    have h : κ x y = c * Φ x y := by
      rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [(currents hM).commutator, h, one_mul]
  smooth := (currents hM).smooth

end ComplementaryLemmas.Sugawara
