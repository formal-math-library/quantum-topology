/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Cohomological
import Canon.Lemmas.HQFT.Cover.Doubling
import Canon.Lemmas.HQFT.Cover.Swap

/-!
# The double cover of the circle as the covering of a subgroup

The circle `ℝ/ℤ` is an Eilenberg–MacLane space of the integers.  Its double cover `θ ↦ 2 θ` is the
covering of a subgroup of the integers: the map `θ ↦ θ - ‖θ‖` is homotopic to the identity and sends
the fibre `{0, 1 / 2}` to `0`.

## Main definitions

* `ComplementaryLemmas.DoubleCover.covering`: the covering, with its subgroup
  `ComplementaryLemmas.DoubleCover.subgroup`.
-/

open HQFT HQFT.Model Canon.Models.Annulus

noncomputable section

namespace ComplementaryLemmas.DoubleCover

/-- The integral translations of the line form the group of integers. -/
def translationsEquiv : AddSubgroup.zmultiples (1 : ℝ) ≃+ ℤ :=
  ((AddMonoidHom.ofInjective (f := zmultiplesHom ℝ 1) fun m n h => by
    simpa [zmultiplesHom_apply] using h).trans
      (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom 1))).symm

/-- The fundamental group of the circle is the group of integers. -/
def fundamentalGroupEquiv (θ : Circ) : FundamentalGroup Circ θ ≃* Multiplicative ℤ :=
  ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
    ⟨_, (QuotientAddGroup.mk_surjective θ).choose_spec⟩).trans
      (MulOpposite.opMulEquiv.symm.trans (AddEquiv.toMultiplicative translationsEquiv))

/-- The circle is an Eilenberg–MacLane space of the integers. -/
theorem isEilenbergMacLaneOne : IsEilenbergMacLaneOne (Multiplicative ℤ) Circ where
  pathConnectedSpace := inferInstance
  nonempty_mulEquiv θ := ⟨fundamentalGroupEquiv θ⟩
  exists_contractible_cover := ⟨ℝ, inferInstance, _, AddCircle.isCoveringMap_coe 1, inferInstance⟩

/-- The map `θ ↦ θ - ‖θ‖` of the circle. -/
def fold : C(Circ, Circ) := ⟨fun θ => θ - ((‖θ‖ : ℝ) : Circ), by fun_prop⟩

/-- The subgroup of the integers that corresponds to the double cover. -/
def subgroup : Subgroup (Multiplicative ℤ) :=
  (FundamentalGroup.map (windCirc 2) 0).range.map (fundamentalGroupEquiv _).toMonoidHom

/-- The double cover of the circle, as the covering of its subgroup. -/
def covering : SubgroupCovering Circ 0 (Multiplicative ℤ) subgroup Circ where
  p := windCirc 2
  isCoveringMap := isCoveringMap_windCirc two_ne_zero
  finite_fiber y := have := finite_fiber_windCirc two_ne_zero y; Set.toFinite _
  connectedSpace := inferInstance
  e := 0
  p_e := windCirc_zero 2
  q := fold
  homotopic_q := ⟨{
    toFun := fun y => y.2 - (((1 - (y.1 : ℝ)) * ‖y.2‖ : ℝ) : Circ)
    continuous_toFun := by fun_prop
    map_zero_left := fun θ => by simp [fold]
    map_one_left := fun θ => by simp }⟩
  q_fiber y hy := by
    have half : ‖(((1 / 2 : ℝ) : ℝ) : Circ)‖ = 1 / 2 := normMap_half
    rcases two_zsmul_eq_zero_iff.1 hy with rfl | rfl
    · simp [fold]
    · simp only [fold, ContinuousMap.coe_mk, half, sub_self]
  isEilenbergMacLaneOne := isEilenbergMacLaneOne
  iso := fundamentalGroupEquiv _
  map_range := rfl

end ComplementaryLemmas.DoubleCover

end
