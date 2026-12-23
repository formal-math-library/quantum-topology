/-
The existence of the pants for all exponents.
-/
import Canon.Lemmas.CGP.Pants.SigmaFigure

/-!
# There is a pants for all exponents

For every pattern of vanishing exponents the ribbons of non-zero exponent and the coupon give,
over a model of the pants, a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`.

## Main results

* `CGP.Pants.exists_isPants`: there is a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j` for `j = k + l`.
-/

open CategoryTheory MonoidalCategory RibbonGraphB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Pants

/-- There is a choice of ribbons for all exponents, with the coupon of the pants. -/
theorem exists_keeping (r : ℕ) [NeZero r] (k l j : ℤ) (h : j = k + l) :
    ∃ K : Keeping r k l j h, ∀ c, Arrow.mk (K.coupon c) = pantsCoupon k l j h := by
  by_cases hk : k = 0
  · subst hk
    obtain rfl : j = l := h.trans (zero_add l)
    by_cases hl : j = 0
    · subst hl
      refine ⟨Keeping.noLegs r, fun _ => ?_⟩
      show Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))) = _
      simp [pantsCoupon]
    · refine ⟨Keeping.rightLeg r j hl, fun _ => ?_⟩
      show Arrow.mk (𝟙 (sigmaModule r j)) = _
      simp [pantsCoupon, hl]
  by_cases hl : l = 0
  · subst hl
    obtain rfl : j = k := h.trans (add_zero k)
    refine ⟨Keeping.leftLeg r j hk, fun _ => ?_⟩
    show Arrow.mk (𝟙 (sigmaModule r j)) = _
    simp [pantsCoupon, hk]
  by_cases hj : j = 0
  · subst hj
    refine ⟨Keeping.lowerLegs r k l h hk hl, fun _ => ?_⟩
    show Arrow.mk ((WeightModuleB.sigmaTensorIso k l 0 h).hom ≫
      (WeightModuleB.sigmaUnitIso 0 rfl).inv) = _
    simp [pantsCoupon, hk, hl]
  refine ⟨Keeping.full r k l j h hk hl hj, fun _ => ?_⟩
  show Arrow.mk (WeightModuleB.sigmaTensorIso k l j h).hom = _
  simp [pantsCoupon, hk, hl, hj]

/-- **There is a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`** for all integers `k`, `l` and `j = k + l`. -/
theorem exists_isPants (r : ℕ) [NeZero r] (k l j : ℤ) (h : j = k + l) :
    ∃ M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j), M.IsPants k l j h := by
  obtain ⟨B⟩ := nonempty_model
  obtain ⟨K, hK⟩ := exists_keeping r k l j h
  exact ⟨_, B.isPants_keptCobordism K hK⟩

end CGP.Pants
