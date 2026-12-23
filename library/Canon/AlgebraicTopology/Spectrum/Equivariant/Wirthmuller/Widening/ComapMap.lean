import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.ComapMap

/-- The unit `2 ∈ ℝˣ`. -/
def two : ℝˣ := Units.mk0 2 two_ne_zero

/-- The value: `[2, 1] ↦ [4, 1]` for the squaring map `α` of `ℝˣ`, `H = 1`, `A = ℝ`. -/
theorem comapMap_sq_two :
    Subgroup.BalancedProduct.comapMap (⊥ : Subgroup ℝˣ) (0 : ℝ) (powMonoidHom 2)
      (Quot.mk _ (two, (1 : ℝ))) = Quot.mk _ (two ^ 2, (1 : ℝ)) := rfl

/-- The source's assumption fails at this `α`: the squaring map of `ℝˣ` is not onto. -/
theorem sq_not_surjective : ¬ Function.Surjective (powMonoidHom 2 : ℝˣ →* ℝˣ) := by
  intro hs
  obtain ⟨k, hk⟩ := hs (-1)
  have h := congrArg Units.val hk
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
  nlinarith [sq_nonneg (k : ℝ)]

/-- The printed case back: for an onto `α` the map `[k, a] ↦ [α k, a]` is onto. -/
theorem comapMap_surjective {G K A : Type} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace A] (H : Subgroup G) [MulAction H A] (a₀ : A) (α : K →* G)
    (hα : Function.Surjective α) :
    Function.Surjective (Subgroup.BalancedProduct.comapMap H a₀ α) := by
  rintro ⟨g, a⟩
  obtain ⟨k, rfl⟩ := hα g
  exact ⟨Quot.mk _ (k, a), rfl⟩

end WirthmullerWidening.ComapMap
