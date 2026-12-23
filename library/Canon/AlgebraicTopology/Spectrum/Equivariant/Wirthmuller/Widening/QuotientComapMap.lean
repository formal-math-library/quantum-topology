import Canon.AlgebraicTopology.Spectrum.Equivariant.Wirthmuller

noncomputable section

namespace WirthmullerWidening.QuotientComapMap

/-- The unit `2 ∈ ℝˣ`. -/
def two : ℝˣ := Units.mk0 2 two_ne_zero

/-- The value: `ᾱ(2 J) = 4 H` for the squaring map `α` of `ℝˣ` and `H = 1`. -/
theorem quotientComapMap_sq_two :
    (powMonoidHom 2 : ℝˣ →* ℝˣ).quotientComapMap ⊥
      (two : ℝˣ ⧸ (⊥ : Subgroup ℝˣ).comap (powMonoidHom 2)) =
      ((two ^ 2 : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ)) := rfl

/-- The source's assumption fails at this `α`: the squaring map of `ℝˣ` is not onto. -/
theorem sq_not_surjective : ¬ Function.Surjective (powMonoidHom 2 : ℝˣ →* ℝˣ) := by
  intro hs
  obtain ⟨k, hk⟩ := hs (-1)
  have h := congrArg Units.val hk
  simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
  nlinarith [sq_nonneg (k : ℝ)]

/-- At this `α` the map `ᾱ` is not onto: the class of `-1` is not hit. -/
theorem quotientComapMap_sq_not_surjective :
    ¬ Function.Surjective ((powMonoidHom 2 : ℝˣ →* ℝˣ).quotientComapMap ⊥) := by
  intro hs
  obtain ⟨x, hx⟩ := hs ((-1 : ℝˣ) : ℝˣ ⧸ (⊥ : Subgroup ℝˣ))
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  have h : (k ^ 2)⁻¹ * (-1) ∈ (⊥ : Subgroup ℝˣ) := QuotientGroup.eq.1 hx
  rw [Subgroup.mem_bot, inv_mul_eq_one] at h
  have h' := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h'
  nlinarith [sq_nonneg (k : ℝ)]

/-- The printed case back: for an onto `α` the map `ᾱ : K/J → G/H` is a bijection. -/
theorem quotientComapMap_bijective {K G : Type*} [Group K] [Group G] (α : K →* G)
    (H : Subgroup G) (hα : Function.Surjective α) : Function.Bijective (α.quotientComapMap H) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have : (α a)⁻¹ * α b ∈ H := QuotientGroup.eq.1 hxy
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_comap] using this)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨k, rfl⟩ := hα g
    exact ⟨k, rfl⟩

end WirthmullerWidening.QuotientComapMap
