/-
Tests for the Kirby colours of a given degree.
-/
import Canon.CGP.KirbyDegree
import Canon.CGP.KirbyColor.Sanity

/-!
# Tests for `CGP.IsKirbyColor`

* The link with `CGP.kirbyColor`: `Ω_γ` is a Kirby colour of the degree of `γ` when every
  `γ + k` lies in `(ℂ ∖ ℤ) ∪ rℤ`, in particular when `γ` is not an integer; the Kirby colours of
  the degree of `γ` are the `Ω_{γ + 2m}`.
* Examples: every degree outside `ℤ/2ℤ` has a Kirby colour; for `r = 2` the colour
  `(V_{γ + 1} - V_{γ - 1}) / sin (π γ / 2)`, and the colour `V_2 - V_0` of the degree of `1`.
* Non-examples: for `r = 2` the degree `0` has no Kirby colour; for `r ≥ 3` no degree of
  `ℤ/2ℤ` has one; for `r = 1` nothing is a Kirby colour; the zero combination is not a Kirby
  colour.
* Properties: exactly `r` modules occur in a Kirby colour, each of its degree; a Kirby colour
  has one degree only; a degree has several Kirby colours; a circle with framing `-1` coloured by
  any Kirby colour of a degree outside `ℤ/2ℤ`, around a strand coloured by a module `V_β` of this
  degree, is `Δ₋` times the twist of `V_β`, whichever Kirby colour of the degree is taken.
-/

namespace CGP

open Complex Finset QuantumGroup UnrolledSl2 CategoryTheory MonoidalCategory

/-! ### The link with `kirbyColor` -/

/-- The combination `Ω_γ` is a Kirby colour of the degree of `γ` when every `γ + k`, `k` in
`H_r`, lies in `(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isKirbyColor_kirbyColor {r : ℕ} [NeZero r] (hr : 2 ≤ r) {γ : ℂ}
    (hγ : ∀ k ∈ weightSet r, (∀ n : ℤ, γ + k ≠ n) ∨ ∃ m : ℤ, γ + k = m * r) :
    IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (kirbyColor r γ) :=
  ⟨hr, γ, rfl, hγ, rfl⟩

/-- For `γ` not an integer, the case of the surgery formula, `Ω_γ` is a Kirby colour of the
degree of `γ`. -/
theorem isKirbyColor_kirbyColor_of_not_int {r : ℕ} [NeZero r] (hr : 2 ≤ r) {γ : ℂ}
    (hγ : ∀ n : ℤ, γ ≠ n) :
    IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (kirbyColor r γ) :=
  isKirbyColor_kirbyColor hr fun k _ => Or.inl fun n hn => hγ (n - k) (by
    push_cast
    linear_combination hn)

/-- The Kirby colours of the degree of `γ` are the combinations `Ω_{γ + 2m}`, for the integers
`m` such that every `γ + 2m + k`, `k` in `H_r`, lies in `(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isKirbyColor_mk_iff {r : ℕ} [NeZero r] (γ : ℂ) (Ω : WeightModuleB r →₀ ℂ) :
    IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω ↔
      2 ≤ r ∧ ∃ m : ℤ,
        (∀ k ∈ weightSet r, (∀ n : ℤ, γ + 2 * m + k ≠ n) ∨ ∃ l : ℤ, γ + 2 * m + k = l * r) ∧
          Ω = kirbyColor r (γ + 2 * m) := by
  constructor
  · rintro ⟨hr, γ', hγ', hadm, rfl⟩
    rw [QuotientAddGroup.eq] at hγ'
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ'
    rw [zsmul_eq_mul] at hm
    have e : γ' = γ + 2 * (-m : ℤ) := by
      push_cast
      linear_combination hm
    exact ⟨hr, -m, by rw [← e]; exact hadm, by rw [← e]⟩
  · rintro ⟨hr, m, hadm, rfl⟩
    refine ⟨hr, γ + 2 * m, ?_, hadm, rfl⟩
    rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by
      rw [zsmul_eq_mul]
      push_cast
      ring⟩

/-! ### Examples -/

/-- Every degree outside `ℤ/2ℤ` has a Kirby colour. -/
theorem exists_isKirbyColor {r : ℕ} [NeZero r] (hr : 2 ≤ r)
    (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : ∀ n : ℤ, g ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ Ω, IsKirbyColor r g Ω := by
  obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective g
  exact ⟨kirbyColor r γ, isKirbyColor_kirbyColor_of_not_int hr fun n hn => hg n (by rw [hn])⟩

/-- For `r = 2` and `γ` not an integer, `(V_{γ + 1} - V_{γ - 1}) / sin (π γ / 2)` is a Kirby
colour of the degree of `γ`. -/
theorem isKirbyColor_two_of_not_int {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) :
    IsKirbyColor 2 (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Finsupp.single (typicalModule 2 (γ + 1)) (1 / Complex.sin (Real.pi * γ / 2)) -
        Finsupp.single (typicalModule 2 (γ - 1)) (1 / Complex.sin (Real.pi * γ / 2))) := by
  rw [← kirbyColor_two_of_not_int hγ]
  exact isKirbyColor_kirbyColor_of_not_int le_rfl hγ

/-- For `r = 2` the combination `V_2 - V_0` is a Kirby colour of the degree of `1`: it is
`Ω_1 = d(0) V_0 + d(2) V_2`, and `0` and `2` are multiples of `r = 2`. -/
theorem isKirbyColor_two_one :
    IsKirbyColor 2 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (Finsupp.single (typicalModule 2 2) 1 - Finsupp.single (typicalModule 2 0) 1) := by
  have h0 : modifiedDim 2 (1 - 1) = -1 := by
    rw [sub_self, modifiedDim_zero_right]
    norm_num
  have h2 : modifiedDim 2 (1 + 1) = 1 := by
    have h := modifiedDim_intCast_mul_self two_ne_zero 1
    rw [show (((1 : ℤ) : ℂ) * ((2 : ℕ) : ℂ)) = 1 + 1 by push_cast; ring] at h
    rw [h]
    norm_num
  have e : kirbyColor 2 1 =
      Finsupp.single (typicalModule 2 2) 1 - Finsupp.single (typicalModule 2 0) 1 := by
    rw [kirbyColor_two, h0, h2, sub_self, Finsupp.single_neg,
      show (1 : ℂ) + 1 = 2 by norm_num]
    abel
  rw [← e]
  refine isKirbyColor_kirbyColor le_rfl fun k hk => Or.inr ?_
  rw [weightSet_two, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩

/-! ### Non-examples -/

/-- For `r = 2` the degree `0` has no Kirby colour: for an even integer `γ` the number `γ + 1`
is an odd integer. -/
theorem not_isKirbyColor_two_zero (Ω : WeightModuleB 2 →₀ ℂ) : ¬ IsKirbyColor 2 0 Ω := by
  rintro ⟨-, γ, hγ, hadm, -⟩
  have h0 : (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = ((0 : ℂ) : ℂ ⧸ _) := hγ
  rw [QuotientAddGroup.eq] at h0
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 h0
  rw [zsmul_eq_mul] at hm
  have hγ' : γ = ((-2 * m : ℤ) : ℂ) := by
    push_cast
    linear_combination hm
  rcases hadm 1 (by decide) with h | ⟨l, hl⟩
  · exact h (-2 * m + 1) (by rw [hγ']; push_cast; ring)
  · rw [hγ'] at hl
    have h2 : (-2 * m + 1 : ℤ) = l * 2 := by exact_mod_cast hl
    omega

/-- For `r ≥ 3` no degree of `ℤ/2ℤ` has a Kirby colour: two integers that differ by `2` are not
both multiples of `r`. -/
theorem not_isKirbyColor_intCast {r : ℕ} [NeZero r] (hr : 3 ≤ r) (n : ℤ)
    (Ω : WeightModuleB r →₀ ℂ) :
    ¬ IsKirbyColor r ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω := by
  rintro ⟨-, γ, hγ, hadm, -⟩
  rw [QuotientAddGroup.eq] at hγ
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hγ
  rw [zsmul_eq_mul] at hm
  have hγ' : γ = ((n - 2 * m : ℤ) : ℂ) := by
    push_cast
    linear_combination hm
  have hk1 : (1 - (r : ℤ)) ∈ weightSet r := mem_weightSet_iff.2 ⟨le_rfl, by omega, ⟨0, by ring⟩⟩
  have hk2 : (3 - (r : ℤ)) ∈ weightSet r := mem_weightSet_iff.2 ⟨by omega, by omega, ⟨1, by ring⟩⟩
  rcases hadm _ hk1 with h | ⟨l₁, hl₁⟩
  · exact h (n - 2 * m + (1 - r)) (by rw [hγ']; push_cast; ring)
  rcases hadm _ hk2 with h | ⟨l₂, hl₂⟩
  · exact h (n - 2 * m + (3 - r)) (by rw [hγ']; push_cast; ring)
  rw [hγ'] at hl₁ hl₂
  have h1 : (n - 2 * m + (1 - r) : ℤ) = l₁ * r := by exact_mod_cast hl₁
  have h2 : (n - 2 * m + (3 - r) : ℤ) = l₂ * r := by exact_mod_cast hl₂
  have h3 : (2 : ℤ) = (l₂ - l₁) * r := by linear_combination h2 - h1
  have h4 : (r : ℤ) ∣ 2 := ⟨l₂ - l₁, by rw [h3]; ring⟩
  have h5 := Int.le_of_dvd (by norm_num) h4
  omega

/-- For `r = 1`, outside the range `r ≥ 2` of the sources, nothing is a Kirby colour. -/
theorem not_isKirbyColor_one (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (Ω : WeightModuleB 1 →₀ ℂ) : ¬ IsKirbyColor 1 g Ω := by
  rintro ⟨h, -⟩
  omega

/-! ### Properties -/

/-- The coefficient of `V_{γ + k}` in a Kirby colour `Ω_γ` does not vanish. -/
theorem kirbyColor_apply_typicalModule_ne_zero {r : ℕ} (hr : r ≠ 0) {γ : ℂ}
    (hγ : ∀ k ∈ weightSet r, (∀ n : ℤ, γ + k ≠ n) ∨ ∃ m : ℤ, γ + k = m * r) {k : ℤ}
    (hk : k ∈ weightSet r) : kirbyColor r γ (typicalModule r (γ + k)) ≠ 0 := by
  rw [kirbyColor_apply_typicalModule hr γ hk]
  exact modifiedDim_ne_zero hr (hγ k hk)

/-- Exactly `r` modules occur in a Kirby colour. -/
theorem IsKirbyColor.card_support {r : ℕ} [NeZero r] {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {Ω : WeightModuleB r →₀ ℂ} (h : IsKirbyColor r g Ω) : Ω.support.card = r := by
  classical
  obtain ⟨-, γ, -, hadm, rfl⟩ := h
  have hr : r ≠ 0 := NeZero.ne r
  have hinj : Function.Injective fun k : ℤ => typicalModule r (γ + k) := by
    intro k l h
    have h1 := typicalModule_injective hr h
    have h2 : ((k : ℤ) : ℂ) = l := by linear_combination h1
    exact_mod_cast h2
  have hsupp : (kirbyColor r γ).support =
      (weightSet r).image fun k : ℤ => typicalModule r (γ + k) := by
    ext U
    rw [Finsupp.mem_support_iff, mem_image]
    constructor
    · intro h
      by_contra hne
      exact h (kirbyColor_apply_eq_zero γ U fun k hk hU => hne ⟨k, hk, hU.symm⟩)
    · rintro ⟨k, hk, rfl⟩
      exact kirbyColor_apply_typicalModule_ne_zero hr hadm hk
  rw [hsupp, card_image_of_injective _ hinj, card_weightSet]

/-- The zero combination is not a Kirby colour. -/
theorem not_isKirbyColor_zero {r : ℕ} [NeZero r] (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ¬ IsKirbyColor r g 0 := by
  intro h
  have h1 := h.card_support
  rw [Finsupp.support_zero, card_empty] at h1
  exact NeZero.ne r h1.symm

/-- Every module that occurs in a Kirby colour of degree `g` is homogeneous of degree `g`. -/
theorem IsKirbyColor.hasDegree_of_mem_support {r : ℕ} [NeZero r]
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : WeightModuleB r →₀ ℂ}
    (h : IsKirbyColor r g Ω) {U : WeightModuleB r} (hU : U ∈ Ω.support) :
    WeightModuleB.hasDegree r g U := by
  obtain ⟨-, γ, rfl, -, rfl⟩ := h
  exact hasDegree_of_mem_support_kirbyColor γ hU

/-- A Kirby colour has one degree only. -/
theorem IsKirbyColor.degree_unique {r : ℕ} [NeZero r]
    {g g' : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : WeightModuleB r →₀ ℂ}
    (h : IsKirbyColor r g Ω) (h' : IsKirbyColor r g' Ω) : g = g' := by
  have hr : r ≠ 0 := NeZero.ne r
  obtain ⟨-, γ, rfl, hadm, rfl⟩ := h
  have hk : (1 - (r : ℤ)) ∈ weightSet r :=
    mem_weightSet_iff.2 ⟨le_rfl, by have := Nat.pos_of_ne_zero hr; omega, ⟨0, by ring⟩⟩
  have hU : typicalModule r (γ + ((1 - (r : ℤ) : ℤ) : ℂ)) ∈ (kirbyColor r γ).support :=
    Finsupp.mem_support_iff.2 (kirbyColor_apply_typicalModule_ne_zero hr hadm hk)
  obtain ⟨γ', rfl⟩ := QuotientAddGroup.mk_surjective g'
  obtain ⟨m, hm⟩ := (hasDegree_typicalModule_iff γ' _).1 (h'.hasDegree_of_mem_support hU)
  rw [QuotientAddGroup.eq]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast at hm ⊢
  linear_combination hm

/-- A degree has several Kirby colours: for `γ` not an integer, `Ω_γ` and `Ω_{γ + 2}` are two
different Kirby colours of the degree of `γ`. -/
theorem exists_isKirbyColor_ne {r : ℕ} [NeZero r] (hr : 2 ≤ r) {γ : ℂ} (hγ : ∀ n : ℤ, γ ≠ n) :
    ∃ Ω Ω', IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω ∧
      IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) Ω' ∧ Ω ≠ Ω' := by
  have hr0 : r ≠ 0 := NeZero.ne r
  have hγ2 : ∀ n : ℤ, γ + 2 ≠ n := fun n hn => hγ (n - 2) (by
    push_cast
    linear_combination hn)
  have h2 : IsKirbyColor r (γ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (kirbyColor r (γ + 2)) := by
    have h := isKirbyColor_kirbyColor_of_not_int hr hγ2
    have e : ((γ + 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = γ := by
      rw [QuotientAddGroup.eq]
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩
    rwa [e] at h
  refine ⟨kirbyColor r (γ + 2), kirbyColor r γ, h2, isKirbyColor_kirbyColor_of_not_int hr hγ,
    fun heq => ?_⟩
  have hsub := kirbyColor_add_two_sub hr0 γ
  rw [heq, sub_self] at hsub
  have hval := congrArg (fun f : WeightModuleB r →₀ ℂ => f (typicalModule r (γ + r + 1))) hsub
  have hne : typicalModule r (γ + r + 1) ≠ typicalModule r (γ + 1 - r) := by
    intro h
    have h1 := typicalModule_injective hr0 h
    have h3 : (r : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h1
    exact hr0 (by exact_mod_cast h3)
  have hd : modifiedDim r (γ + 1 - r) ≠ 0 := modifiedDim_ne_zero hr0 (Or.inl fun n hn =>
    hγ (n - 1 + r) (by
      push_cast
      linear_combination hn))
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, sub_zero] at hval
  exact hd hval.symm

/-- **The defining property.**  Let `g` be a degree outside `ℤ/2ℤ` and let `V_β` be homogeneous
of degree `g`.  A circle with framing `-1` coloured by any Kirby colour of degree `g` (the double
braiding with the strand, and the inverse of the twist on the circle) around a strand coloured
`V_β` acts on the strand as `Δ₋` times the twist of `V_β`: the result does not depend on the
Kirby colour of degree `g` that is taken. -/
theorem IsKirbyColor.sum_smul_rightPartialTrace_twist_inv {r : ℕ} [NeZero r]
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {Ω : WeightModuleB r →₀ ℂ}
    (h : IsKirbyColor r g Ω)
    (hg : ∀ n : ℤ, g ≠ ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) {β : ℂ}
    (hβ : WeightModuleB.hasDegree r g (typicalModule r β)) :
    (Ω.sum fun U c =>
      c • ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) U
        ((β_ (typicalModule r β) U).hom ≫ (β_ U (typicalModule r β)).hom ≫
          typicalModule r β ◁ (WeightModuleB.twist r).inv.app U)) =
      deltaMinus r • (WeightModuleB.twist r).hom.app (typicalModule r β) := by
  obtain ⟨-, γ, rfl, -, rfl⟩ := h
  exact kirbyColor_sum_smul_rightPartialTrace_twist_inv (fun n hn => hg n (by rw [hn])) hβ

end CGP
