import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SixPlat

/-!
# The plats of four strands of three families of symmetric unions

A symmetric union of six strands is the plat of `g σ₁^± σ₃^∓ g⁻¹`.  The kinks of three minima, the
exchanges of neighbouring minima and the turns of one minimum round a strand do nothing below
them.  With these moves the braid becomes one crossing of the strands `3`, `4` between two braids
of four strands, for `g` of four strands, for `g = σ₁⁻¹σ₀ⁿσ₁σ₃σ₂ᵉ` and for
`g = σ₁ᶜσ₀ᵏ⁺¹σ₁σ₃⁻¹σ₂ᵏ`, and so its plat is one of four strands, on three positions.

## Main results

* `Canon.TwoBridgeRibbon.isPlatOf_family₁`
* `Canon.TwoBridgeRibbon.isPlatOf_family₂`
* `Canon.TwoBridgeRibbon.isPlatOf_family₃`
-/

namespace Canon.TwoBridgeRibbon

open SlicedTangle BridgePlat BraidGroup

variable {K : Knot}

/-! ### The kinks of four strands form a normal subgroup -/

/-- The kinks of the two minima against each other are among the kinks. -/
theorem pairKink_mem_kinkGroup : pairKink ∈ kinkGroup := Subgroup.subset_closure (Or.inl rfl)

/-- The subgroup of the kinks of two minima is normal. -/
theorem normal_kinkGroup : kinkGroup.Normal := by
  refine ⟨fun k hk g => ?_⟩
  have ha := pairKink_mem_kinkGroup
  have e₂ : (σ 2 : BraidGroup 4) = pairKink⁻¹ * σ 0 := by simp [pairKink, mul_assoc]
  induction g using BraidGroup.induction_on generalizing k with
  | one => simpa using hk
  | σ_mul i β ih =>
    have h := ih k hk
    rw [show σ i * β * k * (σ i * β)⁻¹ = σ i * (β * k * β⁻¹) * (σ i)⁻¹ by group]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · exact conj_mem_kinkGroup (Or.inl rfl) h
    · exact conj_mem_kinkGroup (Or.inr (Or.inr (Or.inl rfl))) h
    · rw [e₂, show ∀ p s x : BraidGroup 4, p⁻¹ * s * x * (p⁻¹ * s)⁻¹ = p⁻¹ * (s * x * s⁻¹) * p
        from fun p s x => by group]
      exact mul_mem (mul_mem (inv_mem ha) (conj_mem_kinkGroup (Or.inl rfl) h)) ha
  | inv_σ_mul i β ih =>
    have h := ih k hk
    rw [show (σ i)⁻¹ * β * k * ((σ i)⁻¹ * β)⁻¹ = (σ i)⁻¹ * (β * k * β⁻¹) * (σ i)⁻¹⁻¹ by group]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · exact conj_mem_kinkGroup (Or.inr (Or.inl rfl)) h
    · exact conj_mem_kinkGroup (Or.inr (Or.inr (Or.inr rfl))) h
    · rw [e₂, show ∀ p s x : BraidGroup 4,
          (p⁻¹ * s)⁻¹ * x * (p⁻¹ * s)⁻¹⁻¹ = s⁻¹ * (p * x * p⁻¹) * s⁻¹⁻¹ from fun p s x => by group]
      exact conj_mem_kinkGroup (Or.inr (Or.inl rfl)) (mul_mem (mul_mem ha h) (inv_mem ha))

/-- A power of the right crossing above minima side by side may be turned into one of the left
crossing. -/
theorem isPlatOf_turn_right (γ δ : BraidGroup 4) (k : ℤ) :
    IsPlatOf K (γ * σ 2 ^ k * δ) false ↔ IsPlatOf K (γ * σ 0 ^ k * δ) false := by
  have hc : Commute (σ 0 : BraidGroup 4) (σ 2) := commute_σ (Or.inl (by decide))
  have e : (σ 2 : BraidGroup 4) ^ k = σ 0 ^ k * pairKink ^ (-k) := by
    rw [pairKink, hc.inv_right.mul_zpow, inv_zpow', neg_neg]
    group
  have hm : δ⁻¹ * pairKink ^ (-k) * δ⁻¹⁻¹ ∈ sideStabiliser :=
    kinkGroup_le_sideStabiliser (normal_kinkGroup.conj_mem _
      (zpow_mem pairKink_mem_kinkGroup _) _)
  rw [show γ * σ 2 ^ k * δ = γ * σ 0 ^ k * δ * (δ⁻¹ * pairKink ^ (-k) * δ⁻¹⁻¹) by rw [e]; group]
  exact hm K _

/-! ### The first four of six strands -/

/-- A braid of the first four of six strands. -/
def lowerFour : BraidGroup 4 →* BraidGroup 6 := shift 0 (by norm_num)

/-- The generators of the first four strands. -/
@[simp]
theorem lowerFour_σ : lowerFour (σ 0) = σ 0 ∧ lowerFour (σ 1) = σ 1 ∧ lowerFour (σ 2) = σ 2 :=
  ⟨shift_σ .., shift_σ .., shift_σ ..⟩

/-- The kink of the first minimum does nothing below three minima. -/
theorem σ₀_mem_sixStabiliser : σ 0 ∈ sixStabiliser := by
  have := (isCupWord_kink true).shift_zero_mem fun a b =>
    ⟨a.flip, b, by simp [platEnds, braidEnds, swapAt]⟩
  simpa [ofWord] using this

/-- The kink of the second minimum does nothing below three minima. -/
theorem σ₂_mem_sixStabiliser : σ 2 ∈ sixStabiliser := by
  have := (isCupWord_kink_second true).shift_zero_mem fun a b =>
    ⟨a, b.flip, by simp [platEnds, braidEnds, swapAt]⟩
  simpa [ofWord] using this

/-- The exchange of the last two minima does nothing below three minima. -/
theorem exchange_mem_sixStabiliser :
    (σ 3 * σ 2 * σ 4 * σ 3 : BraidGroup 6) ∈ sixStabiliser := by
  have := (isCupWord_exchange true).shift_two_mem fun a b =>
    ⟨b, a, by simp [platEnds, braidEnds, swapAt]⟩
  simpa [ofWord, mul_assoc] using this

/-- The turn of the last minimum round the strand beside it does nothing below three minima. -/
theorem loop_mem_sixStabiliser :
    (σ 3 * σ 4 * σ 4 * σ 3 : BraidGroup 6) ∈ sixStabiliser := by
  have := (isCupWord_loop true).shift_two_mem fun a b =>
    ⟨a, b, by simp [platEnds, braidEnds, swapAt]⟩
  simpa [ofWord, mul_assoc] using this

/-- The kinks of the first two minima do nothing below three minima. -/
theorem lowerFour_mem_sixStabiliser {k : BraidGroup 4} (hk : k ∈ kinkGroup) :
    lowerFour k ∈ sixStabiliser := by
  suffices h : kinkGroup ≤ sixStabiliser.comap lowerFour from h hk
  rw [kinkGroup, Subgroup.closure_le]
  rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, Subgroup.mem_comap]
  · simpa [pairKink] using mul_mem σ₀_mem_sixStabiliser (inv_mem σ₂_mem_sixStabiliser)
  · have hS := (isCupWord_exchange true).shift_zero_mem fun a b =>
      ⟨b, a, by simp [platEnds, braidEnds, swapAt]⟩
    have hL := (isCupWord_loop true).shift_zero_mem fun a b =>
      ⟨a, b, by simp [platEnds, braidEnds, swapAt]⟩
    have h := mul_mem hS (inv_mem hL)
    have e : pairSlide = ofWord ([(1, true), (0, true), (2, true), (1, true)] : BraidWord 4) *
        (ofWord ([(1, true), (2, true), (2, true), (1, true)] : BraidWord 4))⁻¹ := by
      simp only [pairSlide, pairKink, ofWord_cons, ofWord_nil, cond_true, mul_one]
      group
    rwa [e, map_mul, map_inv]

/-- The second minimum carried round the strand beside it on its right does nothing below three
minima. -/
theorem turn_mem_sixStabiliser : (σ 3 * σ 2 * σ 2 * σ 3 : BraidGroup 6) ∈ sixStabiliser := by
  have h := mul_mem (mul_mem exchange_mem_sixStabiliser (inv_mem loop_mem_sixStabiliser))
    exchange_mem_sixStabiliser
  have hc : Commute (σ 2 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have e : (σ 3 * σ 2 * σ 4 * σ 3 * (σ 3 * σ 4 * σ 4 * σ 3)⁻¹ * (σ 3 * σ 2 * σ 4 * σ 3) :
      BraidGroup 6) = σ 3 * σ 2 * σ 2 * σ 3 :=
    calc _ = σ 3 * σ 2 * (σ 4)⁻¹ * (σ 2 * σ 4) * σ 3 := by group
      _ = σ 3 * σ 2 * (σ 4)⁻¹ * (σ 4 * σ 2) * σ 3 := by rw [hc.eq]
      _ = _ := by group
  rwa [e] at h

/-! ### The braids -/

/-- **First family.** The symmetric union of a braid of four strands is the plat of four strands
of its conjugate of the middle crossing. -/
theorem isPlatOf_family₁ (b : BraidGroup 4) (o : Bool)
    (hK : IsSixPlatOf K (lowerFour b *
      (cond o (σ 1) (σ 1)⁻¹ * cond (!o) (σ 3) (σ 3)⁻¹) * (lowerFour b)⁻¹)) :
    IsPlatOf K (σ 0 * σ 1 * (b * cond o (σ 1) (σ 1)⁻¹ * b⁻¹)) false := by
  have e : lowerFour (b * cond o (σ 1) (σ 1)⁻¹) = lowerFour b * cond o (σ 1) (σ 1)⁻¹ := by
    cases o <;> simp
  refine IsSixPlatOf.isPlatOf_destabilise (!o) ?_
  rw [← lowerFour, e, map_inv]
  convert hK using 1
  cases o <;> simp [mul_assoc]

/-- **Second family.** The symmetric union of `σ₁⁻¹σ₀ⁿσ₁σ₃σ₂ᵉ` is a plat of four strands on three
positions. -/
theorem isPlatOf_family₂ (n e : ℤ)
    (hK : IsSixPlatOf K ((σ 1)⁻¹ * σ 0 ^ n * σ 1 * σ 3 * σ 2 ^ e * (σ 1 * (σ 3)⁻¹) *
      ((σ 1)⁻¹ * σ 0 ^ n * σ 1 * σ 3 * σ 2 ^ e)⁻¹)) :
    IsPlatOf K (σ 0 ^ (n + 1) * σ 1 * (σ 0)⁻¹ * σ 1 ^ (-e) * σ 0 ^ (-n) * σ 1 ^ (2 : ℤ) *
      σ 0 ^ (e + 1) * σ 1) false := by
  have h₁₂ : (σ 1 * σ 2 * σ 1 : BraidGroup 6) = σ 2 * σ 1 * σ 2 := σ_braid rfl
  have h₂₃ : (σ 2 * σ 3 * σ 2 : BraidGroup 6) = σ 3 * σ 2 * σ 3 := σ_braid rfl
  have c₀₂ : Commute (σ 0 : BraidGroup 6) (σ 2) := commute_σ (Or.inl (by decide))
  have c₀₃ : Commute (σ 0 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c₁₃ : Commute (σ 1 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have s₃₂ : σ 3 * σ 2 ^ e * (σ 3)⁻¹ = (σ 2)⁻¹ * σ 3 ^ e * (σ 2 : BraidGroup 6) := by
    have b : σ 3 * σ 2 * (σ 3)⁻¹ = (σ 2)⁻¹ * σ 3 * ((σ 2)⁻¹ : BraidGroup 6)⁻¹ :=
      calc _ = (σ 2)⁻¹ * (σ 2 * σ 3 * σ 2) * (σ 3)⁻¹ := by group
        _ = _ := by rw [h₂₃]; group
    rw [← conj_zpow, b, conj_zpow, inv_inv]
  have s₂₁ : σ 2 * σ 1 * σ 2 ^ (-e) = σ 1 ^ (-e) * σ 2 * (σ 1 : BraidGroup 6) := by
    have b : (σ 2 * σ 1) * σ 2 * (σ 2 * σ 1)⁻¹ = (σ 1 : BraidGroup 6) := by
      rw [← h₁₂]; group
    calc _ = (σ 2 * σ 1 * σ 2 * (σ 2 * σ 1)⁻¹) ^ (-e) * (σ 2 * σ 1) := by rw [conj_zpow]; group
      _ = _ := by rw [b]; group
  have s₂₃ : σ 3 ^ e * (σ 2 * σ 3) = σ 2 * σ 3 * (σ 2 : BraidGroup 6) ^ e := by
    have b : (σ 2 * σ 3) * σ 2 * (σ 2 * σ 3)⁻¹ = (σ 3 : BraidGroup 6) := by rw [h₂₃]; group
    calc _ = (σ 2 * σ 3 * σ 2 * (σ 2 * σ 3)⁻¹) ^ e * (σ 2 * σ 3) := by rw [b]
      _ = _ := by rw [conj_zpow]; group
  have k : σ 2 * σ 1 * (σ 3)⁻¹ * (σ 3 * σ 2 * σ 2 * σ 3) =
      (σ 1 * σ 1 * σ 2 * σ 3 * σ 1 : BraidGroup 6) :=
    calc _ = (σ 2 * σ 1 * σ 2) * σ 2 * σ 3 := by group
      _ = (σ 1 * σ 2 * σ 1) * σ 2 * σ 3 := by rw [h₁₂]
      _ = σ 1 * (σ 2 * σ 1 * σ 2) * σ 3 := by group
      _ = σ 1 * (σ 1 * σ 2 * σ 1) * σ 3 := by rw [h₁₂]
      _ = σ 1 * σ 1 * σ 2 * (σ 1 * σ 3) := by group
      _ = _ := by rw [c₁₃.eq]; group
  set r : BraidGroup 6 := (σ 1)⁻¹ * σ 0 ^ n * σ 1 with hr
  have cr : Commute (σ 3)⁻¹ r⁻¹ :=
    (((c₁₃.inv_left.mul_left (c₀₃.zpow_left n)).mul_left c₁₃).symm).inv_inv
  have main : r * σ 3 * σ 2 ^ e * (σ 1 * (σ 3)⁻¹) * (r * σ 3 * σ 2 ^ e)⁻¹ *
      (σ 3 * σ 2 * σ 2 * σ 3) =
      r * (σ 2)⁻¹ * σ 1 ^ (-e) * σ 0 ^ (-n) * σ 1 * σ 1 * σ 2 * σ 3 * σ 2 ^ e * σ 1 :=
    calc _ = r * σ 3 * σ 2 ^ e * (σ 1 * (σ 3)⁻¹) * σ 2 ^ (-e) * ((σ 3)⁻¹ * r⁻¹) *
          (σ 3 * σ 2 * σ 2 * σ 3) := by group
      _ = r * (σ 3 * σ 2 ^ e * (σ 3)⁻¹) * σ 1 * σ 2 ^ (-e) * r⁻¹ * (σ 3)⁻¹ *
          (σ 3 * σ 2 * σ 2 * σ 3) := by rw [cr.eq, c₁₃.inv_right.eq]; group
      _ = r * (σ 2)⁻¹ * σ 3 ^ e * (σ 2 * σ 1 * σ 2 ^ (-e)) * r⁻¹ * (σ 3)⁻¹ *
          (σ 3 * σ 2 * σ 2 * σ 3) := by rw [s₃₂]; group
      _ = r * (σ 2)⁻¹ * (σ 3 ^ e * σ 1 ^ (-e)) * (σ 2 * σ 0 ^ (-n)) * σ 1 * (σ 3)⁻¹ *
          (σ 3 * σ 2 * σ 2 * σ 3) := by rw [s₂₁, hr]; group
      _ = r * (σ 2)⁻¹ * σ 1 ^ (-e) * (σ 3 ^ e * σ 0 ^ (-n)) *
          (σ 2 * σ 1 * (σ 3)⁻¹ * (σ 3 * σ 2 * σ 2 * σ 3)) := by
        rw [← ((c₁₃.zpow_left (-e)).zpow_right e).eq, ← (c₀₂.zpow_left (-n)).eq]; group
      _ = r * (σ 2)⁻¹ * σ 1 ^ (-e) * σ 0 ^ (-n) * (σ 3 ^ e * (σ 1 * σ 1)) * (σ 2 * σ 3) * σ 1 := by
        rw [k, ← ((c₀₃.zpow_left (-n)).zpow_right e).eq]; group
      _ = r * (σ 2)⁻¹ * σ 1 ^ (-e) * σ 0 ^ (-n) * σ 1 * σ 1 * (σ 3 ^ e * (σ 2 * σ 3)) * σ 1 := by
        rw [← ((c₁₃.mul_left c₁₃).zpow_right e).eq]; group
      _ = _ := by rw [s₂₃]; group
  have h₄ : IsPlatOf K (σ 0 * σ 1 * ((σ 1)⁻¹ * σ 0 ^ n * σ 1 * (σ 2)⁻¹ * σ 1 ^ (-e) *
      σ 0 ^ (-n) * σ 1 * σ 1 * σ 2 * (σ 2 ^ e * σ 1))) false := by
    refine IsSixPlatOf.isPlatOf_destabilise true ?_
    have := (turn_mem_sixStabiliser K _).2 hK
    rw [main] at this
    rw [← lowerFour]
    simpa only [cond_true, map_mul, map_inv, map_zpow, lowerFour_σ, hr, mul_assoc] using this
  have h₅ : IsPlatOf K (σ 0 ^ (n + 1) * σ 1 * σ 2 ^ (-1 : ℤ) * (σ 1 ^ (-e) * σ 0 ^ (-n) *
      σ 1 ^ (2 : ℤ) * σ 2 ^ (e + 1) * σ 1)) false := by
    convert h₄ using 1; rw [zpow_two]; group
  have h₆ : IsPlatOf K (σ 0 ^ (n + 1) * σ 1 * (σ 0)⁻¹ * σ 1 ^ (-e) * σ 0 ^ (-n) *
      σ 1 ^ (2 : ℤ) * σ 2 ^ (e + 1) * σ 1) false := by
    convert (isPlatOf_turn_right _ _ (-1)).1 h₅ using 1; group
  exact (isPlatOf_turn_right _ _ (e + 1)).1 h₆

/-- The turn of the second of three minima and the crossing between the last two carry the
conjugate of the crossing `σ 3` to one of the crossing `σ 1`. -/
theorem conj_eq_conj_σ₁ :
    ((σ 0)⁻¹ * (σ 3 * (σ 2)⁻¹ * σ 4 * (σ 3)⁻¹)) *
        ((σ 0 * σ 1 * (σ 3)⁻¹) * σ 2 * (σ 0 * σ 1 * (σ 3)⁻¹)⁻¹) *
          ((σ 0)⁻¹ * (σ 3 * (σ 2)⁻¹ * σ 4 * (σ 3)⁻¹))⁻¹ =
      ((σ 2)⁻¹ * (σ 3 * σ 4 * σ 4 * σ 3)⁻¹ * σ 2) * σ 1 *
        ((σ 2)⁻¹ * (σ 3 * σ 4 * σ 4 * σ 3 : BraidGroup 6)⁻¹ * σ 2)⁻¹ := by
  have h₁₂ : (σ 1 * σ 2 * σ 1 : BraidGroup 6) = σ 2 * σ 1 * σ 2 := σ_braid rfl
  have h₂₃ : (σ 2 * σ 3 * σ 2 : BraidGroup 6) = σ 3 * σ 2 * σ 3 := σ_braid rfl
  have h₃₄ : (σ 3 * σ 4 * σ 3 : BraidGroup 6) = σ 4 * σ 3 * σ 4 := σ_braid rfl
  have c₀₂ : Commute (σ 0 : BraidGroup 6) (σ 2) := commute_σ (Or.inl (by decide))
  have c₀₃ : Commute (σ 0 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c₀₄ : Commute (σ 0 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have c₁₃ : Commute (σ 1 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c₁₄ : Commute (σ 1 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have c₂₄ : Commute (σ 2 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  set U : BraidGroup 6 := σ 3 * σ 4 * σ 4 * σ 3 with hU
  set g : BraidGroup 6 := σ 3 * (σ 2)⁻¹ * σ 4 * (σ 3)⁻¹ with hg
  set M : BraidGroup 6 := σ 1 * σ 2 * σ 3 * σ 2 * σ 1 * σ 4 with hM
  have cg : Commute (σ 0) g :=
    ((c₀₃.mul_right c₀₂.inv_right).mul_right c₀₄).mul_right c₀₃.inv_right
  have cU : Commute (σ 1) U := ((c₁₃.mul_right c₁₄).mul_right c₁₄).mul_right c₁₃
  have m₂ : M * σ 2 = σ 2 * M :=
    calc _ = σ 1 * σ 2 * σ 3 * σ 2 * σ 1 * (σ 4 * σ 2) := by rw [hM]; group
      _ = σ 1 * σ 2 * σ 3 * (σ 2 * σ 1 * σ 2) * σ 4 := by rw [← c₂₄.eq]; group
      _ = σ 1 * σ 2 * (σ 3 * σ 1) * σ 2 * σ 1 * σ 4 := by rw [← h₁₂]; group
      _ = (σ 1 * σ 2 * σ 1) * σ 3 * σ 2 * σ 1 * σ 4 := by rw [← c₁₃.eq]; group
      _ = _ := by rw [h₁₂, hM]; group
  have hBA : U * σ 1 * σ 2 * g * σ 1 * (σ 3)⁻¹ = M := by
    have a : σ 2 * σ 3 * (σ 2)⁻¹ = (σ 3)⁻¹ * σ 2 * (σ 3 : BraidGroup 6) :=
      calc _ = (σ 3)⁻¹ * (σ 3 * σ 2 * σ 3) * (σ 2)⁻¹ := by group
        _ = _ := by rw [← h₂₃]; group
    have b : σ 3 * σ 4 * (σ 3)⁻¹ = (σ 4)⁻¹ * σ 3 * (σ 4 : BraidGroup 6) :=
      calc _ = (σ 4)⁻¹ * (σ 4 * σ 3 * σ 4) * (σ 3)⁻¹ := by group
        _ = _ := by rw [← h₃₄]; group
    have c : Commute (σ 4) (σ 1 * σ 2 : BraidGroup 6) := (c₁₄.mul_left c₂₄).symm
    calc _ = U * σ 1 * (σ 2 * σ 3 * (σ 2)⁻¹) * σ 4 * (σ 3)⁻¹ * σ 1 * (σ 3)⁻¹ := by
          rw [hg]; group
      _ = σ 3 * σ 4 * σ 4 * (σ 3 * σ 1) * (σ 3)⁻¹ * σ 2 * (σ 3 * σ 4 * (σ 3)⁻¹) * σ 1 *
          (σ 3)⁻¹ := by rw [a, hU]; group
      _ = σ 3 * σ 4 * (σ 4 * (σ 1 * σ 2)) * (σ 4)⁻¹ * σ 3 * σ 4 * σ 1 * (σ 3)⁻¹ := by
        rw [b, ← c₁₃.eq]; group
      _ = σ 3 * σ 4 * σ 1 * σ 2 * σ 3 * σ 4 * σ 1 * (σ 3)⁻¹ := by rw [c.eq]; group
      _ = σ 3 * (σ 4 * (σ 1 * σ 2)) * σ 3 * σ 4 * σ 1 * (σ 3)⁻¹ := by group
      _ = σ 3 * σ 1 * σ 2 * (σ 4 * σ 3 * σ 4) * σ 1 * (σ 3)⁻¹ := by rw [c.eq]; group
      _ = (σ 3 * σ 1) * σ 2 * σ 3 * σ 4 * (σ 3 * σ 1) * (σ 3)⁻¹ := by rw [← h₃₄]; group
      _ = σ 1 * (σ 3 * σ 2 * σ 3) * (σ 4 * σ 1) := by rw [← c₁₃.eq]; group
      _ = _ := by rw [← h₂₃, ← c₁₄.eq, hM]; group
  have e₁ : (σ 2)⁻¹ * (σ 1)⁻¹ * σ 2 * σ 1 * σ 2 = (σ 1 : BraidGroup 6) :=
    calc _ = (σ 2)⁻¹ * (σ 1)⁻¹ * (σ 2 * σ 1 * σ 2) := by group
      _ = _ := by rw [← h₁₂]; group
  calc _ = (σ 0)⁻¹ * (g * σ 0) * σ 1 * (σ 3)⁻¹ * σ 2 * σ 3 * (σ 1)⁻¹ * (σ 0)⁻¹ * g⁻¹ * σ 0 := by
        group
    _ = g * σ 1 * (σ 3)⁻¹ * σ 2 * σ 3 * (σ 1)⁻¹ * ((σ 0)⁻¹ * g⁻¹) * σ 0 := by
      rw [← cg.eq]; group
    _ = (σ 2)⁻¹ * (σ 1)⁻¹ * U⁻¹ * ((U * σ 1 * σ 2 * g * σ 1 * (σ 3)⁻¹) * σ 2 *
        (U * σ 1 * σ 2 * g * σ 1 * (σ 3)⁻¹)⁻¹) * U * σ 1 * σ 2 := by
      rw [cg.inv_inv.eq]; group
    _ = (σ 2)⁻¹ * ((σ 1)⁻¹ * U⁻¹) * σ 2 * (U * σ 1) * σ 2 := by rw [hBA, m₂]; group
    _ = (σ 2)⁻¹ * U⁻¹ * σ 2 * ((σ 2)⁻¹ * (σ 1)⁻¹ * σ 2 * σ 1 * σ 2) * (σ 2)⁻¹ * U * σ 2 := by
      rw [cU.inv_inv.eq, ← cU.eq]; group
    _ = _ := by rw [e₁]; group

/-- **Third family.** The symmetric union of `σ₁ᶜσ₀ᵏ⁺¹σ₁σ₃⁻¹σ₂ᵏ` is a plat of four strands on
three positions. -/
theorem isPlatOf_family₃ (c k : ℤ)
    (hK : IsSixPlatOf K (σ 1 ^ c * σ 0 ^ (k + 1) * σ 1 * (σ 3)⁻¹ * σ 2 ^ k * (σ 1 * (σ 3)⁻¹) *
      (σ 1 ^ c * σ 0 ^ (k + 1) * σ 1 * (σ 3)⁻¹ * σ 2 ^ k)⁻¹)) :
    IsPlatOf K (σ 0 * σ 1 ^ (c + 1) * σ 0 ^ (k + 1) * σ 1 * (σ 0)⁻¹ * σ 1 ^ (-c) *
      σ 0 ^ (2 : ℤ) * σ 1 ^ (-k)) false := by
  have h₂₃ : (σ 2 * σ 3 * σ 2 : BraidGroup 6) = σ 3 * σ 2 * σ 3 := σ_braid rfl
  have c₀₂ : Commute (σ 0 : BraidGroup 6) (σ 2) := commute_σ (Or.inl (by decide))
  have c₀₃ : Commute (σ 0 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c₀₄ : Commute (σ 0 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have c₁₃ : Commute (σ 1 : BraidGroup 6) (σ 3) := commute_σ (Or.inl (by decide))
  have c₁₄ : Commute (σ 1 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  have c₂₄ : Commute (σ 2 : BraidGroup 6) (σ 4) := commute_σ (Or.inl (by decide))
  set U : BraidGroup 6 := σ 3 * σ 4 * σ 4 * σ 3 with hU
  set g : BraidGroup 6 := σ 3 * (σ 2)⁻¹ * σ 4 * (σ 3)⁻¹ with hg
  set q : BraidGroup 6 := σ 0 * σ 1 * (σ 3)⁻¹ * σ 2 * (σ 0 * σ 1 * (σ 3)⁻¹)⁻¹ with hq
  set a : BraidGroup 6 := (σ 0)⁻¹ * g with ha
  set y : BraidGroup 6 := (σ 2)⁻¹ * U⁻¹ * σ 2 with hy
  -- the crossing `q` commutes with the crossings `1` and `2`
  obtain ⟨cq₁, cq₂⟩ : Commute (σ 1) q ∧ Commute (σ 2) q := by
    have h₀₁ : (σ 0 * σ 1 * σ 0 : BraidGroup 6) = σ 1 * σ 0 * σ 1 := σ_braid rfl
    have h₁₂ : (σ 1 * σ 2 * σ 1 : BraidGroup 6) = σ 2 * σ 1 * σ 2 := σ_braid rfl
    set d : BraidGroup 6 := σ 0 * σ 1 * σ 2 with hd
    have eq' : q = MulAut.conj d (σ 3) := by
      have : (σ 3)⁻¹ * σ 2 * σ 3 = σ 2 * σ 3 * (σ 2 : BraidGroup 6)⁻¹ :=
        calc _ = (σ 3)⁻¹ * (σ 2 * σ 3 * σ 2) * (σ 2)⁻¹ := by group
          _ = _ := by rw [h₂₃]; group
      calc q = σ 0 * σ 1 * ((σ 3)⁻¹ * σ 2 * σ 3) * (σ 1)⁻¹ * (σ 0)⁻¹ := by rw [hq]; group
        _ = _ := by rw [this, MulAut.conj_apply, hd]; group
    have e₁ : MulAut.conj d (σ 0) = σ 1 :=
      calc _ = σ 0 * σ 1 * (σ 2 * σ 0) * (σ 2)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹ := by
            rw [MulAut.conj_apply, hd]; group
        _ = (σ 0 * σ 1 * σ 0) * (σ 1)⁻¹ * (σ 0)⁻¹ := by rw [← c₀₂.eq]; group
        _ = _ := by rw [h₀₁]; group
    have e₂ : MulAut.conj d (σ 1) = σ 2 :=
      calc _ = σ 0 * (σ 1 * σ 2 * σ 1) * (σ 2)⁻¹ * (σ 1)⁻¹ * (σ 0)⁻¹ := by
            rw [MulAut.conj_apply, hd]; group
        _ = (σ 0 * σ 2) * (σ 0)⁻¹ := by rw [h₁₂]; group
        _ = _ := by rw [c₀₂.eq]; group
    rw [eq']
    exact ⟨e₁ ▸ c₀₃.map (MulAut.conj d).toMonoidHom, e₂ ▸ c₁₃.map (MulAut.conj d).toMonoidHom⟩
  have hB : σ 0 * σ 2 ^ k * σ 1 * (σ 3)⁻¹ * σ 2 ^ (-k) * σ 3 * (σ 1)⁻¹ * σ 0 ^ (-(k + 1)) =
      q ^ (-k) * (σ 2 * (σ 0)⁻¹) ^ k :=
    calc _ = σ 2 ^ k * q ^ (-k) * σ 0 ^ (-k) := by
          rw [(c₀₂.zpow_right k).eq, hq, conj_zpow]; group
      _ = q ^ (-k) * σ 2 ^ k * σ 0 ^ (-k) := by rw [((cq₂.zpow_left k).zpow_right (-k)).eq]
      _ = _ := by rw [c₀₂.symm.inv_right.mul_zpow, inv_zpow', mul_assoc]
  have hswap : a * q ^ (-k) * a⁻¹ = y * σ 1 ^ (-k) * y⁻¹ := by
    have : a * q * a⁻¹ = y * σ 1 * y⁻¹ := conj_eq_conj_σ₁
    rw [← conj_zpow, this, conj_zpow]
  have hy' : σ 1 ^ k * y * σ 1 ^ (-k) ∈ sixStabiliser := by
    set l : BraidGroup 6 := σ 1 ^ k * (σ 0 * (σ 2)⁻¹) * σ 1 ^ (-k) with hl
    have hlK : l ∈ sixStabiliser := by
      have := lowerFour_mem_sixStabiliser (normal_kinkGroup.conj_mem pairKink
        pairKink_mem_kinkGroup (σ 1 ^ k))
      simpa [pairKink, hl, zpow_neg] using this
    have cU : Commute (σ 1 ^ k * (σ 0)⁻¹) U⁻¹ :=
      (((((c₁₃.mul_right c₁₄).mul_right c₁₄).mul_right c₁₃).zpow_left k).mul_left
        (((c₀₃.mul_right c₀₄).mul_right c₀₄).mul_right c₀₃).inv_left).inv_right
    have : σ 1 ^ k * y * σ 1 ^ (-k) = l * U⁻¹ * l⁻¹ :=
      calc _ = (σ 1 ^ k * (σ 2)⁻¹) * U⁻¹ * (σ 1 ^ k * (σ 2)⁻¹)⁻¹ := by rw [hy]; group
        _ = l * (σ 1 ^ k * (σ 0)⁻¹ * U⁻¹) * (l * (σ 1 ^ k * (σ 0)⁻¹))⁻¹ := by
          rw [hl, c₀₂.inv_right.eq]; group
        _ = _ := by rw [cU.eq]; group
    rw [this]
    exact mul_mem (mul_mem hlK (inv_mem loop_mem_sixStabiliser)) (inv_mem hlK)
  have haK : a ∈ sixStabiliser := by
    refine mul_mem (inv_mem σ₀_mem_sixStabiliser) ?_
    have : g = U * (σ 3 * σ 2 * σ 4 * σ 3)⁻¹ :=
      calc g = σ 3 * ((σ 2)⁻¹ * σ 4) * (σ 3)⁻¹ := by rw [hg]; group
        _ = _ := by rw [c₂₄.inv_left.eq, hU]; group
    rw [this]
    exact mul_mem loop_mem_sixStabiliser (inv_mem exchange_mem_sixStabiliser)
  -- the braid that does nothing below three minima
  set E : BraidGroup 6 := σ 1 ^ k * (σ 0)⁻¹ * g * σ 1 ^ c * (σ 0 * σ 2 ^ k * σ 1 * (σ 3)⁻¹ *
    σ 2 ^ (-k) * σ 3 * (σ 1)⁻¹ * σ 0 ^ (-(k + 1))) * σ 1 ^ (-c) with hE
  have hEK : E ∈ sixStabiliser := by
    have e : E = σ 1 ^ k * y * σ 1 ^ (-k) * y⁻¹ * a *
        (σ 1 ^ c * (σ 2 * (σ 0)⁻¹) ^ k * σ 1 ^ (-c)) :=
      calc E = σ 1 ^ k * a * (σ 1 ^ c * q ^ (-k)) * (σ 2 * (σ 0)⁻¹) ^ k * σ 1 ^ (-c) := by
            rw [hE, hB, ha]; group
        _ = σ 1 ^ k * (a * q ^ (-k) * a⁻¹) * a *
            (σ 1 ^ c * (σ 2 * (σ 0)⁻¹) ^ k * σ 1 ^ (-c)) := by
          rw [((cq₁.zpow_left c).zpow_right (-k)).eq]; group
        _ = _ := by rw [hswap]; group
    have hlast : σ 1 ^ c * (σ 2 * (σ 0)⁻¹) ^ k * σ 1 ^ (-c) ∈ sixStabiliser := by
      have := lowerFour_mem_sixStabiliser (normal_kinkGroup.conj_mem (pairKink⁻¹ ^ k)
        (zpow_mem (inv_mem pairKink_mem_kinkGroup) _) (σ 1 ^ c))
      simpa [pairKink, zpow_neg] using this
    have hyK : y ∈ sixStabiliser :=
      mul_mem (mul_mem (inv_mem σ₂_mem_sixStabiliser) (inv_mem loop_mem_sixStabiliser))
        σ₂_mem_sixStabiliser
    rw [e]
    exact mul_mem (mul_mem (mul_mem hy' (inv_mem hyK)) haK) hlast
  set r : BraidGroup 6 := σ 1 ^ c * σ 0 ^ (k + 1) * σ 1 with hr
  have cr : Commute (σ 4) (r * (σ 0)⁻¹ * σ 1 ^ (-c)) :=
    ((((c₁₄.zpow_left c).mul_left (c₀₄.zpow_left (k + 1))).mul_left c₁₄).mul_left
      c₀₄.inv_left).mul_left (c₁₄.zpow_left (-c)) |>.symm
  have cs : Commute (σ 3)⁻¹ (σ 1 ^ c * σ 0) := ((c₁₃.zpow_left c).mul_left c₀₃).inv_right.symm
  set t : BraidGroup 6 := r * (σ 0)⁻¹ * σ 1 ^ (-c) * σ 2 * (σ 3)⁻¹ * (σ 0 * σ 1 ^ (-k)) with ht
  have main : (σ 4)⁻¹ * t * E = r * (σ 3)⁻¹ * σ 2 ^ k * (σ 1 * (σ 3)⁻¹) *
      (r * (σ 3)⁻¹ * σ 2 ^ k)⁻¹ :=
    calc _ = (σ 4)⁻¹ * ((r * (σ 0)⁻¹ * σ 1 ^ (-c)) * σ 4) * ((σ 3)⁻¹ * (σ 1 ^ c * σ 0)) *
          σ 2 ^ k * σ 1 * (σ 3)⁻¹ * σ 2 ^ (-k) * σ 3 * (σ 1)⁻¹ * σ 0 ^ (-(k + 1)) *
            σ 1 ^ (-c) := by rw [hE, ht, hg]; group
      _ = _ := by rw [← cr.eq, cs.eq, hr]; group
  have h₄ : IsPlatOf K (σ 0 * σ 1 * (σ 1 ^ c * σ 0 ^ (k + 1) * σ 1 * (σ 0)⁻¹ * σ 1 ^ (-c) * σ 2 *
      (σ 0 * σ 1 ^ (-k)))) false := by
    refine IsSixPlatOf.isPlatOf_destabilise false ?_
    rw [← main] at hK
    have := IsSixPlatOf.of_top_kink false ((hEK K _).1 hK)
    rw [← lowerFour]
    simpa only [cond_false, map_mul, map_inv, map_zpow, lowerFour_σ, ht, hr, mul_assoc] using this
  have h₅ : IsPlatOf K (σ 0 * σ 1 ^ (c + 1) * σ 0 ^ (k + 1) * σ 1 * (σ 0)⁻¹ * σ 1 ^ (-c) *
      σ 2 ^ (1 : ℤ) * (σ 0 * σ 1 ^ (-k))) false := by
    convert h₄ using 1; group
  convert (isPlatOf_turn_right _ _ 1).1 h₅ using 1
  rw [zpow_two]
  group

end Canon.TwoBridgeRibbon
