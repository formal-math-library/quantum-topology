import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatWordMoves

/-!
# Plats of four strands need three positions only

Below every braid a crossing of the ends of the second of two minima side by side may be taken
away, and a crossing beside the inner of two nested minima may be moved to the middle from either
side. So the two braids `σ₀σ₂⁻¹` and `σ₁σ₀σ₂⁻¹σ₁⁻¹` do nothing below two minima side by side,
and as they generate a normal subgroup with which every braid of four strands is a word in `σ₀`
and `σ₁`, every plat is one of a word without `σ₂`.

## Main results

* `Canon.BridgePlat.exists_isPlatOf_ne_two`: every plat is that of a word on three positions.
-/

namespace Canon.BridgePlat

open SlicedTangle BraidGroup Generator

variable {K : Knot}

/-- The braid of one letter. -/
theorem ofWord_singleton (i : Fin (4 - 1)) (o : Bool) :
    ofWord ([(i, o)] : BraidWord 4) = cond o (σ i) (σ i)⁻¹ := by
  cases o <;> simp [ofWord]

/-- A crossing of the ends of the second of two minima side by side turns that minimum over. -/
theorem platCups_kink_second (o : Bool) (a b : TangleEnd Unit) :
    ∃ a₁ b₁, braidEnds (platEnds false a b) ([(2, o)] : BraidWord 4) =
        braidEnds (platEnds false a₁ b₁) ([] : BraidWord 4) ∧
      PlainIsotopic [] (braidEnds (platEnds false a b) ([(2, o)] : BraidWord 4))
        (platCups false a b ++ braidSlices (platEnds false a b) ([(2, o)] : BraidWord 4))
        (platCups false a₁ b₁ ++ braidSlices (platEnds false a₁ b₁) ([] : BraidWord 4)) := by
  refine ⟨a, b.flip, by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (PlainIsotopic.refl pa).append
    (((Marked.plainIsotopic_cup_turn b o).whisker [a, a.flip] []).cast rfl rfl)
  simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker] using h₁

/-- A crossing to the right of the inner of two nested minima is the opposite crossing of the
neighbours above two minima side by side. -/
theorem platCups_swap_right (o : Bool) (a b : TangleEnd Unit) :
    braidEnds (platEnds true a b) ([(2, o)] : BraidWord 4) =
        braidEnds (platEnds false a b) ([(1, !o)] : BraidWord 4) ∧
      PlainIsotopic [] (braidEnds (platEnds true a b) ([(2, o)] : BraidWord 4))
        (platCups true a b ++ braidSlices (platEnds true a b) ([(2, o)] : BraidWord 4))
        (platCups false a b ++ braidSlices (platEnds false a b) ([(1, !o)] : BraidWord 4)) := by
  refine ⟨by simp [platEnds, braidEnds, swapAt], ?_⟩
  have pa : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup a, []⟩] [a, a.flip] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := ((((wordIsotopic_cup_crossing (Coupon := NoCoupon Unit) a.flip b (!o)).whisker [a]
    []).symm).appendLeft pa).plain
  simp [Slice.whisker] at h₁
  simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker] using h₁

/-- A crossing of the ends of the second of two minima side by side may be taken away. -/
theorem platBottomEquiv_kink_second : PlatBottomEquiv (σ 2, false) (1, false) := by
  intro K γ
  have key : ∀ (o : Bool) (δ : BraidGroup 4),
      IsPlatOf K (δ * cond o (σ 2) (σ 2)⁻¹) false → IsPlatOf K δ false := fun o δ hK => by
    have := IsPlatOf.of_bottom (γ := δ) (platCups_kink_second o) (by rwa [ofWord_singleton])
    rwa [ofWord_nil, mul_one] at this
  refine ⟨fun hK => by simpa using key true γ hK, fun hK => key false _ ?_⟩
  simpa using hK

/-- A crossing to the right of the inner of two nested minima moves to the middle pair above
minima side by side. -/
theorem platBottomEquiv_swap_right (o : Bool) :
    PlatBottomEquiv (cond o (σ 2) (σ 2)⁻¹, true) (cond o (σ 1)⁻¹ (σ 1), false) := by
  intro K γ
  have e : cond o (σ 1)⁻¹ (σ 1 : BraidGroup 4) = ofWord ([(1, !o)] : BraidWord 4) := by
    cases o <;> simp [ofWord]
  dsimp only
  rw [← ofWord_singleton, e]
  exact ⟨IsPlatOf.of_bottom fun a b => ⟨a, b, platCups_swap_right o a b⟩,
    IsPlatOf.of_bottom fun a b => ⟨a, b, (platCups_swap_right o a b).1.symm,
      ((platCups_swap_right o a b).2.cast rfl (platCups_swap_right o a b).1).symm⟩⟩

/-- The braids that do nothing below two minima side by side. -/
def sideStabiliser : Subgroup (BraidGroup 4) where
  carrier := {β | ∀ (K : Knot) (γ : BraidGroup 4),
    IsPlatOf K (γ * β) false ↔ IsPlatOf K γ false}
  one_mem' K γ := by simp
  mul_mem' {x y} hx hy K γ := by rw [← mul_assoc, hy K (γ * x), hx K γ]
  inv_mem' {x} hx K γ := by
    have := hx K (γ * x⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm

/-- The kinks of the two minima against each other. -/
def pairKink : BraidGroup 4 := σ 0 * (σ 2)⁻¹

/-- The conjugate of the kinks by the middle crossing. -/
def pairSlide : BraidGroup 4 := σ 1 * pairKink * (σ 1)⁻¹

/-- The subgroup of the kinks of the two minima against each other and of their conjugate. -/
def kinkGroup : Subgroup (BraidGroup 4) := Subgroup.closure {pairKink, pairSlide}

/-- The kinks do nothing below minima side by side. -/
theorem pairKink_mem_sideStabiliser : pairKink ∈ sideStabiliser := by
  have h₀ : σ 0 ∈ sideStabiliser := fun K γ => by
    simpa [kinkLetter] using platBottomEquiv_kink false K γ
  have h₂ : σ 2 ∈ sideStabiliser := fun K γ => by
    simpa using platBottomEquiv_kink_second K γ
  exact mul_mem h₀ (inv_mem h₂)

/-- Nor does their conjugate by the middle crossing. -/
theorem pairSlide_mem_sideStabiliser : pairSlide ∈ sideStabiliser := by
  intro K γ
  have e₀ : ∀ δ : BraidGroup 4, IsPlatOf K (δ * σ 0) true ↔ IsPlatOf K (δ * (σ 1)⁻¹) false :=
    fun δ => platBottomEquiv_swap_nested true K δ
  have e₂ : ∀ δ : BraidGroup 4, IsPlatOf K (δ * (σ 2)⁻¹) true ↔ IsPlatOf K (δ * σ 1) false :=
    fun δ => platBottomEquiv_swap_right false K δ
  have e₀' : ∀ δ : BraidGroup 4, IsPlatOf K (δ * (σ 0)⁻¹) true ↔ IsPlatOf K (δ * σ 1) false :=
    fun δ => platBottomEquiv_swap_nested false K δ
  have hc : (σ 2 : BraidGroup 4)⁻¹ * σ 0 = σ 0 * (σ 2)⁻¹ :=
    ((commute_σ (i := 0) (j := 2) (Or.inl (by decide))).inv_right).eq.symm
  calc IsPlatOf K (γ * pairSlide) false
      ↔ IsPlatOf K (γ * σ 1 * σ 0 * (σ 2)⁻¹ * σ 0) true := by
        rw [e₀]; simp only [pairSlide, pairKink, mul_assoc]
    _ ↔ IsPlatOf K (γ * σ 1 * σ 0 * σ 0 * σ 1) false := by
        rw [mul_assoc (γ * σ 1 * σ 0), hc, ← mul_assoc, e₂]
    _ ↔ IsPlatOf K (γ * σ 1 * σ 0) true := by
        rw [← e₀' (γ * σ 1 * σ 0 * σ 0), mul_inv_cancel_right]
    _ ↔ IsPlatOf K γ false := by rw [e₀, mul_inv_cancel_right]

/-- The subgroup of the kinks does nothing below minima side by side. -/
theorem kinkGroup_le_sideStabiliser : kinkGroup ≤ sideStabiliser := by
  rw [kinkGroup, Subgroup.closure_le]
  rintro x (rfl | rfl)
  exacts [pairKink_mem_sideStabiliser, pairSlide_mem_sideStabiliser]

/-- Conjugation by the left crossing keeps the kinks. -/
theorem σ₀_conj_pairKink : σ 0 * pairKink * (σ 0)⁻¹ = pairKink := by
  have hc : Commute (σ 0 : BraidGroup 4) ((σ 2)⁻¹) :=
    (commute_σ (i := 0) (j := 2) (Or.inl (by decide))).inv_right
  rw [pairKink, mul_assoc (σ 0), mul_assoc (σ 0) (σ 2)⁻¹, ← hc.inv_left.eq, mul_inv_cancel_left]

/-- Conjugation by the left crossing takes the conjugate of the kinks to its quotient by them. -/
theorem σ₀_conj_pairSlide : σ 0 * pairSlide * (σ 0)⁻¹ = pairSlide * pairKink⁻¹ := by
  set s : BraidGroup 4 := σ 0 with hs
  set t : BraidGroup 4 := σ 1 with ht
  set u : BraidGroup 4 := σ 2 with hu
  have hst : s * t * s = t * s * t := σ_braid rfl
  have htu : t * u * t = u * t * u := σ_braid rfl
  have key : t * u⁻¹ * t⁻¹ = u⁻¹ * t⁻¹ * u :=
    calc t * u⁻¹ * t⁻¹ = u⁻¹ * t⁻¹ * (t * u * t) * u⁻¹ * t⁻¹ := by group
      _ = u⁻¹ * t⁻¹ * (u * t * u) * u⁻¹ * t⁻¹ := by rw [htu]
      _ = _ := by group
  calc s * pairSlide * s⁻¹ = (s * t * s) * u⁻¹ * t⁻¹ * s⁻¹ := by
        simp only [pairSlide, pairKink, ← hs, ← ht, ← hu, mul_assoc]
    _ = t * s * (t * u⁻¹ * t⁻¹) * s⁻¹ := by rw [hst]; group
    _ = t * s * u⁻¹ * t⁻¹ * (u * s⁻¹) := by rw [key]; group
    _ = pairSlide * pairKink⁻¹ := by
        simp only [pairSlide, pairKink, ← hs, ← ht, ← hu, mul_inv_rev, inv_inv, mul_assoc]

/-- Conjugation by the middle crossing. -/
theorem σ₁_conj_pairSlide :
    σ 1 * pairSlide * (σ 1)⁻¹ = pairSlide * pairKink⁻¹ * pairSlide := by
  have hst : (σ 0 : BraidGroup 4) * σ 1 * σ 0 = σ 1 * σ 0 * σ 1 := σ_braid rfl
  have h : (σ 0 * σ 1 * σ 0) * pairKink * (σ 0 * σ 1 * σ 0)⁻¹ =
      (σ 1 * σ 0 * σ 1) * pairKink * (σ 1 * σ 0 * σ 1)⁻¹ := by rw [hst]
  have h₁ : (σ 0 * σ 1 * σ 0) * pairKink * (σ 0 * σ 1 * σ 0)⁻¹ = pairSlide * pairKink⁻¹ := by
    rw [← σ₀_conj_pairSlide]
    conv_rhs => rw [pairSlide, ← σ₀_conj_pairKink]
    group
  have h₂ : (σ 1 * σ 0 * σ 1) * pairKink * (σ 1 * σ 0 * σ 1)⁻¹ =
      (σ 1 * pairSlide * (σ 1)⁻¹) * pairSlide⁻¹ := by
    rw [show pairSlide⁻¹ = σ 1 * pairKink⁻¹ * (σ 1)⁻¹ by rw [pairSlide]; group]
    calc _ = σ 1 * (σ 0 * pairSlide * (σ 0)⁻¹) * (σ 1)⁻¹ := by rw [pairSlide]; group
      _ = _ := by rw [σ₀_conj_pairSlide]; group
  rw [h₁, h₂] at h
  rw [h, inv_mul_cancel_right]

/-- The kinks form a subgroup normalised by the first two generators. -/
theorem conj_mem_kinkGroup {g : BraidGroup 4}
    (hg : g = σ 0 ∨ g = (σ 0)⁻¹ ∨ g = σ 1 ∨ g = (σ 1)⁻¹) {k : BraidGroup 4}
    (hk : k ∈ kinkGroup) : g * k * g⁻¹ ∈ kinkGroup := by
  have ha : pairKink ∈ kinkGroup := Subgroup.subset_closure (Or.inl rfl)
  have hb : pairSlide ∈ kinkGroup := Subgroup.subset_closure (Or.inr rfl)
  suffices h : g * pairKink * g⁻¹ ∈ kinkGroup ∧ g * pairSlide * g⁻¹ ∈ kinkGroup by
    have : kinkGroup.map (MulAut.conj g).toMonoidHom ≤ kinkGroup := by
      rw [kinkGroup, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨x, (rfl | rfl), rfl⟩
      exacts [h.1, h.2]
    exact this ⟨k, hk, rfl⟩
  rcases hg with rfl | rfl | rfl | rfl
  · rw [σ₀_conj_pairKink, σ₀_conj_pairSlide]
    exact ⟨ha, mul_mem hb (inv_mem ha)⟩
  · have e₁ : (σ 0)⁻¹ * pairKink * (σ 0)⁻¹⁻¹ = pairKink := by
      nth_rw 1 [← σ₀_conj_pairKink]; group
    have e₂ : (σ 0)⁻¹ * pairSlide * (σ 0)⁻¹⁻¹ = pairSlide * pairKink := by
      calc _ = (σ 0)⁻¹ * (pairSlide * pairKink⁻¹) * (σ 0)⁻¹⁻¹ *
            ((σ 0)⁻¹ * pairKink * (σ 0)⁻¹⁻¹) := by group
        _ = _ := by rw [e₁, ← σ₀_conj_pairSlide]; group
    rw [e₁, e₂]
    exact ⟨ha, mul_mem hb ha⟩
  · rw [σ₁_conj_pairSlide]
    exact ⟨hb, mul_mem (mul_mem hb (inv_mem ha)) hb⟩
  · have e₁ : (σ 1)⁻¹ * pairSlide * (σ 1)⁻¹⁻¹ = pairKink := by rw [pairSlide]; group
    have e₂ : (σ 1)⁻¹ * pairKink * (σ 1)⁻¹⁻¹ = pairKink * pairSlide⁻¹ * pairKink := by
      have h : (σ 1)⁻¹ * (σ 1 * pairSlide * (σ 1)⁻¹) * (σ 1)⁻¹⁻¹ = pairSlide := by group
      rw [σ₁_conj_pairSlide] at h
      have h' : ((σ 1)⁻¹ * pairSlide * (σ 1)⁻¹⁻¹) * ((σ 1)⁻¹ * pairKink * (σ 1)⁻¹⁻¹)⁻¹ *
          ((σ 1)⁻¹ * pairSlide * (σ 1)⁻¹⁻¹) = pairSlide := by
        conv_rhs => rw [← h]
        group
      rw [e₁] at h'
      rw [← h']
      group
    rw [e₁, e₂]
    exact ⟨mul_mem (mul_mem ha (inv_mem hb)) ha, ha⟩

/-- A braid of four strands is a word on the first three positions and an element of the subgroup
of the kinks. -/
theorem exists_eq_ofWord_mul (β : BraidGroup 4) : ∃ w : BraidWord 4, (∀ x ∈ w, x.1 ≠ 2) ∧
    ∃ k ∈ kinkGroup, β = ofWord w * k := by
  have ha : pairKink ∈ kinkGroup := Subgroup.subset_closure (Or.inl rfl)
  have conj : ∀ (w : BraidWord 4), (∀ x ∈ w, x.1 ≠ 2) → ∀ k ∈ kinkGroup,
      (ofWord w)⁻¹ * k * ofWord w ∈ kinkGroup := by
    intro w
    induction w with
    | nil => intro _ k hk; simpa [ofWord] using hk
    | cons x w ih =>
      intro hw k hk
      have hg : (cond x.2 (σ x.1) (σ x.1)⁻¹)⁻¹ = σ 0 ∨ (cond x.2 (σ x.1) (σ x.1)⁻¹)⁻¹ = (σ 0)⁻¹ ∨
          (cond x.2 (σ x.1) (σ x.1)⁻¹)⁻¹ = σ 1 ∨
          (cond x.2 (σ x.1) (σ x.1)⁻¹)⁻¹ = (σ 1 : BraidGroup 4)⁻¹ := by
        obtain ⟨i, o⟩ := x
        have hi : i = 0 ∨ i = 1 := by
          have h2 : i ≠ 2 := hw (i, o) (List.mem_cons_self ..)
          clear hw
          revert h2 i
          decide
        rcases hi with rfl | rfl <;> cases o <;> simp
      have := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) _ (conj_mem_kinkGroup hg hk)
      rw [ofWord_cons]
      convert this using 1
      group
  induction β using BraidGroup.induction_on with
  | one => exact ⟨[], by simp, 1, one_mem _, by simp [ofWord]⟩
  | σ_mul i β ih =>
    obtain ⟨w, hw, k, hk, rfl⟩ := ih
    by_cases hi : i = 2
    · subst hi
      refine ⟨(0, true) :: w, ?_, ((ofWord w)⁻¹ * pairKink⁻¹ * ofWord w) * k,
        mul_mem (conj w hw _ (inv_mem ha)) hk, ?_⟩
      · simpa using hw
      · simp only [ofWord_cons, cond_true, pairKink, mul_inv_rev, inv_inv]
        rw [(commute_σ (i := 2) (j := 0) (Or.inr (by decide))).inv_right.eq]
        group
    · exact ⟨(i, true) :: w, by simpa [hi] using hw, k, hk,
        by simp [ofWord, mul_assoc]⟩
  | inv_σ_mul i β ih =>
    obtain ⟨w, hw, k, hk, rfl⟩ := ih
    by_cases hi : i = 2
    · subst hi
      refine ⟨(0, false) :: w, ?_, ((ofWord w)⁻¹ * pairKink * ofWord w) * k,
        mul_mem (conj w hw _ ha) hk, ?_⟩
      · simpa using hw
      · simp only [ofWord_cons, cond_false, pairKink]
        group
    · exact ⟨(i, false) :: w, by simpa [hi] using hw, k, hk,
        by simp [ofWord, mul_assoc]⟩

/-- Every plat of four strands is the plat of a word on the first three positions with the
minima side by side. -/
theorem exists_isPlatOf_ne_two {β : BraidGroup 4} {h : Bool} (hK : IsPlatOf K β h) :
    ∃ w : BraidWord 4, (∀ x ∈ w, x.1 ≠ 2) ∧ IsPlatOf K (ofWord w) false := by
  obtain ⟨δ, hδ⟩ : ∃ δ, IsPlatOf K δ false := by
    cases h
    · exact ⟨β, hK⟩
    · exact ⟨β * (σ 0)⁻¹ * (σ 1)⁻¹, (platBottomEquiv_swap_nested true K (β * (σ 0)⁻¹)).1
        (by simpa using hK)⟩
  obtain ⟨w, hw, k, hk, rfl⟩ := exists_eq_ofWord_mul δ
  exact ⟨w, hw, (kinkGroup_le_sideStabiliser hk K (ofWord w)).1 hδ⟩

end Canon.BridgePlat
