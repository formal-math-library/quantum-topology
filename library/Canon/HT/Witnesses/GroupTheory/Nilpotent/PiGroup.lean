import Canon.GroupTheory.Nilpotent.PiGroup
import Canon.GroupTheory.Nilpotent.PiGroup.Sanity

namespace HT.Witnesses.GroupTheory.Nilpotent.PiGroup

open PiGroupSanity

/-- `π = ℤ` acts on `ℤ/2 × ℤ/2` through the coordinate swap. -/
instance swapAction : MulDistribMulAction (Multiplicative ℤ) V4 :=
  MulDistribMulAction.compHom V4 (zpowersHom (MulAut V4) swapV4)

/-- Every `σ ∈ π = ℤ` acts on `ℤ/2 × ℤ/2` either trivially or by the swap. -/
theorem smul_cases (σ : Multiplicative ℤ) (g : V4) : σ • g = g ∨ σ • g = swapV4 g := by
  have h : σ • g = (swapV4 ^ (Multiplicative.toAdd σ % ((2 : ℕ) : ℤ))) g := by
    rw [← zpow_eq_zpow_emod' _ swapV4_sq]
    rfl
  rw [h]
  rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd σ) with h2 | h2
  · left
    simp [h2]
  · right
    simp [h2]

/-- `π = ℤ` acting on the Klein four-group `ℤ/2 × ℤ/2` by the coordinate swap: the series
`ℤ/2 × ℤ/2 ⊇ Δ ⊇ 1` (`Δ` the diagonal) is an Ab-central π-series of length `2`. Both quotients
are `ℤ/2` (via the sum map and the first coordinate), and the swap acts trivially on each
although not on the group.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Localisations and completions of nilpotent G-spaces, Definitions 3.36–3.37 (ambient
group trivial); Ronan, Nilpotent Groups, Spaces and G-Spaces (PhD thesis, Warwick 2023), Definition
2.3.2. -/
theorem kleinSwap :
    Subgroup.IsACentralSeries allAb (Multiplicative ℤ) v4Series 2 where
  zero_eq_top := rfl
  length_eq_bot := rfl
  succ_le j hj := by
    match j, hj with
    | 0, _ => exact le_top
    | 1, _ => exact bot_le
  commutator_mem j _ g _ x := by
    rw [mul_comm g x, mul_inv_cancel_right, mul_inv_cancel]
    exact one_mem _
  smul_mem j hj σ g hg := by
    match j, hj with
    | 0, _ => exact Subgroup.mem_top _
    | 1, _ =>
      rcases smul_cases σ g with h | h <;> rw [h]
      · exact hg
      · rwa [swapV4_of_mem_diag hg]
    | 2, _ => rw [(Subgroup.mem_bot.mp hg), smul_one]; exact one_mem _
  smul_mul_inv_mem j hj σ g hg := by
    match j, hj with
    | 0, _ =>
      rcases smul_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · obtain ⟨a, b⟩ := g
        change b + -a = a + -b
        exact (by decide : ∀ a b : ZMod 2, b + -a = a + -b) a b
    | 1, _ =>
      rcases smul_cases σ g with h | h <;> rw [h]
      · rw [mul_inv_cancel]; exact one_mem _
      · rw [swapV4_of_mem_diag hg, mul_inv_cancel]; exact one_mem _
  quotient_mem j hj := by
    match j, hj with
    | 0, _ =>
      refine ⟨C2, inferInstance, sumV4.comp (⊤ : Subgroup V4).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, 0), Subgroup.mem_top _⟩, ?_⟩, ?_⟩
      · change Multiplicative.toAdd c + 0 = Multiplicative.toAdd c
        rw [add_zero]
      · ext ⟨⟨a, b⟩, _⟩
        rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
        change a + b = 0 ↔ a = b
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) a b
    | 1, _ =>
      refine ⟨C2, inferInstance, fstV4.comp (v4Series 1).subtype, trivial,
        fun c => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd c, Multiplicative.toAdd c), rfl⟩,
          rfl⟩, ?_⟩
      ext ⟨⟨a, b⟩, hab⟩
      change a = b at hab
      subst hab
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      change a = 0 ↔ Multiplicative.ofAdd (a, a) ∈ (⊥ : Subgroup V4)
      rw [Subgroup.mem_bot]
      exact (by decide : ∀ a : ZMod 2, a = 0 ↔ Multiplicative.ofAdd (a, a) = (1 : V4)) a

end HT.Witnesses.GroupTheory.Nilpotent.PiGroup

