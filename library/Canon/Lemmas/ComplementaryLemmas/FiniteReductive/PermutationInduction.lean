import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig

/-!
# Harish-Chandra induction of the trivial character

The trivial character of the Levi subgroup is induced to the permutation character of the finite
group on the cosets of the parabolic subgroup.
-/

noncomputable section

open MulAction

namespace ComplementaryLemmas

variable {Γ Ω : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Ω] [IsPretransitive Γ Ω] (ω : Ω)

omit [Fintype Γ] in
/-- The number of elements `x` for which `x ω` is fixed by `g`. -/
theorem card_smul_fixed [Finite Ω] (g : Γ) :
    Nat.card {x : Γ // x⁻¹ * g * x ∈ stabilizer Γ ω} =
      Nat.card (stabilizer Γ ω) * Nat.card (fixedBy Ω g) := by
  choose s hs using exists_smul_eq Γ ω
  have h : ∀ x : Γ, x⁻¹ * g * x ∈ stabilizer Γ ω ↔ x • ω ∈ fixedBy Ω g := fun x => by
    rw [mem_stabilizer_iff, mem_fixedBy, mul_smul, mul_smul, inv_smul_eq_iff]
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun x := ⟨⟨(s (x.1 • ω))⁻¹ * x, ?_⟩, x.1 • ω, (h _).1 x.2⟩
      invFun p := ⟨s p.2 * p.1, (h _).2 ?_⟩
      left_inv x := ?_
      right_inv p := ?_ }
  · rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hs]
  · rw [mul_smul, p.1.2, hs]
    exact p.2.2
  · exact Subtype.ext (mul_inv_cancel_left _ _)
  · have hp : (s p.2 * p.1) • ω = p.2 := by rw [mul_smul, p.1.2, hs]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hp)
    simp only [hp, inv_mul_cancel_left]

/-- Harish-Chandra induction of the trivial character counts the fixed points, when the stabiliser
of a point is the semidirect product of `U` and `L`. -/
theorem harishChandraInduction_one [Finite Ω] (K : Type*) [Field K] [CharZero K] {U L : Subgroup Γ}
    (hU : U ≤ stabilizer Γ ω) (hL : L ≤ stabilizer Γ ω)
    (hUL : ∀ s ∈ stabilizer Γ ω, ∃! l : L, s * (l : Γ)⁻¹ ∈ U) (g : Γ) :
    harishChandraInduction K U L (fun _ => 1) g = Nat.card (fixedBy Ω g) := by
  classical
  -- each element `s` of the stabiliser is counted once
  have hcount : ∀ s : Γ → Γ, ∑ l : L, Nat.card {x : Γ // s x * (l : Γ)⁻¹ ∈ U} =
      Nat.card {x : Γ // s x ∈ stabilizer Γ ω} := fun s => by
    rw [← Nat.card_sigma]
    refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨p.2.1, ?_⟩) ⟨?_, ?_⟩)
    · have h := mul_mem (hU p.2.2) (hL p.1.2)
      rwa [inv_mul_cancel_right] at h
    · rintro ⟨l, x, hx⟩ ⟨m, y, hy⟩ h
      obtain rfl : x = y := congrArg Subtype.val h
      have h' := mul_mem (hU hx) (hL l.2)
      rw [inv_mul_cancel_right] at h'
      obtain rfl := (hUL _ h').unique hx hy
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨l, hl, -⟩ := hUL _ hx
      exact ⟨⟨l, x, hl⟩, rfl⟩
  have hS : Nat.card L * Nat.card U = Nat.card (stabilizer Γ ω) := by
    have h : ∀ l : L, Nat.card {x : Γ // id x * (l : Γ)⁻¹ ∈ U} = Nat.card U := fun l =>
      Nat.card_congr ((Equiv.mulRight (l : Γ)⁻¹).subtypeEquiv fun x => Iff.rfl)
    refine Eq.trans ?_ (hcount id)
    simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have h := card_smul_fixed ω g
  rw [← hcount fun x => x⁻¹ * g * x, ← hS] at h
  have hL0 : (Nat.card L : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hU0 : (Nat.card U : K) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h' := congrArg (Nat.cast : ℕ → K) h
  push_cast at h'
  show (Fintype.card L : K)⁻¹ * ∑ l : L, harishChandraCharacter K U L (g, l⁻¹) * 1 = _
  simp only [harishChandraCharacter, mul_one, ← Finset.mul_sum, InvMemClass.coe_inv]
  rw [h', ← Nat.card_eq_fintype_card, ← mul_assoc, ← mul_inv,
    inv_mul_cancel_left₀ (mul_ne_zero hL0 hU0)]

end ComplementaryLemmas
