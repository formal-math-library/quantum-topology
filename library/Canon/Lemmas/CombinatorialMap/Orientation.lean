import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Group

/-!
# Orientations of a four-valent code and alternating colourings

Let `α` and `ω` be fixed-point-free involutions of a finite type `D` of darts: `α d` is the other
end of the edge at `d`, and `ω d` is the dart opposite to `d` at its crossing.  Walking along a
strand is the permutation `ω * α`.

* `CombinatorialMapB.card_antiinvariant`: for a fixed-point-free involution `j` of a finite type `Q`
  there are `2 ^ (card Q / 2)` functions `f : Q → Bool` with `f (j q) = !f q`.
* `CombinatorialMapB.not_sameCycle_apply`: a dart and the other end of its edge lie on different
  cycles of `ω * α` (a strand is never walked in both directions by one cycle).
* `CombinatorialMapB.card_orientations`: the functions `o : D → Bool` with `o (α d) = !o d` and
  `o (ω d) = !o d` (the orientations: `o d` says that the strand leaves the crossing at `d`) number
  `2 ^ (z / 2)`, where `z` is the number of cycles of `ω * α`.
* `CombinatorialMapB.card_alternating`: given a checkerboard function `χ` with `χ (α d) = !χ d` and
  `χ (ω d) = χ d`, the functions `κ` with `κ (α d) = κ d` and `κ (ω d) = !κ d` (colourings of the
  edges that alternate along every strand at every crossing) are as many as the orientations.
-/

namespace CombinatorialMapB

/-- For a fixed-point-free involution `j` of a finite type `Q`, the functions `f : Q → Bool` with
`f (j q) = !f q` number `2 ^ (card Q / 2)`. -/
theorem card_antiinvariant {Q : Type*} [Fintype Q] [DecidableEq Q] (j : Q → Q)
    (hj : ∀ q, j (j q) = q) (hj' : ∀ q, j q ≠ q) :
    Fintype.card {f : Q → Bool // ∀ q, f (j q) = !f q} = 2 ^ (Fintype.card Q / 2) := by
  classical
  let _ : LinearOrder Q := LinearOrder.lift' (Fintype.equivFin Q) (Fintype.equivFin Q).injective
  have hlt : ∀ q, ¬ q < j q → j q < j (j q) := by
    intro q hq
    rw [hj]
    exact lt_of_le_of_ne (not_lt.1 hq) (hj' q)
  have hlt' : ∀ q, q < j q → ¬ j q < j (j q) := by
    intro q hq
    rw [hj]
    exact not_lt.2 hq.le
  -- the functions in question are determined by their values on the darts `q < j q`
  let e : {f : Q → Bool // ∀ q, f (j q) = !f q} ≃ ({q : Q // q < j q} → Bool) :=
    { toFun := fun f s => f.1 s.1
      invFun := fun h => ⟨fun q => if hq : q < j q then h ⟨q, hq⟩ else !h ⟨j q, hlt q hq⟩, by
        intro q
        by_cases hq : q < j q
        · have h1 : ¬ j q < j (j q) := hlt' q hq
          have h2 : (⟨j (j q), hlt (j q) h1⟩ : {q : Q // q < j q}) = ⟨q, hq⟩ :=
            Subtype.ext (hj q)
          simp only [dif_pos hq, dif_neg h1, h2]
        · have h1 : j q < j (j q) := hlt q hq
          simp only [dif_neg hq, dif_pos h1, Bool.not_not]⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext q
        by_cases hq : q < j q
        · simp only [dif_pos hq]
        · simp only [dif_neg hq, f.2 q, Bool.not_not]
      right_inv := by
        intro h
        funext s
        simp only [dif_pos s.2] }
  -- these darts are half of all darts
  have hhalf : Fintype.card Q = 2 * Fintype.card {q : Q // q < j q} := by
    have e2 : {q : Q // q < j q} ≃ {q : Q // ¬ q < j q} :=
      { toFun := fun s => ⟨j s.1, hlt' s.1 s.2⟩
        invFun := fun s => ⟨j s.1, hlt s.1 s.2⟩
        left_inv := fun s => Subtype.ext (hj s.1)
        right_inv := fun s => Subtype.ext (hj s.1) }
    have h1 := Fintype.card_subtype_compl (fun q : Q => q < j q)
    have h2 := Fintype.card_congr e2
    have h3 := Fintype.card_subtype_le (fun q : Q => q < j q)
    omega
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hhalf]
  congr 1
  omega

variable {D : Type*}

/-- Conjugation by the edge involution inverts the strand permutation `ω * α`. -/
theorem conj_strand (α ω : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hω : ∀ d, ω (ω d) = d) :
    α * (ω * α) * α⁻¹ = (ω * α)⁻¹ := by
  have h1 : α⁻¹ = α := by
    rw [inv_eq_iff_mul_eq_one]
    ext d
    exact hα d
  have h2 : ω⁻¹ = ω := by
    rw [inv_eq_iff_mul_eq_one]
    ext d
    exact hω d
  rw [mul_inv_rev, h1, h2]
  ext d
  simp only [Equiv.Perm.mul_apply, hα]

/-- The edge involution intertwines a power of the strand permutation with the inverse power. -/
theorem apply_zpow_strand (α ω : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hω : ∀ d, ω (ω d) = d)
    (i : ℤ) (d : D) : α (((ω * α) ^ i) d) = ((ω * α) ^ (-i)) (α d) := by
  have h1 : α * (ω * α) ^ i * α⁻¹ = (ω * α) ^ (-i) := by
    rw [← conj_zpow, conj_strand α ω hα hω, inv_zpow, zpow_neg]
  have h2 : α * (ω * α) ^ i = (ω * α) ^ (-i) * α := by
    rw [← h1]
    group
  have := congrArg (fun p : Equiv.Perm D => p d) h2
  simpa only [Equiv.Perm.mul_apply] using this

/-- A dart and the other end of its edge lie on different cycles of the strand permutation
`ω * α`, when `α` and `ω` are fixed-point-free involutions. -/
theorem not_sameCycle_apply (α ω : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hω : ∀ d, ω (ω d) = d) (hω' : ∀ d, ω d ≠ d) (d : D) : ¬ (ω * α).SameCycle d (α d) := by
  rintro ⟨i, hi⟩
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' i
  · -- an even power: the edge involution fixes the dart half way
    have h1 : ((ω * α) ^ k) d = ((ω * α) ^ (-k)) (α d) := by
      rw [← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    rw [← apply_zpow_strand α ω hα hω] at h1
    exact hα' _ h1.symm
  · -- an odd power: the opposite-dart involution fixes a dart
    have h1 : ((ω * α) ^ (1 + k)) d = ((ω * α) ^ (-k)) (α d) := by
      rw [← hi, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      ring
    rw [← apply_zpow_strand α ω hα hω, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply] at h1
    exact hω' _ h1

/-- A function that is invariant under a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {β : Type*} {θ : Equiv.Perm D} {o : D → β} (ho : ∀ d, o (θ d) = o d)
    {x y : D} (h : θ.SameCycle x y) : o x = o y := by
  obtain ⟨i, rfl⟩ := h
  have key : ∀ n : ℕ, ∀ d, o ((θ ^ n) d) = o d := by
    intro n
    induction n with
    | zero => intro d; rfl
    | succ n ih =>
      intro d
      rw [pow_succ, Equiv.Perm.mul_apply, ih, ho]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · rw [zpow_natCast, key]
  · have := key n ((θ ^ (-(n : ℤ))) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply] at this
    exact this

section Count

variable [Fintype D] [DecidableEq D]

/-- **Orientations.** For fixed-point-free involutions `α` (other end of the edge) and `ω`
(opposite dart at the crossing) of a finite type of darts, the functions `o : D → Bool` with
`o (α d) = !o d` and `o (ω d) = !o d` number `2 ^ (z / 2)`, where `z` is the number of cycles of
the strand permutation `ω * α`. -/
theorem card_orientations (α ω : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hω : ∀ d, ω (ω d) = d) (hω' : ∀ d, ω d ≠ d) :
    Fintype.card {o : D → Bool // (∀ d, o (α d) = !o d) ∧ ∀ d, o (ω d) = !o d} =
      2 ^ (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (ω * α))) / 2) := by
  classical
  let θ : Equiv.Perm D := ω * α
  let Q := Quotient (Equiv.Perm.SameCycle.setoid θ)
  have : Fintype Q := Fintype.ofFinite Q
  -- the edge involution acts on the cycles of the strand permutation
  have hmap : ∀ x y : D, θ.SameCycle x y → θ.SameCycle (α x) (α y) := by
    rintro x y ⟨i, rfl⟩
    exact ⟨-i, (apply_zpow_strand α ω hα hω i x).symm⟩
  let j : Q → Q := Quotient.map' (s₁ := Equiv.Perm.SameCycle.setoid θ)
    (s₂ := Equiv.Perm.SameCycle.setoid θ) α hmap
  have hj : ∀ q, j (j q) = q := by
    intro q
    induction q using Quotient.inductionOn' with
    | h d =>
      change (Quotient.mk'' (α (α d)) : Q) = Quotient.mk'' d
      rw [hα]
  have hj' : ∀ q, j q ≠ q := by
    intro q
    induction q using Quotient.inductionOn' with
    | h d =>
      intro h
      have h1 : θ.SameCycle (α d) d := Quotient.exact' h
      exact not_sameCycle_apply α ω hα hα' hω hω' d h1.symm
  -- an orientation is constant on the cycles of the strand permutation
  have hconst : ∀ o : D → Bool, (∀ d, o (α d) = !o d) → (∀ d, o (ω d) = !o d) →
      ∀ a b : D, θ.SameCycle a b → o a = o b := by
    intro o h1 h2 a b hab
    refine eq_of_sameCycle (θ := θ) ?_ hab
    intro d
    change o (ω (α d)) = o d
    rw [h2, h1, Bool.not_not]
  -- the opposite dart lies on the cycle of the other end of the edge
  have hopp : ∀ d, (Quotient.mk'' (ω d) : Q) = Quotient.mk'' (α d) := by
    intro d
    apply Quotient.sound'
    refine ⟨-1, ?_⟩
    rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq]
    change ω d = ω (α (α d))
    rw [hα]
  -- orientations are the functions on cycles that the action of the edge involution negates
  let toFun : {o : D → Bool // (∀ d, o (α d) = !o d) ∧ ∀ d, o (ω d) = !o d} →
      {f : Q → Bool // ∀ q, f (j q) = !f q} := fun o =>
    ⟨fun q => Quotient.liftOn' q o.1 (hconst o.1 o.2.1 o.2.2), by
      intro q
      induction q using Quotient.inductionOn' with
      | h d => exact o.2.1 d⟩
  let invFun : {f : Q → Bool // ∀ q, f (j q) = !f q} →
      {o : D → Bool // (∀ d, o (α d) = !o d) ∧ ∀ d, o (ω d) = !o d} := fun f =>
    ⟨fun d => f.1 (Quotient.mk'' d), fun d => f.2 (Quotient.mk'' d), fun d => by
      change f.1 (Quotient.mk'' (ω d)) = !f.1 (Quotient.mk'' d)
      rw [hopp d]
      exact f.2 (Quotient.mk'' d)⟩
  let e : {o : D → Bool // (∀ d, o (α d) = !o d) ∧ ∀ d, o (ω d) = !o d} ≃
      {f : Q → Bool // ∀ q, f (j q) = !f q} :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun o => Subtype.ext (funext fun d => rfl)
      right_inv := fun f => Subtype.ext (funext fun q => by
        induction q using Quotient.inductionOn' with
        | h d => rfl) }
  rw [Fintype.card_congr e, card_antiinvariant j hj hj', Nat.card_eq_fintype_card]

/-- **Alternating colourings.** Let `χ` be a checkerboard function: `χ (α d) = !χ d` and
`χ (ω d) = χ d`.  Then the functions `κ : D → Bool` with `κ (α d) = κ d` and `κ (ω d) = !κ d`
(two-colourings of the edges that change colour along each strand at each crossing) number
`2 ^ (z / 2)`, where `z` is the number of cycles of the strand permutation `ω * α`: adding `χ`
turns them into the orientations. -/
theorem card_alternating (α ω : Equiv.Perm D) (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d)
    (hω : ∀ d, ω (ω d) = d) (hω' : ∀ d, ω d ≠ d) (χ : D → Bool) (hχα : ∀ d, χ (α d) = !χ d)
    (hχω : ∀ d, χ (ω d) = χ d) :
    Fintype.card {κ : D → Bool // (∀ d, κ (α d) = κ d) ∧ ∀ d, κ (ω d) = !κ d} =
      2 ^ (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (ω * α))) / 2) := by
  rw [← card_orientations α ω hα hα' hω hω']
  refine Fintype.card_congr
    { toFun := fun κ => ⟨fun d => xor (κ.1 d) (χ d), ?_, ?_⟩
      invFun := fun o => ⟨fun d => xor (o.1 d) (χ d), ?_, ?_⟩
      left_inv := fun κ => Subtype.ext (funext fun d => by simp)
      right_inv := fun o => Subtype.ext (funext fun d => by simp) }
  · intro d
    simp only [κ.2.1, hχα]
    cases κ.1 d <;> cases χ d <;> rfl
  · intro d
    simp only [κ.2.2, hχω]
    cases κ.1 d <;> cases χ d <;> rfl
  · intro d
    simp only [o.2.1, hχα]
    cases o.1 d <;> cases χ d <;> rfl
  · intro d
    simp only [o.2.2, hχω]
    cases o.1 d <;> cases χ d <;> rfl

end Count

end CombinatorialMapB
