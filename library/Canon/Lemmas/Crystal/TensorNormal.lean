/-
The tensor product of two normal crystals is normal.
-/
import Canon.Crystal.Tensor

/-!
# Normality of tensor products of crystals

* `AbstractCrystal.isUpperNormal_of_e_eq_none`, `AbstractCrystal.isLowerNormal_of_f_eq_none`:
  a crystal is upper (lower) normal as soon as `ε_i` (`φ_i`) is nowhere negative and vanishes
  where `ẽ_i` (`f̃_i`) does.
* `AbstractCrystal.tensor_isNormal`: the tensor product of two normal crystals is normal.
-/

namespace AbstractCrystal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B B₁ B₂ : Type*}

/-- A crystal in which every `ε_i(b)` is at least `0`, and is `0` when `ẽ_i b = 0`, is upper
normal. -/
theorem isUpperNormal_of_e_eq_none (C : AbstractCrystal α h B) (h0 : ∀ i b, 0 ≤ C.ε i b)
    (hn : ∀ i b, C.e i b = none → C.ε i b = 0) : C.IsUpperNormal := by
  refine isUpperNormal_of_exists_nat C fun i b => ?_
  have key : ∀ (N : ℕ) (b : B), C.ε i b = ((N : ℤ) : WithBot ℤ) →
      C.eIter i N b ≠ none ∧ C.eIter i (N + 1) b = none := by
    intro N
    induction N with
    | zero =>
      intro b hb
      refine ⟨by simp, ?_⟩
      rw [zero_add, eIter_one]
      by_contra hne
      obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hne
      have h1 := C.ε_of_e i b b' hb'
      have h2 := h0 i b'
      rw [hb] at h1
      revert h1 h2
      generalize C.ε i b' = x
      intro h1 h2
      induction x using WithBot.recBotCoe with
      | bot => simp at h2
      | coe x => norm_cast at h1 h2; omega
    | succ N ih =>
      intro b hb
      cases he : C.e i b with
      | none =>
        rw [hn i b he] at hb
        norm_cast at hb
      | some b' =>
        have h1 := C.ε_of_e i b b' he
        have h2 : C.ε i b' = ((N : ℤ) : WithBot ℤ) := by
          rw [hb] at h1
          revert h1
          generalize C.ε i b' = x
          intro h1
          induction x using WithBot.recBotCoe with
          | bot => exact absurd h1 (by rw [WithBot.bot_add]; exact WithBot.bot_ne_coe)
          | coe x => norm_cast at h1 ⊢; push_cast at h1; omega
        obtain ⟨h3, h4⟩ := ih b' h2
        rw [eIter_succ', eIter_succ', he, Option.bind_some, Option.bind_some]
        exact ⟨h3, h4⟩
  have hN : ∃ N : ℕ, C.ε i b = ((N : ℤ) : WithBot ℤ) := by
    have h2 := h0 i b
    revert h2
    generalize C.ε i b = x
    intro h2
    induction x using WithBot.recBotCoe with
    | bot => simp at h2
    | coe x =>
      norm_cast at h2
      exact ⟨x.toNat, by rw [Int.toNat_of_nonneg h2]⟩
  obtain ⟨N, hN⟩ := hN
  exact ⟨N, hN, key N b hN⟩

/-- A crystal in which every `φ_i(b)` is at least `0`, and is `0` when `f̃_i b = 0`, is lower
normal. -/
theorem isLowerNormal_of_f_eq_none (C : AbstractCrystal α h B) (h0 : ∀ i b, 0 ≤ C.φ i b)
    (hn : ∀ i b, C.f i b = none → C.φ i b = 0) : C.IsLowerNormal := by
  refine isLowerNormal_of_exists_nat C fun i b => ?_
  have key : ∀ (N : ℕ) (b : B), C.φ i b = ((N : ℤ) : WithBot ℤ) →
      C.fIter i N b ≠ none ∧ C.fIter i (N + 1) b = none := by
    intro N
    induction N with
    | zero =>
      intro b hb
      refine ⟨by simp, ?_⟩
      rw [zero_add, fIter_one]
      by_contra hne
      obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists'.1 hne
      have h1 := C.φ_of_f i b b' hb'
      have h2 := h0 i b'
      rw [hb] at h1
      revert h1 h2
      generalize C.φ i b' = x
      intro h1 h2
      induction x using WithBot.recBotCoe with
      | bot => simp at h2
      | coe x => norm_cast at h1 h2; omega
    | succ N ih =>
      intro b hb
      cases hf : C.f i b with
      | none =>
        rw [hn i b hf] at hb
        norm_cast at hb
      | some b' =>
        have h1 := C.φ_of_f i b b' hf
        have h2 : C.φ i b' = ((N : ℤ) : WithBot ℤ) := by
          rw [hb] at h1
          revert h1
          generalize C.φ i b' = x
          intro h1
          induction x using WithBot.recBotCoe with
          | bot => exact absurd h1 (by rw [WithBot.bot_add]; exact WithBot.bot_ne_coe)
          | coe x => norm_cast at h1 ⊢; push_cast at h1; omega
        obtain ⟨h3, h4⟩ := ih b' h2
        rw [fIter_succ', fIter_succ', hf, Option.bind_some, Option.bind_some]
        exact ⟨h3, h4⟩
  have hN : ∃ N : ℕ, C.φ i b = ((N : ℤ) : WithBot ℤ) := by
    have h2 := h0 i b
    revert h2
    generalize C.φ i b = x
    intro h2
    induction x using WithBot.recBotCoe with
    | bot => simp at h2
    | coe x =>
      norm_cast at h2
      exact ⟨x.toNat, by rw [Int.toNat_of_nonneg h2]⟩
  obtain ⟨N, hN⟩ := hN
  exact ⟨N, hN, key N b hN⟩

variable {C₁ : AbstractCrystal α h B₁} {C₂ : AbstractCrystal α h B₂}

/-- The tensor product of a normal crystal and an upper normal crystal is upper normal. -/
theorem tensor_isUpperNormal (hC₁ : C₁.IsNormal) (hC₂ : C₂.IsUpperNormal) :
    (C₁.tensor C₂).IsUpperNormal := by
  refine isUpperNormal_of_e_eq_none _ (fun i b => ?_) fun i b hb => ?_
  · exact le_trans (hC₁.1.zero_le_ε i b.1) (le_max_left _ _)
  · change (if C₂.ε i b.2 ≤ C₁.φ i b.1 then (C₁.e i b.1).map fun c => (c, b.2)
      else (C₂.e i b.2).map fun c => (b.1, c)) = none at hb
    change max (C₁.ε i b.1) (C₂.ε i b.2 + ((-h i (C₁.wt b.1) : ℤ) : WithBot ℤ)) = 0
    split_ifs at hb with hle
    · have h1 : C₁.e i b.1 = none := by
        cases hc : C₁.e i b.1 with
        | none => rfl
        | some c => rw [hc] at hb; exact absurd hb (by simp)
      have h2 := (hC₁.1.e_eq_none_iff i b.1).1 h1
      have h3 := C₁.φ_eq_ε_add i b.1
      rw [h2] at h3 ⊢
      rw [h3] at hle
      have h4 := hC₂.zero_le_ε i b.2
      revert hle h4
      generalize C₂.ε i b.2 = y, h i (C₁.wt b.1) = k
      intro hle h4
      induction y using WithBot.recBotCoe with
      | bot => simp at h4
      | coe y =>
        norm_cast at hle h4 ⊢
        rw [max_eq_left (by omega)]
    · have h1 : C₂.e i b.2 = none := by
        cases hc : C₂.e i b.2 with
        | none => rfl
        | some c => rw [hc] at hb; exact absurd hb (by simp)
      rw [(hC₂.e_eq_none_iff i b.2).1 h1] at hle
      exact absurd (hC₁.2.zero_le_φ i b.1) hle

/-- The tensor product of a lower normal crystal and a normal crystal is lower normal. -/
theorem tensor_isLowerNormal (hC₁ : C₁.IsLowerNormal) (hC₂ : C₂.IsNormal) :
    (C₁.tensor C₂).IsLowerNormal := by
  refine isLowerNormal_of_f_eq_none _ (fun i b => ?_) fun i b hb => ?_
  · exact le_trans (hC₂.2.zero_le_φ i b.2) (le_max_left _ _)
  · change (if C₂.ε i b.2 < C₁.φ i b.1 then (C₁.f i b.1).map fun c => (c, b.2)
      else (C₂.f i b.2).map fun c => (b.1, c)) = none at hb
    change max (C₂.φ i b.2) (C₁.φ i b.1 + ((h i (C₂.wt b.2) : ℤ) : WithBot ℤ)) = 0
    split_ifs at hb with hlt
    · have h1 : C₁.f i b.1 = none := by
        cases hc : C₁.f i b.1 with
        | none => rfl
        | some c => rw [hc] at hb; exact absurd hb (by simp)
      rw [(hC₁.f_eq_none_iff i b.1).1 h1] at hlt
      exact absurd (hC₂.1.zero_le_ε i b.2) (not_le.2 hlt)
    · have h1 : C₂.f i b.2 = none := by
        cases hc : C₂.f i b.2 with
        | none => rfl
        | some c => rw [hc] at hb; exact absurd hb (by simp)
      have h2 := (hC₂.2.f_eq_none_iff i b.2).1 h1
      have h3 := C₂.φ_eq_ε_add i b.2
      rw [h2] at h3 ⊢
      have h4 := hC₁.zero_le_φ i b.1
      have h5 := hC₂.1.zero_le_ε i b.2
      revert hlt h3 h4 h5
      generalize C₂.ε i b.2 = y, C₁.φ i b.1 = x, h i (C₂.wt b.2) = k
      intro hlt h3 h4 h5
      induction y using WithBot.recBotCoe with
      | bot => simp at h5
      | coe y =>
        induction x using WithBot.recBotCoe with
        | bot => simp at h4
        | coe x =>
          norm_cast at hlt h3 h4 h5 ⊢
          rw [max_eq_left (by omega)]

/-- The tensor product of two normal crystals is normal. -/
theorem tensor_isNormal (hC₁ : C₁.IsNormal) (hC₂ : C₂.IsNormal) : (C₁.tensor C₂).IsNormal :=
  ⟨tensor_isUpperNormal hC₁ hC₂.1, tensor_isLowerNormal hC₁.2 hC₂⟩

end AbstractCrystal
