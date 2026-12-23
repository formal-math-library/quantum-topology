/-
A surgery chain is an expansion of the surgery coefficient as a continued fraction.
-/
import Canon.ChernSimons.UnitaryPlumbing

/-!
# Surgery chains and continued fractions

* `ChernSimons.isSurgeryChain_iff_foldr`: the surgery chains for `p / q` are the expansions of this
  rational number as a continued fraction with minus signs that divide by no zero; the coefficient
  `∞` has the empty chain alone.
-/

namespace ChernSimons

/-- The continued fraction of a non-empty list whose proper tails have non-zero numerators. -/
private theorem foldr_eq_div {a : List ℤ} (ha : a ≠ [])
    (h : ∀ t, t <:+ a → t ≠ a → t ≠ [] → (Plumbing.chainPair t).1 ≠ 0) :
    (Plumbing.chainPair a).2 ≠ 0 ∧ a.foldr (fun (k : ℤ) (x : ℚ) ↦ k - x⁻¹) 0 =
      (Plumbing.chainPair a).1 / (Plumbing.chainPair a).2 := by
  induction a with
  | nil => exact absurd rfl ha
  | cons k l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · simp [Plumbing.chainPair]
    · have hn : (Plumbing.chainPair l).1 ≠ 0 := h l (List.suffix_cons k l) (by simp) hl
      obtain ⟨hd, hf⟩ := ih hl fun t ht _ h0 ↦ h t (ht.trans (List.suffix_cons k l))
        (fun e ↦ by have := ht.length_le; simp [e] at this) h0
      have hn' : ((Plumbing.chainPair l).1 : ℚ) ≠ 0 := mod_cast hn
      refine ⟨hn, ?_⟩
      rw [List.foldr_cons, hf, Plumbing.chainPair, inv_div]
      push_cast
      field_simp

/-- The numerators of the proper tails vanish nowhere exactly when their continued fractions do
not. -/
private theorem forall_numerator_ne_zero_iff (a : List ℤ) :
    (∀ t, t <:+ a → t ≠ a → t ≠ [] → (Plumbing.chainPair t).1 ≠ 0) ↔
      ∀ t, t <:+ a → t ≠ a → t ≠ [] → t.foldr (fun (k : ℤ) (x : ℚ) ↦ k - x⁻¹) 0 ≠ 0 := by
  induction a with
  | nil => simp
  | cons k l ih =>
    have key (P : List ℤ → Prop) : (∀ t, t <:+ k :: l → t ≠ k :: l → t ≠ [] → P t) ↔
        (∀ t, t <:+ l → t ≠ l → t ≠ [] → P t) ∧ (l ≠ [] → P l) := by
      constructor
      · exact fun h ↦ ⟨fun t ht _ h0 ↦ h t (ht.trans (List.suffix_cons k l))
          (fun e ↦ by have := ht.length_le; simp [e] at this) h0,
          fun h0 ↦ h l (List.suffix_cons k l) (by simp) h0⟩
      · rintro ⟨h, h'⟩ t ht hne h0
        rcases List.suffix_cons_iff.1 ht with e | ht
        · exact absurd e hne
        · rcases eq_or_ne t l with rfl | e
          · exact h' h0
          · exact h t ht e h0
    rw [key, key, ih]
    refine and_congr_right fun h ↦ forall_congr' fun hl ↦ not_congr ?_
    obtain ⟨hd, hf⟩ := foldr_eq_div hl (ih.2 h)
    rw [hf, div_eq_zero_iff]
    simp [hd]

/-- **Surgery chains are continued fractions.** For `q ≠ 0` the surgery chains for `p / q` are the
non-empty lists `a₁, …, a_m` with `a₁ - 1/(a₂ - ⋯ - 1/a_m) = p / q` in which no step divides by `0`;
for `q = 0` and `p ≠ 0` there is the empty chain alone. -/
theorem isSurgeryChain_iff_foldr (p q : ℤ) (a : List ℤ) :
    IsSurgeryChain p q a ↔ (q = 0 ∧ p ≠ 0 ∧ a = []) ∨ (q ≠ 0 ∧ a ≠ [] ∧
      (∀ t, t <:+ a → t ≠ a → t ≠ [] → t.foldr (fun (k : ℤ) (x : ℚ) ↦ k - x⁻¹) 0 ≠ 0) ∧
        a.foldr (fun (k : ℤ) (x : ℚ) ↦ k - x⁻¹) 0 = p / q) := by
  rw [IsSurgeryChain, forall_numerator_ne_zero_iff]
  rcases eq_or_ne a [] with rfl | ha
  · by_cases hq : q = 0 <;> simp [Plumbing.chainPair, hq, eq_comm (a := (0 : ℤ))]
  · constructor
    · rintro ⟨h0, h, e⟩
      obtain ⟨hd, hf⟩ := foldr_eq_div ha ((forall_numerator_ne_zero_iff a).2 h)
      have hq : q ≠ 0 := by
        rintro rfl
        rw [zero_mul, mul_eq_zero] at e
        exact e.elim (fun hp ↦ h0 (by rw [hp]; rfl)) hd
      refine .inr ⟨hq, ha, h, ?_⟩
      rw [hf, div_eq_div_iff (mod_cast hd) (mod_cast hq)]
      exact_mod_cast (by linarith : (Plumbing.chainPair a).1 * q = p * (Plumbing.chainPair a).2)
    · rintro (⟨_, _, e⟩ | ⟨hq, _, h, e⟩)
      · exact absurd e ha
      · obtain ⟨hd, hf⟩ := foldr_eq_div ha ((forall_numerator_ne_zero_iff a).2 h)
        rw [hf, div_eq_div_iff (mod_cast hd) (mod_cast hq)] at e
        refine ⟨fun h0 ↦ hq (congrArg Prod.snd h0), h, ?_⟩
        have e' : (Plumbing.chainPair a).1 * q = p * (Plumbing.chainPair a).2 := by exact_mod_cast e
        linarith

end ChernSimons
